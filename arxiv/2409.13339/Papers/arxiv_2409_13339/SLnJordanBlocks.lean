module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennett L. Dela Rosa, Juan Paolo C. Santos,
   "On commutators of unipotent matrices of index 2", arXiv:2409.13339,
   https://arxiv.org/abs/2409.13339, DOI: https://doi.org/10.1016/j.laa.2025.02.003. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Papers.arxiv_2409_13339.Defs

import PaperLib.LinearAlgebra.JordanNormalForm.Decomposition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13339.SL2Commutators
import Papers.arxiv_2409_13339.UnipotentPrelims

/-!
# Unipotent Commutator Factorizations for Jordan Blocks `J_n(1)`

Formalizes Section 4.1 (`lem:I+J2(1)`, `lem:zero`, `lem:Jn(1)`) of Dela Rosa and Santos
(`arXiv:2409.13339`):
1. `I_n ⊕ J_2(1)` (`1 ≤ n`) is a commutator of `U_2`-matrices.
2. Nilpotency and penultimate powers of strictly block upper triangular `2`-block band matrices
   `evenBlockTri` and `oddBlockTri`.
3. Every single unipotent Jordan block `J_n(1)` (`n > 2`) is a product of at most two commutators
   of `U_2`-matrices.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_13339

open Matrix
open scoped MatrixGroups

/-! ### 1. `I_n ⊕ J_2(1)` as a `U_2`-commutator (`lem:I+J2(1)`) -/

section IPlusJ2

private lemma isUnipotentCommutator_two_one_fin_one_oplus_J2 {F : Type*} [Field F] :
    IsUnipotentCommutator 2
      (blockDirectSum (1 : Matrix (Fin 1) (Fin 1) F) (upperJordanBlock 2 1)) := by
  let X : Matrix (Fin 3) (Fin 3) F :=
    1 + Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 2 then 1 else 0
  let Y : Matrix (Fin 3) (Fin 3) F :=
    1 + Matrix.of fun i j : Fin 3 ↦ if i = 1 ∧ j = 0 then -1 else 0
  have hX : IsUnipotentOfIndex 2 X := by
    rw [isUnipotentOfIndex_two_iff]
    refine ⟨?_, fun h ↦ by have h02 := congrFun (congrFun h 0) 2; simp [X] at h02⟩
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [X]
  have hY : IsUnipotentOfIndex 2 Y := by
    rw [isUnipotentOfIndex_two_iff]
    refine ⟨?_, fun h ↦ by have h10 := congrFun (congrFun h 1) 0; simp [Y] at h10⟩
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Y]
  rw [isUnipotentCommutator_iff]
  refine ⟨hX.toGL, hY.toGL, by simpa using hX, by simpa using hY, ?_⟩
  symm
  rw [Units.val_mul, Units.val_mul, Units.val_mul,
    hX.coe_toGL, hY.coe_toGL, hX.toGL_inv_coe, hY.toGL_inv_coe]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one]
  have hRHS : blockDirectSum (1 : Matrix (Fin 1) (Fin 1) F) (upperJordanBlock 2 1) =
      Matrix.of fun i j : Fin 3 ↦ if i = j then 1 else if i = 1 ∧ j = 2 then 1 else 0 := by
    ext i j; rw [blockDirectSum_apply]
    fin_cases i <;> fin_cases j <;>
      simp [show (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin (1 + 2)).symm 0 = Sum.inl 0 by decide,
        show (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin (1 + 2)).symm 1 = Sum.inr 0 by decide,
        show (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin (1 + 2)).symm 2 = Sum.inr 1 by decide]
  rw [hRHS]
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_three]

/-- **Proposition `lem:I+J2(1)`**: for `1 ≤ n`, `I_n ⊕ J_2(1)` is a commutator of
`U_2`-matrices. -/
theorem isUnipotentCommutator_two_blockDirectSum_one_upperJordanBlock_two_one
    {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] :
    IsUnipotentCommutator 2
      (blockDirectSum (1 : Matrix (Fin n) (Fin n) F) (upperJordanBlock 2 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  let A : Matrix (Fin (m + (1 + 2))) (Fin (m + (1 + 2))) F :=
    blockDirectSum (1 : Matrix (Fin m) (Fin m) F)
      (blockDirectSum (1 : Matrix (Fin 1) (Fin 1) F) (upperJordanBlock 2 1))
  have hA : IsUnipotentCommutator 2 A := by
    rw [← isProdOfCommutators_one_iff]
    have h0 : IsProdOfCommutators 2 0 (1 : Matrix (Fin m) (Fin m) F) :=
      one_isProdOfCommutators_zero 2
    have h1 : IsProdOfCommutators 2 1
        (blockDirectSum (1 : Matrix (Fin 1) (Fin 1) F) (upperJordanBlock 2 1)) :=
      isProdOfCommutators_one_iff.mpr isUnipotentCommutator_two_one_fin_one_oplus_J2
    simpa [Nat.max_eq_right (Nat.zero_le 1)] using isProdOfCommutators_blockDirectSum h0 h1
  let e : Fin (m + (1 + 2)) ≃ Fin (m + 1 + 2) := (finCongr (Nat.add_assoc m 1 2)).symm
  have heq : A.reindex e e =
      blockDirectSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (upperJordanBlock 2 1) := by
    have hassoc := blockDirectSum_assoc (1 : Matrix (Fin m) (Fin m) F)
      (1 : Matrix (Fin 1) (Fin 1) F) (upperJordanBlock 2 1)
    rw [blockDirectSum_one] at hassoc
    dsimp only [A]; rw [← hassoc]; ext i j; simp [e]
  rw [← heq]
  exact isUnipotentCommutator_reindex e hA

end IPlusJ2

/-! ### 2. Nilpotency of strictly block upper triangular matrices (`lem:zero`) -/

section BlockUpperTriangular

/-- Strictly block upper triangular `2k × 2k` matrix with `2 × 2` blocks `B` on the first
block superdiagonal and `C` on the second block superdiagonal. -/
def evenBlockTri {R : Type*} [Zero R] (k : ℕ) (B C : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) R :=
  Matrix.of fun (i j : Fin (2 * k)) ↦
    if (j : ℕ) / 2 = (i : ℕ) / 2 + 1 then
      B ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
    else if (j : ℕ) / 2 = (i : ℕ) / 2 + 2 then
      C ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
    else 0

theorem evenBlockTri_def {R : Type*} [Zero R] (k : ℕ) (B C : Matrix (Fin 2) (Fin 2) R) :
    evenBlockTri k B C = Matrix.of fun (i j : Fin (2 * k)) ↦
      if (j : ℕ) / 2 = (i : ℕ) / 2 + 1 then
        B ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else if (j : ℕ) / 2 = (i : ℕ) / 2 + 2 then
        C ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else 0 := by rfl

@[simp] theorem evenBlockTri_apply {R : Type*} [Zero R] (k : ℕ)
    (B C : Matrix (Fin 2) (Fin 2) R) (i j : Fin (2 * k)) :
    evenBlockTri k B C i j =
      if (j : ℕ) / 2 = (i : ℕ) / 2 + 1 then
        B ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else if (j : ℕ) / 2 = (i : ℕ) / 2 + 2 then
        C ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else 0 := by rfl

/-- Odd-size extension `(2l + 1) × (2l + 1)` of `evenBlockTri l B C` bordered by a final column
holding `C *ᵥ x` in block `l - 2` and `B *ᵥ x` in block `l - 1`, and a zero bottom row. -/
def oddBlockTri {R : Type*} [Semiring R] (l : ℕ) (B C : Matrix (Fin 2) (Fin 2) R)
    (x : Fin 2 → R) : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) R :=
  Matrix.of fun (i j : Fin (2 * l + 1)) ↦
    if hi : (i : ℕ) < 2 * l then
      if hj : (j : ℕ) < 2 * l then evenBlockTri l B C ⟨i, hi⟩ ⟨j, hj⟩
      else if (i : ℕ) / 2 + 1 = l then (B *ᵥ x) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else if (i : ℕ) / 2 + 2 = l then (C *ᵥ x) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else 0
    else 0

theorem oddBlockTri_def {R : Type*} [Semiring R] (l : ℕ) (B C : Matrix (Fin 2) (Fin 2) R)
    (x : Fin 2 → R) :
    oddBlockTri l B C x = Matrix.of fun (i j : Fin (2 * l + 1)) ↦
      if hi : (i : ℕ) < 2 * l then
        if hj : (j : ℕ) < 2 * l then evenBlockTri l B C ⟨i, hi⟩ ⟨j, hj⟩
        else if (i : ℕ) / 2 + 1 = l then (B *ᵥ x) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
        else if (i : ℕ) / 2 + 2 = l then (C *ᵥ x) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
        else 0
      else 0 := by rfl

@[simp] theorem oddBlockTri_apply {R : Type*} [Semiring R] (l : ℕ)
    (B C : Matrix (Fin 2) (Fin 2) R) (x : Fin 2 → R) (i j : Fin (2 * l + 1)) :
    oddBlockTri l B C x i j =
      if hi : (i : ℕ) < 2 * l then
        if hj : (j : ℕ) < 2 * l then evenBlockTri l B C ⟨i, hi⟩ ⟨j, hj⟩
        else if (i : ℕ) / 2 + 1 = l then (B *ᵥ x) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
        else if (i : ℕ) / 2 + 2 = l then (C *ᵥ x) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
        else 0
      else 0 := by rfl

private lemma evenBlockTri_pow_apply {R : Type*} [Semiring R] (k : ℕ)
    (B C : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    (∀ i j : Fin (2 * k), (j : ℕ) / 2 < (i : ℕ) / 2 + m →
      ((evenBlockTri k B C) ^ m) i j = 0) ∧
    (∀ i j : Fin (2 * k), (j : ℕ) / 2 = (i : ℕ) / 2 + m →
      ((evenBlockTri k B C) ^ m) i j =
        (B ^ m) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
          ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩) := by
  induction m with
  | zero =>
    refine ⟨fun i j hij ↦ by simp [show i ≠ j from fun h ↦ by subst h; omega], fun i j hij ↦ ?_⟩
    simp only [pow_zero, Matrix.one_apply]
    by_cases h1 : i = j
    · simp [h1]
    · have h2 : (⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) ≠
          ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩ :=
        fun h ↦ h1 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [h1, h2]
  | succ m ih =>
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hlt : (t : ℕ) / 2 < (i : ℕ) / 2 + m
      · rw [ih.1 i t hlt, zero_mul]
      · rw [evenBlockTri_apply]; split_ifs <;> first | (exfalso; omega) | simp
    · rw [pow_succ, Matrix.mul_apply]
      have hlt_k : (i : ℕ) / 2 + m < k := by have := j.isLt; omega
      let t₀ : Fin (2 * k) := ⟨2 * ((i : ℕ) / 2 + m), by omega⟩
      let t₁ : Fin (2 * k) := ⟨2 * ((i : ℕ) / 2 + m) + 1, by omega⟩
      have hne01 : t₀ ≠ t₁ := Fin.ne_of_val_ne (by dsimp [t₀, t₁]; omega)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ t₁⟩)]
      have hrest : ∑ t ∈ (Finset.univ.erase t₀).erase t₁,
          ((evenBlockTri k B C) ^ m) i t * evenBlockTri k B C t j = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        have hvt1 : (t : ℕ) ≠ t₁.val := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)
        have hvt0 : (t : ℕ) ≠ t₀.val :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h)
        dsimp only [t₀, t₁] at hvt0 hvt1
        by_cases hlt : (t : ℕ) / 2 < (i : ℕ) / 2 + m
        · rw [ih.1 i t hlt, zero_mul]
        · rw [evenBlockTri_apply]; split_ifs <;> first | (exfalso; omega) | simp
      have ht0m : (⟨(t₀ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 :=
        Fin.ext (by dsimp [t₀]; omega)
      have ht1m : (⟨(t₁ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 :=
        Fin.ext (by dsimp [t₁]; omega)
      rw [hrest, add_zero, ih.2 i t₀ (by dsimp [t₀]; omega), ih.2 i t₁ (by dsimp [t₁]; omega)]
      simp only [evenBlockTri_apply, show (t₀ : ℕ) / 2 = (i : ℕ) / 2 + m by dsimp [t₀]; omega,
        show (t₁ : ℕ) / 2 = (i : ℕ) / 2 + m by dsimp [t₁]; omega,
        show (j : ℕ) / 2 = (i : ℕ) / 2 + m + 1 by omega, ↓reduceIte, ht0m, ht1m,
        pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

private lemma evenBlockTri_pow_eq_zero_of_le {R : Type*} [Semiring R] {k : ℕ}
    (B C : Matrix (Fin 2) (Fin 2) R) : (evenBlockTri k B C) ^ k = 0 := by
  ext i j; rw [Matrix.zero_apply]
  exact (evenBlockTri_pow_apply k B C k).1 i j (by have := j.isLt; omega)

/-- **Lemma `lem:zero` (i), nilpotency**: for `k ≥ 2`, `(evenBlockTri k B C) ^ k = 0`. -/
theorem evenBlockTri_pow_eq_zero {R : Type*} [Semiring R] {k : ℕ} (_hk : 2 ≤ k)
    (B C : Matrix (Fin 2) (Fin 2) R) : (evenBlockTri k B C) ^ k = 0 :=
  evenBlockTri_pow_eq_zero_of_le B C

/-- **Lemma `lem:zero` (i), penultimate power**: for `k ≥ 2`, `(evenBlockTri k B C) ^ (k - 1)`
has `B ^ (k - 1)` in the top-right `2 × 2` block and `0` elsewhere. -/
theorem evenBlockTri_pow_sub_one {R : Type*} [Semiring R] {k : ℕ} (hk : 2 ≤ k)
    (B C : Matrix (Fin 2) (Fin 2) R) :
    (evenBlockTri k B C) ^ (k - 1) =
      Matrix.of fun i j : Fin (2 * k) ↦
        if hi : (i : ℕ) < 2 then
          if 2 * k - 2 ≤ (j : ℕ) then
            (B ^ (k - 1)) ⟨i, hi⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
          else 0
        else 0 := by
  ext i j; rw [Matrix.of_apply]
  split_ifs with hi hj
  · have h := (evenBlockTri_pow_apply k B C (k - 1)).2 i j (by have := j.isLt; omega)
    have himod : (⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = ⟨i, hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    rwa [himod] at h
  · exact (evenBlockTri_pow_apply k B C (k - 1)).1 i j (by omega)
  · exact (evenBlockTri_pow_apply k B C (k - 1)).1 i j (by have := j.isLt; omega)

private lemma oddBlockTri_pow_apply {R : Type*} [Semiring R] (l : ℕ)
    (B C : Matrix (Fin 2) (Fin 2) R) (x : Fin 2 → R) (m : ℕ) (hm : 1 ≤ m) :
    let colVec : Fin (2 * l) → R := fun i ↦
      if (i : ℕ) / 2 + 1 = l then (B *ᵥ x) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else if (i : ℕ) / 2 + 2 = l then (C *ᵥ x) ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else 0
    (∀ (i j : Fin (2 * l + 1)) (hi : (i : ℕ) < 2 * l) (hj : (j : ℕ) < 2 * l),
      ((oddBlockTri l B C x) ^ m) i j = ((evenBlockTri l B C) ^ m) ⟨i, hi⟩ ⟨j, hj⟩) ∧
    (∀ (i j : Fin (2 * l + 1)), ¬ (i : ℕ) < 2 * l → ((oddBlockTri l B C x) ^ m) i j = 0) ∧
    (∀ (i j : Fin (2 * l + 1)) (hi : (i : ℕ) < 2 * l), ¬ (j : ℕ) < 2 * l →
      ((oddBlockTri l B C x) ^ m) i j = (((evenBlockTri l B C) ^ (m - 1)) *ᵥ colVec) ⟨i, hi⟩) := by
  intro colVec
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨fun i j hi hj ↦ ?_, fun i j hi ↦ ?_, fun i j hi hj ↦ ?_⟩
    · simp [oddBlockTri_apply, hi, hj]
    · simp [oddBlockTri_apply, hi]
    · simp only [pow_one, Nat.sub_self, pow_zero, Matrix.one_mulVec, oddBlockTri_apply, hi, hj,
        ↓reduceDIte, colVec]
  | succ m hm ih =>
    rcases ih with ⟨ih_ul, ih_bot, _⟩
    have hlast (a : Fin (2 * l + 1)) : oddBlockTri l B C x (Fin.last (2 * l)) a = 0 := by
      simp [oddBlockTri_apply]
    refine ⟨fun i j hi hj ↦ ?_, fun i j hi ↦ ?_, fun i j hi hj ↦ ?_⟩
    · rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
        hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [ih_ul i (Fin.castSucc t) hi t.isLt, oddBlockTri_apply]; simp [t.isLt, hj]
    · rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [ih_bot i t hi, zero_mul]
    · rw [pow_succ, Matrix.mul_apply, Nat.add_sub_cancel, Matrix.mulVec, dotProduct,
        Fin.sum_univ_castSucc, hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [ih_ul i (Fin.castSucc t) hi t.isLt, oddBlockTri_apply]; simp [colVec, t.isLt, hj]

/-- **Lemma `lem:zero` (ii), nilpotency**: for `l ≥ 1`, `(oddBlockTri l B C x) ^ (l + 1) = 0`. -/
theorem oddBlockTri_pow_succ {R : Type*} [Semiring R] {l : ℕ} (hl : 1 ≤ l)
    (B C : Matrix (Fin 2) (Fin 2) R) (x : Fin 2 → R) :
    (oddBlockTri l B C x) ^ (l + 1) = 0 := by
  obtain ⟨h_ul, h_bot, h_col⟩ := oddBlockTri_pow_apply l B C x (l + 1) (by omega)
  ext i j; rw [Matrix.zero_apply]
  by_cases hi : (i : ℕ) < 2 * l
  · by_cases hj : (j : ℕ) < 2 * l
    · rw [h_ul i j hi hj, pow_succ, evenBlockTri_pow_eq_zero_of_le B C, zero_mul,
        Matrix.zero_apply]
    · rw [h_col i j hi hj, Nat.add_sub_cancel, evenBlockTri_pow_eq_zero_of_le B C,
        Matrix.zero_mulVec, Pi.zero_apply]
  · exact h_bot i j hi

/-- **Lemma `lem:zero` (ii), penultimate power**: for `l ≥ 1`, `(oddBlockTri l B C x) ^ l`
has `B ^ l *ᵥ x` in the top `2 × 1` entries of the last column and `0` elsewhere. -/
theorem oddBlockTri_pow_self {R : Type*} [Semiring R] {l : ℕ} (hl : 1 ≤ l)
    (B C : Matrix (Fin 2) (Fin 2) R) (x : Fin 2 → R) :
    (oddBlockTri l B C x) ^ l =
      Matrix.of fun i j : Fin (2 * l + 1) ↦
        if hi : (i : ℕ) < 2 then
          if (j : ℕ) = 2 * l then (B ^ l *ᵥ x) ⟨i, hi⟩ else 0
        else 0 := by
  obtain ⟨h_ul, h_bot, h_col⟩ := oddBlockTri_pow_apply l B C x l hl
  ext i j; rw [Matrix.of_apply]
  by_cases hi2l : (i : ℕ) < 2 * l
  · by_cases hj2l : (j : ℕ) < 2 * l
    · rw [h_ul i j hi2l hj2l, evenBlockTri_pow_eq_zero_of_le B C, Matrix.zero_apply]
      split_ifs <;> first | (exfalso; omega) | rfl
    · have hj_eq : (j : ℕ) = 2 * l := by have := j.isLt; omega
      rw [h_col i j hi2l hj2l, Matrix.mulVec, dotProduct]
      by_cases hi2 : (i : ℕ) < 2
      · simp only [hi2, hj_eq, ↓reduceDIte, ↓reduceIte]
        let t₀ : Fin (2 * l) := ⟨2 * l - 2, by omega⟩
        let t₁ : Fin (2 * l) := ⟨2 * l - 1, by omega⟩
        have hne : t₀ ≠ t₁ := Fin.ne_of_val_ne (by dsimp [t₀, t₁]; omega)
        have hzero : ∀ t : Fin (2 * l), (t : ℕ) ≠ 2 * l - 2 → (t : ℕ) ≠ 2 * l - 1 →
            ((evenBlockTri l B C) ^ (l - 1)) ⟨i, hi2l⟩ t = 0 := fun t _ _ ↦
          (evenBlockTri_pow_apply l B C (l - 1)).1 ⟨i, hi2l⟩ t (by have := t.isLt; dsimp; omega)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₁⟩),
          Finset.sum_eq_zero fun t ht ↦ by
            rw [hzero t (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h))
              (fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)), zero_mul],
          add_zero,
          (evenBlockTri_pow_apply l B C (l - 1)).2 ⟨i, hi2l⟩ t₀ (by dsimp [t₀]; omega),
          (evenBlockTri_pow_apply l B C (l - 1)).2 ⟨i, hi2l⟩ t₁ (by dsimp [t₁]; omega),
          show (⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = ⟨i, hi2⟩ from
            Fin.ext (Nat.mod_eq_of_lt hi2),
          show (⟨(t₀ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 from
            Fin.ext (by dsimp [t₀]; omega),
          show (⟨(t₁ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 from
            Fin.ext (by dsimp [t₁]; omega)]
        simp only [show (t₀ : ℕ) / 2 + 1 = l by dsimp [t₀]; omega,
          show (t₁ : ℕ) / 2 + 1 = l by dsimp [t₁]; omega, ↓reduceIte]
        have hmul : (B ^ (l - 1) *ᵥ (B *ᵥ x)) ⟨i, hi2⟩ = (B ^ l *ᵥ x) ⟨i, hi2⟩ := by
          rw [Matrix.mulVec_mulVec, ← pow_succ, Nat.sub_add_cancel hl]
        conv_rhs => rw [← hmul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [hi2, ↓reduceDIte]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have := t.isLt
        rw [(evenBlockTri_pow_apply l B C (l - 1)).1 ⟨i, hi2l⟩ t (by dsimp; omega), zero_mul]
  · rw [h_bot i j hi2l]; split_ifs <;> first | (exfalso; omega) | rfl

end BlockUpperTriangular

/-! ### 3. `J_n(1)` as a product of at most two `U_2`-commutators (`lem:Jn(1)`) -/

section JordanBlockCommutators

private def parityShift {F : Type*} [Zero F] [One F] (p n : ℕ) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun (i j : Fin n) ↦
    if (j : ℕ) = (i : ℕ) + 1 ∧ (i : ℕ) % 2 = p then 1 else 0

private lemma mul_parityShift_apply {F : Type*} [Semiring F] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) F) (p : ℕ) (i j : Fin n) :
    (P * parityShift (F := F) p n) i j =
      if h : 0 < (j : ℕ) ∧ ((j : ℕ) - 1) % 2 = p then P i ⟨(j : ℕ) - 1, by omega⟩ else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with h
  · let t₀ : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ t₀)]
    · have hcond : (j : ℕ) = (t₀ : ℕ) + 1 ∧ (t₀ : ℕ) % 2 = p := ⟨by dsimp [t₀]; omega, h.2⟩
      simp only [parityShift, Matrix.of_apply, hcond.1, hcond.2, and_self, ↓reduceIte, mul_one]
      rfl
    · intro t _ hne
      have : (t : ℕ) ≠ (j : ℕ) - 1 := fun heq ↦ hne (Fin.ext heq)
      simp [parityShift, show ¬ ((j : ℕ) = (t : ℕ) + 1 ∧ (t : ℕ) % 2 = p) by omega]
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    simp [parityShift, show ¬ ((j : ℕ) = (t : ℕ) + 1 ∧ (t : ℕ) % 2 = p) by omega]

private lemma parityShift_sq {F : Type*} [Semiring F] (p n : ℕ) :
    (parityShift (F := F) p n) ^ 2 = 0 := by
  ext i j; rw [sq, mul_parityShift_apply, Matrix.zero_apply]
  split_ifs with h
  · rw [parityShift, Matrix.of_apply, ite_eq_right_iff]; intro ⟨heq, _⟩; dsimp at heq; omega
  · rfl

private lemma isUnipotentOfIndex_one_add_parityShift {F : Type*} [Field F] {n : ℕ} (hn : 2 < n)
    {p : ℕ} (hp : p < 2) :
    IsUnipotentOfIndex 2 (1 + parityShift (F := F) p n) := by
  rw [isUnipotentOfIndex_two_iff, add_sub_cancel_left]
  refine ⟨parityShift_sq p n, fun h ↦ ?_⟩
  have hij := congrFun (congrFun h ⟨p, by omega⟩) ⟨p + 1, by omega⟩
  simp [parityShift, show p % 2 = p from Nat.mod_eq_of_lt hp] at hij

private lemma commutator_parityShift_sub_one {F : Type*} [Field F] {n : ℕ}
    (hX : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 1 n))
    (hY : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 0 n)) :
    ((hX.toGL * hY.toGL * hX.toGL⁻¹ * hY.toGL⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) - 1 =
      parityShift (F := F) 1 n * parityShift 0 n -
        parityShift (F := F) 0 n * parityShift 1 n +
        parityShift (F := F) 0 n * parityShift 1 n * parityShift 0 n -
        parityShift (F := F) 1 n * parityShift 0 n * parityShift 1 n +
        parityShift (F := F) 1 n * parityShift 0 n * parityShift 1 n * parityShift 0 n := by
  rw [Units.val_mul, Units.val_mul, Units.val_mul,
    hX.coe_toGL, hY.coe_toGL, hX.toGL_inv_coe, hY.toGL_inv_coe]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, add_sub_cancel_left]
  set A : Matrix (Fin n) (Fin n) F := parityShift 1 n
  set B : Matrix (Fin n) (Fin n) F := parityShift 0 n
  have hAA : A * A = 0 := by rw [← sq]; exact parityShift_sq 1 n
  have hBB : B * B = 0 := by rw [← sq]; exact parityShift_sq 0 n
  have h1 : (1 + A) * (1 + B) * (1 + -A) = 1 + B + A * B - B * A - A * B * A := by
    simp only [add_mul, mul_add, mul_neg, one_mul, mul_one, mul_assoc, hAA, add_zero]; abel
  rw [h1]
  simp only [add_mul, sub_mul, mul_add, mul_neg, one_mul, mul_one, mul_assoc, hBB, mul_zero,
    add_zero]; abel

private lemma parityShift_step {F : Type*} [Semiring F] {n : ℕ}
    {P : Matrix (Fin n) (Fin n) F} {d r p : ℕ} (hp : (r + d) % 2 = p)
    (hP : ∀ i j : Fin n, P i j = if (j : ℕ) = (i : ℕ) + d ∧ (i : ℕ) % 2 = r then 1 else 0)
    (i j : Fin n) :
    (P * parityShift (F := F) p n) i j =
      if (j : ℕ) = (i : ℕ) + (d + 1) ∧ (i : ℕ) % 2 = r then 1 else 0 := by
  rw [mul_parityShift_apply]
  split_ifs with h1 h2 h2
  · rw [hP, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨by dsimp; omega, h2.2⟩ hn)]
  · rw [hP, ite_eq_right_iff.mpr (fun he ↦ absurd ⟨by dsimp at he; omega, he.2⟩ h2)]
  · have hr2 : r % 2 = r := by rw [← h2.2, Nat.mod_mod]
    exact absurd ⟨by omega, by rw [show (j : ℕ) - 1 = (i : ℕ) + d by omega, Nat.add_mod, h2.2,
      ← hr2, ← Nat.add_mod, hp]⟩ h1
  · rfl

private noncomputable def blockB {F : Type*} [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  mat2 (-1) 1 0 1

private noncomputable def blockC {F : Type*} [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  mat2 0 0 (-1) 1

private def oddVec {F : Type*} [Zero F] [One F] : Fin 2 → F := ![1, 0]

private lemma commSubOne_block_apply {F : Type*} [Field F] {n : ℕ}
    (hX : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 1 n))
    (hY : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 0 n)) (i j : Fin n) :
    (((hX.toGL * hY.toGL * hX.toGL⁻¹ * hY.toGL⁻¹ : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) - 1) i j =
      if (j : ℕ) / 2 = (i : ℕ) / 2 + 1 then
        blockB ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else if (j : ℕ) / 2 = (i : ℕ) / 2 + 2 then
        blockC ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else 0 := by
  let A : Matrix (Fin n) (Fin n) F := parityShift 1 n
  let B : Matrix (Fin n) (Fin n) F := parityShift 0 n
  have h10 : ∀ a b : Fin n, (A * B) a b =
      if (b : ℕ) = (a : ℕ) + 2 ∧ (a : ℕ) % 2 = 1 then 1 else 0 :=
    parityShift_step rfl (fun _ _ ↦ rfl)
  have h01 : ∀ a b : Fin n, (B * A) a b =
      if (b : ℕ) = (a : ℕ) + 2 ∧ (a : ℕ) % 2 = 0 then 1 else 0 :=
    parityShift_step rfl (fun _ _ ↦ rfl)
  have h010 : ∀ a b : Fin n, (B * A * B) a b =
      if (b : ℕ) = (a : ℕ) + 3 ∧ (a : ℕ) % 2 = 0 then 1 else 0 :=
    parityShift_step rfl h01
  have h101 : ∀ a b : Fin n, (A * B * A) a b =
      if (b : ℕ) = (a : ℕ) + 3 ∧ (a : ℕ) % 2 = 1 then 1 else 0 :=
    parityShift_step rfl h10
  have h1010 : ∀ a b : Fin n, (A * B * A * B) a b =
      if (b : ℕ) = (a : ℕ) + 4 ∧ (a : ℕ) % 2 = 1 then 1 else 0 :=
    parityShift_step rfl h101
  change (((hX.toGL * hY.toGL * hX.toGL⁻¹ * hY.toGL⁻¹ : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) - 1) i j = _
  rw [commutator_parityShift_sub_one hX hY]
  change (A * B - B * A + B * A * B - A * B * A + A * B * A * B) i j = _
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply,
    h10, h01, h010, h101, h1010]
  have hmod (m : ℕ) : (⟨m % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 ∧ m % 2 = 0 ∨
      (⟨m % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 ∧ m % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      [exact Or.inl ⟨Fin.ext hm, hm⟩; exact Or.inr ⟨Fin.ext hm, hm⟩]
  by_cases hq1 : (j : ℕ) / 2 = (i : ℕ) / 2 + 1
  · simp only [hq1, ↓reduceIte]
    rcases hmod i with ⟨him, hri⟩ | ⟨him, hri⟩ <;> rcases hmod j with ⟨hjm, hrj⟩ | ⟨hjm, hrj⟩
    · rw [him, hjm, blockB, mat2_zero_zero]; split_ifs <;> first | omega | ring
    · rw [him, hjm, blockB, mat2_zero_one]; split_ifs <;> first | omega | ring
    · rw [him, hjm, blockB, mat2_one_zero]; split_ifs <;> first | omega | ring
    · rw [him, hjm, blockB, mat2_one_one]; split_ifs <;> first | omega | ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq1)]
    by_cases hq2 : (j : ℕ) / 2 = (i : ℕ) / 2 + 2
    · simp only [hq2, ↓reduceIte]
      rcases hmod i with ⟨him, hri⟩ | ⟨him, hri⟩ <;> rcases hmod j with ⟨hjm, hrj⟩ | ⟨hjm, hrj⟩
      · rw [him, hjm, blockC, mat2_zero_zero]; split_ifs <;> first | omega | ring
      · rw [him, hjm, blockC, mat2_zero_one]; split_ifs <;> first | omega | ring
      · rw [him, hjm, blockC, mat2_one_zero]; split_ifs <;> first | omega | ring
      · rw [him, hjm, blockC, mat2_one_one]; split_ifs <;> first | omega | ring
    · simp only [hq2, ↓reduceIte]
      simp [show ¬ ((j : ℕ) = (i : ℕ) + 2 ∧ (i : ℕ) % 2 = 1) by omega,
        show ¬ ((j : ℕ) = (i : ℕ) + 2 ∧ (i : ℕ) % 2 = 0) by omega,
        show ¬ ((j : ℕ) = (i : ℕ) + 3 ∧ (i : ℕ) % 2 = 0) by omega,
        show ¬ ((j : ℕ) = (i : ℕ) + 3 ∧ (i : ℕ) % 2 = 1) by omega,
        show ¬ ((j : ℕ) = (i : ℕ) + 4 ∧ (i : ℕ) % 2 = 1) by omega]

private lemma commSubOne_even_eq {F : Type*} [Field F] (k : ℕ)
    (hX : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 1 (2 * k)))
    (hY : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 0 (2 * k))) :
    ((hX.toGL * hY.toGL * hX.toGL⁻¹ * hY.toGL⁻¹ : GL (Fin (2 * k)) F) :
        Matrix (Fin (2 * k)) (Fin (2 * k)) F) - 1 = evenBlockTri k blockB blockC := by
  ext i j; rw [commSubOne_block_apply hX hY, evenBlockTri_apply]

private lemma commSubOne_odd_eq {F : Type*} [Field F] (l : ℕ)
    (hX : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 1 (2 * l + 1)))
    (hY : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 0 (2 * l + 1))) :
    ((hX.toGL * hY.toGL * hX.toGL⁻¹ * hY.toGL⁻¹ : GL (Fin (2 * l + 1)) F) :
        Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) F) - 1 =
      oddBlockTri l blockB blockC oddVec := by
  ext i j; rw [commSubOne_block_apply hX hY, oddBlockTri_apply]
  by_cases hi : (i : ℕ) < 2 * l
  · by_cases hj : (j : ℕ) < 2 * l
    · simp [hi, hj, evenBlockTri_apply]
    · have hj_eq : (j : ℕ) = 2 * l := by have := j.isLt; omega
      have hj_div : (j : ℕ) / 2 = l := by omega
      have hj_mod : (⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 :=
        Fin.ext (by dsimp; omega)
      simp only [hi, hj, ↓reduceDIte, hj_div, hj_mod, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        oddVec, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      simp only [eq_comm (a := l) (b := (i : ℕ) / 2 + 1),
        eq_comm (a := l) (b := (i : ℕ) / 2 + 2)]
  · have hi_eq : (i : ℕ) = 2 * l := by have := i.isLt; omega
    have hj_lt := j.isLt
    simp [hi, show ¬ (j : ℕ) / 2 = (i : ℕ) / 2 + 1 by omega,
      show ¬ (j : ℕ) / 2 = (i : ℕ) / 2 + 2 by omega]

private lemma isUnit_blockB {F : Type*} [Field F] : IsUnit (blockB (F := F)) := by
  rw [Matrix.isUnit_iff_isUnit_det, blockB, mat2_det]; simp

private lemma blockB_pow_ne_zero {F : Type*} [Field F] (m : ℕ) :
    (blockB (F := F)) ^ m ≠ 0 := by
  intro hz
  obtain ⟨u, hu0⟩ := hz ▸ (isUnit_blockB (F := F)).pow m
  have h10 := congrFun (congrFun u.mul_inv 0) 0
  rw [hu0, zero_mul, Matrix.zero_apply, Matrix.one_apply_eq] at h10
  exact one_ne_zero h10.symm

private lemma blockB_pow_mulVec_oddVec_ne_zero {F : Type*} [Field F] (l : ℕ) :
    (blockB (F := F)) ^ l *ᵥ oddVec ≠ 0 := by
  intro hz
  have hinj := Matrix.mulVec_injective_of_isUnit (isUnit_blockB (F := F) |>.pow l)
  have h00 := congrFun (hinj (hz.trans (Matrix.mulVec_zero _).symm)) 0
  simp [oddVec] at h00

private lemma eq_zero_of_evenBlockTri_mulVec_eq_zero {F : Type*} [Field F] {k : ℕ}
    {B C : Matrix (Fin 2) (Fin 2) F} (hB : IsUnit B) (v : Fin (2 * k) → F)
    (hv : evenBlockTri k B C *ᵥ v = 0) :
    ∀ j : Fin (2 * k), 2 ≤ (j : ℕ) → v j = 0 := by
  have hstep : ∀ m : ℕ, m ≤ k - 1 → ∀ j : Fin (2 * k), 2 * (k - m) ≤ (j : ℕ) → v j = 0 := by
    intro m hm
    induction m with
    | zero => intro j hj; exfalso; have := j.isLt; omega
    | succ m ih =>
      intro j hj
      by_cases hj_hi : 2 * (k - m) ≤ (j : ℕ)
      · exact ih (by omega) j hj_hi
      · set p : ℕ := k - (m + 1)
        have hp1 : 1 ≤ p := by omega
        let w : Fin 2 → F := fun b ↦ v ⟨2 * p + b.val, by omega⟩
        have hw : B *ᵥ w = 0 := by
          ext a; rw [Pi.zero_apply]
          let i : Fin (2 * k) := ⟨2 * (p - 1) + a.val, by omega⟩
          have hrow := congrFun hv i
          rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
          let t₀ : Fin (2 * k) := ⟨2 * p, by omega⟩
          let t₁ : Fin (2 * k) := ⟨2 * p + 1, by omega⟩
          have hne : t₀ ≠ t₁ := Fin.ne_of_val_ne (by dsimp [t₀, t₁]; omega)
          have hrest : ∑ t ∈ (Finset.univ.erase t₀).erase t₁,
              evenBlockTri k B C i t * v t = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            have hvt1 : (t : ℕ) ≠ 2 * p + 1 := fun h ↦ (Finset.mem_erase.mp ht).1 (Fin.ext h)
            have hvt0 : (t : ℕ) ≠ 2 * p :=
              fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1 (Fin.ext h)
            by_cases htp1 : (t : ℕ) / 2 = p + 1
            · rw [ih (by omega) t (by omega), mul_zero]
            · rw [evenBlockTri_apply]
              have hidiv : (i : ℕ) / 2 = p - 1 := by dsimp [i]; omega
              split_ifs <;> first | (exfalso; omega) | simp
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₁⟩),
            hrest, add_zero] at hrow
          simp only [evenBlockTri_apply,
            show (t₀ : ℕ) / 2 = (i : ℕ) / 2 + 1 by dsimp [t₀, i]; omega,
            show (t₁ : ℕ) / 2 = (i : ℕ) / 2 + 1 by dsimp [t₁, i]; omega, ↓reduceIte,
            show (⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = a from
              Fin.ext (by dsimp [i]; omega),
            show (⟨(t₀ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 from
              Fin.ext (by dsimp [t₀]; omega),
            show (⟨(t₁ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 from
              Fin.ext (by dsimp [t₁]; omega)] at hrow
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact hrow
        have hw0 : w = 0 :=
          (Matrix.mulVec_injective_of_isUnit hB) (hw.trans (Matrix.mulVec_zero B).symm)
        rw [show j = ⟨2 * p + (⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2).val, by omega⟩ from
          Fin.ext (by dsimp only; omega)]
        exact congrFun hw0 ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
  intro j hj; rcases Nat.eq_zero_or_pos k with rfl | _ <;>
    [exact Fin.elim0 j; exact hstep (k - 1) le_rfl j (by omega)]

private lemma eq_zero_of_oddBlockTri_mulVec_eq_zero {F : Type*} [Field F] {l : ℕ} (hl : 1 ≤ l)
    (v : Fin (2 * l + 1) → F)
    (hv : oddBlockTri l (blockB (F := F)) blockC oddVec *ᵥ v = 0) :
    ∀ j : Fin (2 * l + 1), 2 ≤ (j : ℕ) → v j = 0 := by
  have hlast : v (Fin.last (2 * l)) = 0 := by
    let i₀ : Fin (2 * l + 1) := ⟨2 * (l - 1), by omega⟩
    have hrow := congrFun hv i₀
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_castSucc] at hrow
    have hi₀_lt : (i₀ : ℕ) < 2 * l := by dsimp [i₀]; omega
    have hsum0 : ∑ t : Fin (2 * l),
        oddBlockTri l (blockB (F := F)) blockC oddVec i₀ (Fin.castSucc t) *
          v (Fin.castSucc t) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp only [oddBlockTri_apply, hi₀_lt, Fin.val_castSucc, t.isLt, ↓reduceDIte,
        evenBlockTri_apply]
      have : (i₀ : ℕ) / 2 = l - 1 := by dsimp [i₀]; omega
      have := t.isLt
      simp [show ¬ (t : ℕ) / 2 = (i₀ : ℕ) / 2 + 1 by omega,
        show ¬ (t : ℕ) / 2 = (i₀ : ℕ) / 2 + 2 by omega]
    have hent : oddBlockTri l (blockB (F := F)) blockC oddVec i₀ (Fin.last (2 * l)) = -1 := by
      simp [oddBlockTri_apply, hi₀_lt, show (i₀ : ℕ) / 2 + 1 = l by dsimp [i₀]; omega,
        show (⟨(i₀ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 from
          Fin.ext (by dsimp [i₀]; omega),
        blockB, oddVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hsum0, zero_add, hent, neg_one_mul, neg_eq_zero] at hrow; exact hrow
  let v' : Fin (2 * l) → F := fun j ↦ v (Fin.castSucc j)
  have hv' : evenBlockTri l (blockB (F := F)) blockC *ᵥ v' = 0 := by
    ext i; have hrow := congrFun hv (Fin.castSucc i)
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_castSucc, hlast, mul_zero,
      add_zero] at hrow
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← hrow]
    exact Finset.sum_congr rfl fun t _ ↦ by simp [oddBlockTri_apply, i.isLt, t.isLt, v']
  have hv'_zero := eq_zero_of_evenBlockTri_mulVec_eq_zero (isUnit_blockB (F := F)) v' hv'
  intro j hj; by_cases hj_lt : (j : ℕ) < 2 * l
  · exact hv'_zero ⟨j, hj_lt⟩ hj
  · rw [show j = Fin.last (2 * l) from Fin.ext (by have := j.isLt; simp; omega)]; exact hlast

private lemma finrank_ker_commSubOne_eq_two {F : Type*} [Field F] {n : ℕ} (hn : 2 < n)
    (hX : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 1 n))
    (hY : IsUnipotentOfIndex 2 (1 + parityShift (F := F) 0 n)) :
    Module.finrank F (LinearMap.ker
      ((((hX.toGL * hY.toGL * hX.toGL⁻¹ * hY.toGL⁻¹ : GL (Fin n) F) :
        Matrix (Fin n) (Fin n) F) - 1).mulVecLin)) = 2 := by
  let N : Matrix (Fin n) (Fin n) F :=
    ((hX.toGL * hY.toGL * hX.toGL⁻¹ * hY.toGL⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) - 1
  have hcol01 : ∀ i j : Fin n, (j : ℕ) < 2 → N i j = 0 := fun i j hj ↦ by
    rw [show N i j = _ from commSubOne_block_apply hX hY i j]
    simp [show (j : ℕ) / 2 = 0 by omega]
  have hker_vanish : ∀ v ∈ LinearMap.ker N.mulVecLin, ∀ j : Fin n, 2 ≤ (j : ℕ) → v j = 0 := by
    intro v hv j hj
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv; dsimp only [N] at hv
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨l, hl⟩
    · obtain rfl : n = 2 * k := by omega
      rw [commSubOne_even_eq k hX hY] at hv
      exact eq_zero_of_evenBlockTri_mulVec_eq_zero isUnit_blockB v hv j hj
    · obtain rfl : n = 2 * l + 1 := by omega
      rw [commSubOne_odd_eq l hX hY] at hv
      exact eq_zero_of_oddBlockTri_mulVec_eq_zero (by omega) v hv j hj
  let u : Fin 2 → Fin n → F := fun k ↦ Pi.single ⟨k.val, by omega⟩ 1
  have hu_mem : ∀ k : Fin 2, u k ∈ LinearMap.ker N.mulVecLin := fun k ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
    exact hcol01 i ⟨k.val, by omega⟩ k.isLt
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne Nat.zero_ne_one
  have hu_ind : LinearIndependent F u := by
    refine Fintype.linearIndependent_iff.mpr fun a ha k ↦ ?_
    have hk := congrFun ha ⟨k.val, by omega⟩
    fin_cases k
    · simpa [u, Fin.sum_univ_two, h01.symm] using hk
    · simpa [u, Fin.sum_univ_two, h01] using hk
  have hker_eq : LinearMap.ker N.mulVecLin = Submodule.span F (Set.range u) := by
    refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu_mem))
    have hv_eq : v = v ⟨0, by omega⟩ • u 0 + v ⟨1, by omega⟩ • u 1 := by
      ext j
      rcases lt_trichotomy (j : ℕ) 1 with hj0 | hj1 | hj2
      · rw [show j = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega)]
        simp [u, Pi.single_eq_same]
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]
        simp [u, Pi.single_eq_same]
      · have h0 : j ≠ ⟨0, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have h1 : j ≠ ⟨1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        simp [u, hker_vanish v hv j hj2, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [hker_eq, finrank_span_eq_card hu_ind, Fintype.card_fin]

private lemma isUnipotentCommutator_two_blockDirectSum_upperJordanBlock_half {F : Type*} [Field F]
    {n : ℕ} (hn : 2 < n) :
    IsUnipotentCommutator 2
      (blockDirectSum (upperJordanBlock ((n + 1) / 2) (1 : F))
        (upperJordanBlock (n / 2) (1 : F))) := by
  classical
  have hX := isUnipotentOfIndex_one_add_parityShift (F := F) hn (p := 1) (by omega)
  have hY := isUnipotentOfIndex_one_add_parityShift (F := F) hn (p := 0) (by omega)
  let M : Matrix (Fin n) (Fin n) F :=
    ((hX.toGL * hY.toGL * hX.toGL⁻¹ * hY.toGL⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)
  have hM_comm : IsUnipotentCommutator 2 M :=
    isUnipotentCommutator_iff.mpr ⟨hX.toGL, hY.toGL, by simpa using hX, by simpa using hY, rfl⟩
  have hM_unip : IsUnipotentOfIndex ((n + 1) / 2) M := by
    rw [isUnipotentOfIndex_iff]
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨l, hl⟩
    · obtain rfl : n = 2 * k := by omega
      have hk2 : 2 ≤ k := by omega
      rw [show (2 * k + 1) / 2 = k by omega, commSubOne_even_eq k hX hY,
        evenBlockTri_pow_eq_zero hk2 blockB blockC, evenBlockTri_pow_sub_one hk2 blockB blockC]
      refine ⟨rfl, fun hz ↦ ?_⟩
      obtain ⟨a, b, hab⟩ : ∃ a b : Fin 2, (blockB (F := F) ^ (k - 1)) a b ≠ 0 := by
        by_contra hall; push Not at hall
        exact blockB_pow_ne_zero (k - 1) (by ext a b; exact hall a b)
      have h0 := congrFun (congrFun hz ⟨a.val, by omega⟩) ⟨2 * k - 2 + b.val, by omega⟩
      have hbmod : (⟨(2 * k - 2 + b.val) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b :=
        Fin.ext (by have := b.isLt; dsimp; omega)
      simp only [Matrix.of_apply, Matrix.zero_apply, a.isLt, ↓reduceDIte,
        show 2 * k - 2 ≤ (⟨2 * k - 2 + b.val, by omega⟩ : Fin (2 * k)).1 by dsimp; omega,
        ↓reduceIte, hbmod] at h0
      exact hab h0
    · obtain rfl : n = 2 * l + 1 := by omega
      have hl1 : 1 ≤ l := by omega
      rw [show (2 * l + 1 + 1) / 2 = l + 1 by omega, commSubOne_odd_eq l hX hY,
        oddBlockTri_pow_succ hl1 blockB blockC oddVec, Nat.add_sub_cancel,
        oddBlockTri_pow_self hl1 blockB blockC oddVec]
      refine ⟨rfl, fun hz ↦ ?_⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin 2, ((blockB (F := F)) ^ l *ᵥ oddVec) a ≠ 0 := by
        by_contra hall; push Not at hall; exact blockB_pow_mulVec_oddVec_ne_zero l (funext hall)
      have h0 := congrFun (congrFun hz ⟨a.val, by omega⟩) ⟨2 * l, by omega⟩
      simp only [Matrix.of_apply, Matrix.zero_apply, a.isLt, ↓reduceDIte, ↓reduceIte] at h0
      exact ha h0
  obtain ⟨r, sz, hr0, hsum, hsz0, _, hszpos, hsim⟩ :=
    isSimilar_jordanNormalMatrix_of_isUnipotentOfIndex hM_unip
  have hker := finrank_ker_commSubOne_eq_two hn hX hY
  have hr2 : r = 2 := by
    have hker_jnf := Matrix.finrank_ker_jordanNormalMatrix_sub sz (fun _ ↦ (1 : F)) hsum hszpos 1
    have hcard : (Finset.univ.filter fun _ : Fin r ↦ (1 : F) = 1).card = r := by simp
    rw [map_one, hcard] at hker_jnf
    have heq := (hsim.sub_algebraMap (1 : F)).finrank_ker_eq
    rw [map_one] at heq
    exact (hker.symm.trans (heq.trans hker_jnf)).symm
  subst hr2
  have hsz0' : sz 0 = (n + 1) / 2 := hsz0
  have hsz1' : sz 1 = n / 2 := by rw [Fin.sum_univ_two] at hsum; omega
  let e : Fin n ≃ Fin ((n + 1) / 2 + n / 2) := finCongr (by omega)
  let φ := Matrix.reindexRingEquiv F e
  have hsim_re : IsSimilar (M.reindex e e)
      ((jordanNormalMatrix sz (fun _ ↦ (1 : F)) hsum).reindex e e) := by
    obtain ⟨P, hP⟩ := isSimilar_iff.mp hsim
    refine isSimilar_iff.mpr ⟨Units.map φ.toMonoidHom P, ?_⟩
    change φ P.val * φ M * φ P.inv = φ (jordanNormalMatrix sz (fun _ ↦ (1 : F)) hsum)
    rw [← map_mul φ, ← map_mul φ, hP]
  have heq_jnf : (jordanNormalMatrix sz (fun _ ↦ (1 : F)) hsum).reindex e e =
      blockDirectSum (upperJordanBlock ((n + 1) / 2) (1 : F))
        (upperJordanBlock (n / 2) (1 : F)) := by
    have he0 (x : Fin ((n + 1) / 2)) : e.symm (finSumFinEquiv (Sum.inl x)) =
        Fin.cast hsum (finSigmaFinEquiv ⟨0, Fin.cast hsz0'.symm x⟩) :=
      Fin.ext (by simp [e, finSumFinEquiv_apply_left, finSigmaFinEquiv_apply])
    have he1 (x : Fin (n / 2)) : e.symm (finSumFinEquiv (Sum.inr x)) =
        Fin.cast hsum (finSigmaFinEquiv ⟨1, Fin.cast hsz1'.symm x⟩) :=
      Fin.ext (by simp [e, finSumFinEquiv_apply_right, finSigmaFinEquiv_apply, hsz0'])
    ext i j
    obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
      obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, he0, he0, jordanNormalMatrix_apply_same]
      simp [finSumFinEquiv_apply_left, upperJordanBlock_apply, Fin.ext_iff]
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1,
        jordanNormalMatrix_apply_ne sz _ hsum (by decide), finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, blockDirectSum_apply_castAdd_natAdd]
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, he1, he0,
        jordanNormalMatrix_apply_ne sz _ hsum (by decide), finSumFinEquiv_apply_right,
        finSumFinEquiv_apply_left, blockDirectSum_apply_natAdd_castAdd]
    · rw [Matrix.reindex_apply, Matrix.submatrix_apply, he1, he1, jordanNormalMatrix_apply_same]
      simp [finSumFinEquiv_apply_right, upperJordanBlock_apply, Fin.ext_iff]
  rw [heq_jnf] at hsim_re; exact (isUnipotentCommutator_reindex e hM_comm).of_isSimilar hsim_re

private lemma blockDirectSum_upperJordanBlock_apply {F : Type*} [Field F] {p q : ℕ}
    (i j : Fin (p + q)) :
    blockDirectSum (upperJordanBlock p (1 : F)) (upperJordanBlock q (1 : F)) i j =
      if i = j then 1
      else if (j : ℕ) = (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≠ p then 1
      else 0 := by
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
  · simp only [finSumFinEquiv_apply_left, blockDirectSum_apply_castAdd_castAdd,
      upperJordanBlock_apply, Fin.ext_iff, Fin.val_castAdd]
    by_cases hab : (a : ℕ) = (b : ℕ)
    · simp [hab]
    · by_cases hsup : (b : ℕ) = (a : ℕ) + 1
      · simp [hsup, show (a : ℕ) + 1 ≠ p by have := b.isLt; omega]
      · simp [hab, hsup]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      blockDirectSum_apply_castAdd_natAdd, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    simp [show ¬ (a : ℕ) = p + (b : ℕ) by have := a.isLt; omega,
      show ¬ (p + (b : ℕ) = (a : ℕ) + 1 ∧ (a : ℕ) + 1 ≠ p) by have := a.isLt; omega]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      blockDirectSum_apply_natAdd_castAdd, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    simp [show ¬ p + (a : ℕ) = (b : ℕ) by have := b.isLt; omega,
      show ¬ ((b : ℕ) = p + (a : ℕ) + 1 ∧ p + (a : ℕ) + 1 ≠ p) by have := b.isLt; omega]
  · simp only [finSumFinEquiv_apply_right, blockDirectSum_apply_natAdd_natAdd,
      upperJordanBlock_apply, Fin.ext_iff, Fin.val_natAdd]
    by_cases hab : (a : ℕ) = (b : ℕ)
    · simp [hab]
    · by_cases hsup : (b : ℕ) = (a : ℕ) + 1
      · simp [hsup, show p + ((a : ℕ) + 1) = p + (a : ℕ) + 1 by omega,
          show p + (a : ℕ) + 1 ≠ p by omega]
      · simp [hab, hsup, show ¬ p + (b : ℕ) = p + (a : ℕ) + 1 by omega]

private lemma blockDirectSum_upperJordanBlock_isUpperTriangular {F : Type*} [Field F] (p q : ℕ) :
    (blockDirectSum (upperJordanBlock p (1 : F))
      (upperJordanBlock q (1 : F))).IsUpperTriangular := by
  intro i j hij; rw [blockDirectSum_upperJordanBlock_apply]
  have hne : i ≠ j := Fin.ne_of_gt hij
  have hlt : (j : ℕ) < (i : ℕ) := hij
  simp [hne, show ¬ (j : ℕ) = (i : ℕ) + 1 by omega]

/-- **Proposition `lem:Jn(1)`**: for `n > 2`, `J_n(1)` is a product of at most two commutators
of `U_2`-matrices. -/
theorem isProdAtMostCommutators_two_upperJordanBlock_one {n : ℕ} (hn : 2 < n)
    {F : Type*} [Field F] :
    IsProdAtMostCommutators 2 2 (upperJordanBlock n (1 : F)) := by
  let p : ℕ := (n + 1) / 2
  let q : ℕ := n / 2
  have hp2 : 2 ≤ p := by dsimp [p]; omega
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hpq : p + q = n := by dsimp [p, q]; omega
  let F₁ : Matrix (Fin (p + q)) (Fin (p + q)) F :=
    blockDirectSum (upperJordanBlock p 1) (upperJordanBlock q 1)
  have hF₁ : IsUnipotentCommutator 2 F₁ :=
    isUnipotentCommutator_two_blockDirectSum_upperJordanBlock_half hn
  let e₂ : Fin ((p - 1 + 2) + (q - 1)) ≃ Fin (p + q) := finCongr (by omega)
  let F₂_raw : Matrix (Fin ((p - 1 + 2) + (q - 1))) (Fin ((p - 1 + 2) + (q - 1))) F :=
    blockDirectSum
      (blockDirectSum (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) F) (upperJordanBlock 2 1))
      (1 : Matrix (Fin (q - 1)) (Fin (q - 1)) F)
  let F₂ : Matrix (Fin (p + q)) (Fin (p + q)) F := F₂_raw.reindex e₂ e₂
  have hF₂ : IsUnipotentCommutator 2 F₂ := by
    refine isUnipotentCommutator_reindex e₂ ?_
    rw [← isProdOfCommutators_one_iff]
    have hL : IsProdOfCommutators 2 1
        (blockDirectSum (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) F) (upperJordanBlock 2 1)) :=
      isProdOfCommutators_one_iff.mpr
        (isUnipotentCommutator_two_blockDirectSum_one_upperJordanBlock_two_one (by omega))
    simpa [Nat.max_eq_left (Nat.zero_le 1)] using
      isProdOfCommutators_blockDirectSum hL (one_isProdOfCommutators_zero 2)
  let k₀ : Fin (p + q) := ⟨p - 1, by omega⟩
  let k₁ : Fin (p + q) := ⟨p, by omega⟩
  let E : Matrix (Fin (p + q)) (Fin (p + q)) F :=
    Matrix.of fun i j ↦ if i = k₀ ∧ j = k₁ then 1 else 0
  have hF₂_eq : F₂ = 1 + E := by
    have hsub : F₂_raw - 1 =
        blockDirectSum
          (blockDirectSum (0 : Matrix (Fin (p - 1)) (Fin (p - 1)) F)
            (upperJordanBlock 2 (0 : F)))
          (0 : Matrix (Fin (q - 1)) (Fin (q - 1)) F) := by
      have hJ : upperJordanBlock 2 (1 : F) - 1 = upperJordanBlock 2 (0 : F) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [upperJordanBlock_apply]
      dsimp only [F₂_raw]
      rw [← blockDirectSum_one (m := p - 1 + 2) (n := q - 1), ← blockDirectSum_sub,
        ← blockDirectSum_one (m := p - 1) (n := 2), ← blockDirectSum_sub, sub_self, sub_self, hJ]
    have hraw : F₂_raw - 1 =
        Matrix.of fun i j : Fin ((p - 1 + 2) + (q - 1)) ↦
          if (i : ℕ) = p - 1 ∧ (j : ℕ) = p then 1 else 0 := by
      rw [hsub]; ext i j
      obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective i <;>
        obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective j
      · simp only [finSumFinEquiv_apply_left, blockDirectSum_apply_castAdd_castAdd,
          Matrix.of_apply, Fin.val_castAdd]
        obtain ⟨a₁ | a₂, rfl⟩ := finSumFinEquiv.surjective a <;>
          obtain ⟨b₁ | b₂, rfl⟩ := finSumFinEquiv.surjective b
        · simp [show ¬ ((a₁ : ℕ) = p - 1 ∧ (b₁ : ℕ) = p) by have := a₁.isLt; omega]
        · simp [show ¬ ((a₁ : ℕ) = p - 1 ∧ p - 1 + (b₂ : ℕ) = p) by have := a₁.isLt; omega]
        · have := b₁.isLt; simp [show ¬ (b₁ : ℕ) = p by omega]
        · simp only [finSumFinEquiv_apply_right, blockDirectSum_apply_natAdd_natAdd,
            upperJordanBlock_apply, Fin.val_natAdd]
          fin_cases a₂ <;> fin_cases b₂ <;>
            simp [show p - 1 + 1 = p by omega, show p - 1 ≠ p by omega, show p ≠ p - 1 by omega]
      · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          show ¬ ((a : ℕ) = p - 1 ∧ p - 1 + 2 + (b : ℕ) = p) by have := a.isLt; omega]
      · simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          show ¬ (p - 1 + 2 + (a : ℕ) = p - 1 ∧ (b : ℕ) = p) by omega]
      · simp [finSumFinEquiv_apply_right,
          show ¬ (p - 1 + 2 + (a : ℕ) = p - 1 ∧ p - 1 + 2 + (b : ℕ) = p) by omega]
    have hE_sub : F₂ - 1 = E := by
      ext i j
      rw [show (F₂ - 1) i j = (F₂_raw - 1) (e₂.symm i) (e₂.symm j) by
        simp [F₂, Matrix.one_apply, e₂.symm.apply_eq_iff_eq], hraw]
      simp [E, k₀, k₁, e₂, Fin.ext_iff]
    exact (sub_eq_iff_eq_add.mp hE_sub).trans (add_comm E 1)
  have hmulE : ∀ i j : Fin (p + q), (F₁ * E) i j = if j = k₁ then F₁ i k₀ else 0 := by
    intro i j; rw [Matrix.mul_apply]
    split_ifs with hj
    · subst hj; rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ k₀)]
      · simp [E]
      · intro t _ ht; simp [E, ht]
    · exact Finset.sum_eq_zero fun t _ ↦ by simp [E, hj]
  have hprod : F₁ * F₂ = F₁ + F₁ * E := by rw [hF₂_eq, mul_add, mul_one]
  have htri : (F₁ * F₂).IsUpperTriangular := by
    intro i j hij; rw [hprod, Matrix.add_apply, hmulE]
    have h2 : (if j = k₁ then F₁ i k₀ else 0) = 0 := by
      split_ifs with hj
      · subst hj; dsimp only [F₁]
        exact blockDirectSum_upperJordanBlock_isUpperTriangular p q
          (Fin.lt_def.mpr (by have : (k₁ : ℕ) < (i : ℕ) := hij; dsimp [k₀, k₁] at this ⊢; omega))
      · rfl
    dsimp only [F₁]
    rw [blockDirectSum_upperJordanBlock_isUpperTriangular p q hij, h2, add_zero]
  have hdiag : ∀ i : Fin (p + q), (F₁ * F₂) i i = 1 := by
    intro i; dsimp only [F₁] at *
    rw [hprod, Matrix.add_apply, hmulE, blockDirectSum_upperJordanBlock_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    split_ifs with hi
    · subst hi; rw [blockDirectSum_upperJordanBlock_isUpperTriangular p q
        (Fin.lt_def.mpr (by dsimp [k₀, k₁]; omega)), add_zero]
    · rw [add_zero]
  have hsuper : ∀ i j : Fin (p + q), (j : ℕ) = (i : ℕ) + 1 → (F₁ * F₂) i j = 1 := by
    intro i j hij; rw [hprod, Matrix.add_apply, hmulE]; dsimp only [F₁]
    rw [blockDirectSum_upperJordanBlock_apply, ite_eq_right_iff.mpr (fun h ↦ by subst h; omega)]
    by_cases hj : j = k₁
    · subst hj; obtain rfl : i = k₀ := Fin.ext (by dsimp [k₀, k₁] at hij ⊢; omega)
      have hnot : ¬ ((k₁ : ℕ) = (k₀ : ℕ) + 1 ∧ (k₀ : ℕ) + 1 ≠ p) := by dsimp [k₀, k₁]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_add,
        blockDirectSum_upperJordanBlock_apply]; simp
    · have hneq : (i : ℕ) + 1 ≠ p := fun heq ↦ hj (Fin.ext (by dsimp [k₁]; omega))
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hij, hneq⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hj), add_zero]
  have hsimJ : IsSimilar (F₁ * F₂) (upperJordanBlock (p + q) (1 : F)) :=
    Matrix.isSimilar_upperJordanBlock_of_superdiag_ne_zero (F₁ * F₂) htri 1 1 hdiag hsuper
      one_ne_zero
  have hJ_pq : IsProdAtMostCommutators 2 2 (upperJordanBlock (p + q) (1 : F)) :=
    isProdAtMostCommutators_of_isSimilar hsimJ (isProdAtMostCommutators_iff.mpr
      ⟨2, le_rfl, isProdOfCommutators_mul
        (isProdOfCommutators_one_iff.mpr hF₁) (isProdOfCommutators_one_iff.mpr hF₂)⟩)
  let e : Fin (p + q) ≃ Fin n := finCongr hpq
  have hJ_re : (upperJordanBlock (p + q) (1 : F)).reindex e e = upperJordanBlock n (1 : F) := by
    ext i j; rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    simp only [upperJordanBlock_apply, e.symm.apply_eq_iff_eq]
    rw [show (e.symm i : ℕ) = (i : ℕ) from finCongr_apply_coe hpq.symm i,
      show (e.symm j : ℕ) = (j : ℕ) from finCongr_apply_coe hpq.symm j]
  rw [← hJ_re]; exact isProdAtMostCommutators_reindex e hJ_pq

end JordanBlockCommutators

end Papers.arxiv_2409_13339
