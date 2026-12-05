/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.PfaffianIdentity
public import Papers.arxiv_2404_00281.PfaffianOneFactor

import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Stembridge's Sign-Change Lemma, Alternating/Block-Pfaffian Toolkit, and Real Bridge

Extends `Papers.arxiv_2404_00281.PfaffianOneFactor` with Stembridge's 1-factor sign-change
lemma (Adv. Math. 83 (1990), Lemma 2.1), a characteristic-free alternating/block-Pfaffian matrix
toolkit, and the equivalence with `ProbabilityTheory.pfaffian` for real alternating matrices.
All declarations live in `namespace Papers.arxiv_2404_00281`.

## Main declarations

* `Matrix.OneFactor.swapVertices`, `Matrix.oneFactorSign_swapVertices`,
  `Matrix.exists_oneFactorSign_swapVertices_eq_self`: vertex-swap conjugation & sign reversal.
* `Matrix.IsAlternating.pfaffian_{submatrix_perm,congr_swap,eq_zero_of_row_zero}`,
  `Matrix.IsAlternating.pfaffian_eq_zero_of_{col_zero,col_eq_smul,col_eq,row_eq}`,
  `Matrix.IsAlternating.pfaffian_{row,col_last,row_last}`, `Matrix.predAboveIdx`,
  `Matrix.erasePairEmb`, `Matrix.IsAlternating.pfaffian_{border,row_zero,col}_single_nonzero`,
  `Matrix.skewBlock`, `Matrix.IsAlternating.skewBlock`, `Matrix.pfaffian_skewBlock_zero_diag`,
  `Matrix.pfaffian_skewBlock_zero_diag_rev`: Laplace expansions & block-Pfaffian toolkit.
* `Matrix.IsAlternating.pfaffian_eq_probabilityTheory_pfaffian`,
  `Matrix.pfaffian_eq_probabilityTheory_pfaffian`: bridge to `ProbabilityTheory.pfaffian`.
* `Matrix.oneFactor_fin_{two,four}_benchmark`, `Matrix.pfaffian_skewBlock_four_example`,
  `Matrix.pfaffian_toolkit_fin_four_witness`: concrete `2 × 2` and `4 × 4` witnesses.

## Source correspondence & errata

* `stembridge_Mar29.tex`, Sections 3.2–4.2. Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00281

namespace Matrix

open _root_.Matrix PaperLib.Matrix

/-! ### 1. Vertex-Swap Conjugation and Stembridge's Sign-Change Lemma -/

section StembridgeSignChange

/-- Conjugates a 1-factor `π : OneFactor n` by `Equiv.swap i j`, exchanging `i` and `j`. -/
def OneFactor.swapVertices {n : ℕ} (π : OneFactor n) (i j : Fin (2 * n)) : OneFactor n where
  toPerm := Equiv.swap i j * π.toPerm * Equiv.swap i j
  mul_self := by
    simp only [mul_assoc, Equiv.swap_mul_self_mul]
    rw [← mul_assoc π.toPerm, π.mul_self, one_mul, Equiv.swap_mul_self]
  apply_ne' k h := π.apply_ne (Equiv.swap i j k) ((Equiv.swap i j).injective (by
    simpa [_root_.Equiv.Perm.mul_apply, Equiv.swap_apply_self] using h))

/-- Definitional unfolding of `Matrix.OneFactor.swapVertices` on `toPerm`. -/
theorem OneFactor.swapVertices_toPerm {n : ℕ} (π : OneFactor n) (i j : Fin (2 * n)) :
    (π.swapVertices i j).toPerm = Equiv.swap i j * π.toPerm * Equiv.swap i j := rfl
@[simp, grind =] theorem OneFactor.swapVertices_apply {n : ℕ} (π : OneFactor n)
    (i j k : Fin (2 * n)) : π.swapVertices i j k = Equiv.swap i j (π (Equiv.swap i j k)) := rfl
@[simp] theorem OneFactor.swapVertices_self {n : ℕ} (π : OneFactor n) (i : Fin (2 * n)) :
    π.swapVertices i i = π := by ext k; simp
/-- Symmetry of `Matrix.OneFactor.swapVertices` in the swapped vertices `i` and `j`. -/
theorem OneFactor.swapVertices_comm {n : ℕ} (π : OneFactor n) (i j : Fin (2 * n)) :
    π.swapVertices i j = π.swapVertices j i := by ext k; simp [Equiv.swap_comm]
@[simp] theorem OneFactor.swapVertices_involutive {n : ℕ} (π : OneFactor n)
    (i j : Fin (2 * n)) : (π.swapVertices i j).swapVertices i j = π := by ext k; simp
@[simp] theorem oneFactorOfPerm_swap_mul {n : ℕ} (i j : Fin (2 * n))
    (σ : _root_.Equiv.Perm (Fin (2 * n))) :
    oneFactorOfPerm (Equiv.swap i j * σ) = (oneFactorOfPerm σ).swapVertices i j := by
  ext k; simp [_root_.Equiv.Perm.mul_apply, Equiv.swap_inv]

/-- **Stembridge's Sign-Change Lemma** (J. R. Stembridge, Adv. Math. 83 (1990)). Let
`π : OneFactor n` and `i < j` satisfy `π i ≠ j`, `¬ (i < π i ∧ π i < j)`, and
`¬ (i < π j ∧ π j < j)`. Then `oneFactorSign (π.swapVertices i j) = -oneFactorSign π`. -/
theorem oneFactorSign_swapVertices {n : ℕ} (π : OneFactor n) {i j : Fin (2 * n)}
    (hij : i < j) (hpair : π i ≠ j)
    (hi : ¬ (i < π i ∧ π i < j)) (hj : ¬ (i < π j ∧ π j < j)) :
    oneFactorSign (π.swapVertices i j) = -oneFactorSign π := by
  let σ := permOfOneFactor π
  have hσ : IsPfaffianPerm σ := isPfaffianPerm_permOfOneFactor π
  have hσ_π : oneFactorOfPerm σ = π := oneFactorOfPerm_permOfOneFactor π
  let τ : _root_.Equiv.Perm (Fin (2 * n)) := Equiv.swap i j * σ
  have hτ_π : oneFactorOfPerm τ = π.swapVertices i j := by rw [oneFactorOfPerm_swap_mul, hσ_π]
  have hji_pair : π j ≠ i := fun h ↦ hpair ((π.apply_eq_iff).mpr h)
  have hswap_lt (a b : Fin (2 * n)) (hab : a < b) (hπa : π a = b) :
      Equiv.swap i j a < Equiv.swap i j b := by
    have hπb : π b = a := (π.apply_eq_iff).mp hπa
    rcases eq_or_ne a i with rfl | hai
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne' (hπa ▸ hpair), ← hπa]
      rcases lt_trichotomy j (π a) with hlt | heq | hgt
      · exact hlt
      · exact (hpair heq.symm).elim
      · exact (hi ⟨hπa ▸ hab, hgt⟩).elim
    · rcases eq_or_ne a j with rfl | haj
      · have hbi : b ≠ i := fun h ↦ (lt_asymm hij (h ▸ hab)).elim
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hab.ne']; exact hij.trans hab
      · rcases eq_or_ne b i with rfl | hbi
        · rw [Equiv.swap_apply_of_ne_of_ne hai haj, Equiv.swap_apply_left]; exact hab.trans hij
        · rcases eq_or_ne b j with rfl | hbj
          · rw [Equiv.swap_apply_of_ne_of_ne hai haj, Equiv.swap_apply_right, ← hπb]
            rcases lt_trichotomy (π b) i with hlt | heq | hgt
            · exact hlt
            · exact (hji_pair heq).elim
            · exact (hj ⟨hgt, hπb ▸ hab⟩).elim
          · rw [Equiv.swap_apply_of_ne_of_ne hai haj, Equiv.swap_apply_of_ne_of_ne hbi hbj]
            exact hab
  have hτ_pair : ∀ s : Fin n, τ ⟨2 * s.1, by omega⟩ < τ ⟨2 * s.1 + 1, by omega⟩ := fun s ↦
    hswap_lt _ _ (hσ.1 s) (by rw [← hσ_π]; exact oneFactorOfPerm_apply_even σ s)
  have hsign := sign_eq_oneFactorSign_of_pair_lt hτ_pair
  rw [hτ_π] at hsign
  rw [← hsign, show τ = Equiv.swap i j * σ from rfl, map_mul,
    _root_.Equiv.Perm.sign_swap hij.ne, sign_permOfOneFactor π, neg_one_mul]

/-- **Sharpness of Stembridge's non-betweenness hypothesis.** On `Fin 4`, `stdOneFactor 2` has
`π 0 = 1` strictly between `0` and `2`, and swapping `0` and `2` preserves the sign `1`. -/
theorem exists_oneFactorSign_swapVertices_eq_self :
    let π := stdOneFactor 2; let i : Fin 4 := 0; let j : Fin 4 := 2
    i < j ∧ π i ≠ j ∧ (i < π i ∧ π i < j) ∧
      oneFactorSign (π.swapVertices i j) = oneFactorSign π := by decide

end StembridgeSignChange

/-! ### 2. Alternating and Block-Pfaffian Matrix Toolkit -/

section MatrixToolkit

variable {R : Type*} [CommRing R]

/-- Reindexing a `2n × 2n` alternating matrix `M` along `σ` scales `hM.pfaffian` by `sign σ`. -/
theorem IsAlternating.pfaffian_submatrix_perm {n : ℕ}
    {M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hM : M.IsAlternating)
    (σ : _root_.Equiv.Perm (Fin (2 * n))) :
    (hM.submatrix σ).pfaffian = (_root_.Equiv.Perm.sign σ : R) * hM.pfaffian := by
  rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (hM.submatrix σ),
    PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hM,
    pfaffian_submatrix_perm_of_isAlt hM.transpose_eq_neg hM.diag_eq_zero σ]

/-- **Swapping two distinct indices negates the Pfaffian.** -/
theorem IsAlternating.pfaffian_congr_swap {n : ℕ}
    {M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hM : M.IsAlternating)
    {a b : Fin (2 * n)} (hab : a ≠ b) :
    (hM.submatrix (Equiv.swap a b)).pfaffian = -hM.pfaffian := by
  rw [IsAlternating.pfaffian_submatrix_perm hM (Equiv.swap a b),
    _root_.Equiv.Perm.sign_swap hab]; simp

/-- If a `2(m + 1) × 2(m + 1)` alternating matrix `M` has zero row `i`, then `hM.pfaffian = 0`. -/
theorem IsAlternating.pfaffian_eq_zero_of_row_zero {m : ℕ}
    {M : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating)
    (i : Fin (2 * (m + 1))) (hi : ∀ j, M i j = 0) : hM.pfaffian = 0 := by
  rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hM]
  exact _root_.Matrix.pfaffian_eq_zero_of_row_zero hM i hi

/-- If a `2(m + 1) × 2(m + 1)` alternating matrix `M` has zero col `j`, then `hM.pfaffian = 0`. -/
theorem IsAlternating.pfaffian_eq_zero_of_col_zero {m : ℕ}
    {M : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating)
    (j : Fin (2 * (m + 1))) (hj : ∀ i, M i j = 0) : hM.pfaffian = 0 :=
  IsAlternating.pfaffian_eq_zero_of_row_zero hM j fun k ↦ by rw [hM.apply_symm, hj k, neg_zero]

/-- **Characteristic-free Pfaffian vanishing under proportional columns.** -/
theorem IsAlternating.pfaffian_eq_zero_of_col_eq_smul {n : ℕ}
    {M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hM : M.IsAlternating)
    {i j : Fin (2 * n)} (hij : i ≠ j) (c : R) (hcol : ∀ k : Fin (2 * n), M k j = c * M k i) :
    hM.pfaffian = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let P : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
      _root_.Matrix.transvection i j (-c)
    have hcongr := hM.pfaffian_congr P
    rw [_root_.Matrix.det_transvection_of_ne i j hij (-c), one_mul] at hcongr
    rw [← hcongr]
    refine IsAlternating.pfaffian_eq_zero_of_col_zero (hM.congr P) j fun a ↦ ?_
    have hMP (k : Fin (2 * (m + 1))) : (M * P) k j = 0 := by
      have hmul : M * P = M + M * _root_.Matrix.single i j (-c) := by
        simp [P, _root_.Matrix.transvection, mul_add]
      rw [hmul, _root_.Matrix.add_apply, _root_.Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [hcol k]; ring
      · intro x _ hxi; simp [hxi.symm]
      · exact fun h ↦ (h (Finset.mem_univ i)).elim
    rw [_root_.Matrix.mul_assoc, _root_.Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hMP k, mul_zero]

/-- **Characteristic-free Pfaffian vanishing under equal columns.** -/
theorem IsAlternating.pfaffian_eq_zero_of_col_eq {n : ℕ}
    {M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hM : M.IsAlternating)
    {i j : Fin (2 * n)} (hij : i ≠ j) (hcol : ∀ k : Fin (2 * n), M k i = M k j) :
    hM.pfaffian = 0 :=
  IsAlternating.pfaffian_eq_zero_of_col_eq_smul hM hij 1 fun k ↦ by rw [one_mul, hcol k]

/-- **Characteristic-free Pfaffian vanishing under equal rows.** -/
theorem IsAlternating.pfaffian_eq_zero_of_row_eq {n : ℕ}
    {M : _root_.Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hM : M.IsAlternating)
    {i j : Fin (2 * n)} (hij : i ≠ j) (hrow : ∀ k : Fin (2 * n), M i k = M j k) :
    hM.pfaffian = 0 :=
  IsAlternating.pfaffian_eq_zero_of_col_eq hM hij fun k ↦ by
    rw [hM.apply_symm i k, hM.apply_symm j k, hrow k]

/-- **Arbitrary-row Laplace expansion of the Pfaffian** along any row `i : Fin (2 * (m + 1))`. -/
theorem IsAlternating.pfaffian_row {m : ℕ}
    {M : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating)
    (i : Fin (2 * (m + 1))) :
    hM.pfaffian = ∑ k : Fin (2 * m + 1), (-1 : R) ^ ((i : ℕ) + (k : ℕ)) *
      M i (i.succAbove k) * (hM.submatrix (i.succAbove ∘ k.succAbove)).pfaffian := by
  let σ : _root_.Equiv.Perm (Fin (2 * (m + 1))) := i.cycleRange.symm
  have hsign : (_root_.Equiv.Perm.sign σ : R) = (-1 : R) ^ (i : ℕ) := by
    rw [show _root_.Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (i : ℕ) by
      rw [_root_.Equiv.Perm.sign_symm, Fin.sign_cycleRange]]; simp
  have hinv : hM.pfaffian = (-1 : R) ^ (i : ℕ) * (hM.submatrix σ).pfaffian := by
    rw [IsAlternating.pfaffian_submatrix_perm hM σ, hsign, ← mul_assoc, ← pow_add,
      show (i : ℕ) + (i : ℕ) = 2 * (i : ℕ) by omega, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hinv, PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian (hM.submatrix σ), pfaffian_succ,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : ((M.submatrix σ σ).submatrix (Fin.succ ∘ k.succAbove)
      (Fin.succ ∘ k.succAbove)).pfaffian = (hM.submatrix (i.succAbove ∘ k.succAbove)).pfaffian := by
    rw [PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
      (hM.submatrix (i.succAbove ∘ k.succAbove))]
    congr 1; ext a b; simp [σ, Fin.cycleRange_symm_succ]
  rw [submatrix_apply, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, hsub, pow_add]; ring

/-- **Last-column Laplace expansion of the Pfaffian** along `Fin.last (2 * m + 1)`. -/
theorem IsAlternating.pfaffian_col_last {m : ℕ}
    {M : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating) :
    hM.pfaffian = ∑ k : Fin (2 * m + 1), (-1 : R) ^ (k : ℕ) *
      M k.castSucc (Fin.last (2 * m + 1)) *
      (hM.submatrix (Fin.castSucc ∘ k.succAbove)).pfaffian := by
  let lastIdx : Fin (2 * (m + 1)) := Fin.last (2 * m + 1)
  rw [IsAlternating.pfaffian_row hM lastIdx]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsa : lastIdx.succAbove = Fin.castSucc := by
    ext x; exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt lastIdx x (Fin.lt_def.mpr x.isLt))
  rw [hsa, Fin.val_last, hM.apply_symm k.castSucc lastIdx,
    show 2 * m + 1 + (k : ℕ) = 2 * m + ((k : ℕ) + 1) by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ]
  dsimp [lastIdx]; ring

/-- **Last-row Laplace expansion of the Pfaffian** along `Fin.last (2 * m + 1)`. -/
theorem IsAlternating.pfaffian_row_last {m : ℕ}
    {M : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating) :
    hM.pfaffian = ∑ k : Fin (2 * m + 1), (-1 : R) ^ ((k : ℕ) + 1) *
      M (Fin.last (2 * m + 1)) k.castSucc *
      (hM.submatrix (Fin.castSucc ∘ k.succAbove)).pfaffian := by
  rw [IsAlternating.pfaffian_col_last hM]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hM.apply_symm (Fin.last (2 * m + 1)) k.castSucc, pow_succ]; ring

/-- Index `k₀ : Fin n` satisfying `i.succAbove k₀ = j` for distinct `i ≠ j` in `Fin (n + 1)`. -/
def predAboveIdx {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) : Fin n :=
  if h : j < i then ⟨j.1, by have : j.1 < i.1 := h; have := i.isLt; omega⟩
  else ⟨j.1 - 1, by have := j.isLt; have := Fin.val_ne_of_ne hij; omega⟩
/-- Definitional unfolding of `Matrix.predAboveIdx`. -/
theorem predAboveIdx_def {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    predAboveIdx hij = if h : j < i then ⟨j.1, by have : j.1 < i.1 := h; have := i.isLt; omega⟩
      else ⟨j.1 - 1, by have := j.isLt; have := Fin.val_ne_of_ne hij; omega⟩ := rfl
@[simp, grind =] theorem val_predAboveIdx {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    (predAboveIdx hij : ℕ) = if j < i then (j : ℕ) else (j : ℕ) - 1 := by
  dsimp [predAboveIdx]; split_ifs <;> rfl
@[simp] theorem succAbove_predAboveIdx {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    i.succAbove (predAboveIdx hij) = j := by
  by_cases hji : j < i
  · have hlt : (predAboveIdx hij).castSucc < i := by
      rw [Fin.lt_def, Fin.val_castSucc, val_predAboveIdx, ite_eq_left hji]; exact hji
    rw [Fin.succAbove_of_castSucc_lt i _ hlt]; exact Fin.ext (by simp [hji])
  · have hij_lt : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne (not_lt.mp hji) (Fin.val_ne_of_ne hij)
    have hle : i ≤ (predAboveIdx hij).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc, val_predAboveIdx, ite_eq_right hji]; omega
    rw [Fin.succAbove_of_le_castSucc i _ hle]
    exact Fin.ext (by rw [Fin.val_succ, val_predAboveIdx, ite_eq_right hji]; omega)

/-- Canonical strictly increasing embedding `Fin (2 * m) ↪o Fin (2 * (m + 1))` omitting `i ≠ j`. -/
def erasePairEmb {m : ℕ} {i j : Fin (2 * (m + 1))} (hij : i ≠ j) :
    Fin (2 * m) ↪o Fin (2 * (m + 1)) :=
  (Fin.succAboveOrderEmb (predAboveIdx (n := 2 * m + 1) hij)).trans (Fin.succAboveOrderEmb i)
/-- Definitional unfolding of `Matrix.erasePairEmb`. -/
theorem erasePairEmb_def {m : ℕ} {i j : Fin (2 * (m + 1))} (hij : i ≠ j) :
    erasePairEmb hij = (Fin.succAboveOrderEmb (predAboveIdx (n := 2 * m + 1) hij)).trans
      (Fin.succAboveOrderEmb i) := rfl
@[simp, grind =] theorem coe_erasePairEmb {m : ℕ} {i j : Fin (2 * (m + 1))} (hij : i ≠ j) :
    (erasePairEmb hij : Fin (2 * m) → Fin (2 * (m + 1))) =
      i.succAbove ∘ (predAboveIdx (n := 2 * m + 1) hij).succAbove := rfl
/-- `Matrix.erasePairEmb hij` never hits `i`. -/
theorem erasePairEmb_ne_left {m : ℕ} {i j : Fin (2 * (m + 1))} (hij : i ≠ j) (r : Fin (2 * m)) :
    erasePairEmb hij r ≠ i := Fin.succAbove_ne i _
/-- `Matrix.erasePairEmb hij` never hits `j`. -/
theorem erasePairEmb_ne_right {m : ℕ} {i j : Fin (2 * (m + 1))} (hij : i ≠ j) (r : Fin (2 * m)) :
    erasePairEmb hij r ≠ j := fun h ↦
  Fin.succAbove_ne (predAboveIdx (n := 2 * m + 1) hij) r
    (Fin.succAbove_right_injective (h.trans (succAbove_predAboveIdx (n := 2 * m + 1) hij).symm))
/-- `Matrix.erasePairEmb` depends only on the unordered pair `{i, j}`. -/
theorem erasePairEmb_symm {m : ℕ} {i j : Fin (2 * (m + 1))} (hij : i ≠ j) :
    erasePairEmb hij.symm = erasePairEmb hij := by
  let S : Finset (Fin (2 * (m + 1))) := (Finset.univ.erase i).erase j
  have hcard : S.card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
  have hu1 := Finset.orderEmbOfFin_unique hcard (fun r ↦ Finset.mem_erase.mpr
    ⟨erasePairEmb_ne_right hij r, Finset.mem_erase.mpr ⟨erasePairEmb_ne_left hij r,
      Finset.mem_univ _⟩⟩) (erasePairEmb hij).strictMono
  have hu2 := Finset.orderEmbOfFin_unique hcard (fun r ↦ Finset.mem_erase.mpr
    ⟨erasePairEmb_ne_left hij.symm r, Finset.mem_erase.mpr ⟨erasePairEmb_ne_right hij.symm r,
      Finset.mem_univ _⟩⟩) (erasePairEmb hij.symm).strictMono
  exact RelEmbedding.ext fun r ↦ congrFun (hu2.trans hu1.symm) r

/-- **Single-nonzero row cofactor reduction** for a `2(m + 1) × 2(m + 1)` alternating matrix. -/
theorem IsAlternating.pfaffian_border_single_nonzero {m : ℕ}
    {M : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating)
    {i j : Fin (2 * (m + 1))} (hij : i ≠ j)
    (hzero : ∀ k : Fin (2 * (m + 1)), k ≠ i → k ≠ j → M i k = 0) :
    hM.pfaffian =
      (if j < i then (-1 : R) ^ ((i : ℕ) + (j : ℕ)) else (-1 : R) ^ ((i : ℕ) + (j : ℕ) - 1)) *
        M i j * (hM.submatrix (erasePairEmb hij)).pfaffian := by
  let k₀ : Fin (2 * m + 1) := predAboveIdx (n := 2 * m + 1) hij
  rw [IsAlternating.pfaffian_row hM i, Finset.sum_eq_single k₀]
  · rw [succAbove_predAboveIdx (n := 2 * m + 1) hij,
      show i.succAbove ∘ k₀.succAbove = ⇑(erasePairEmb hij) from rfl]
    congr 2; rw [show (k₀ : ℕ) = (predAboveIdx (n := 2 * m + 1) hij : ℕ) from rfl,
      val_predAboveIdx]
    split_ifs with hji
    · rfl
    · have : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne (not_lt.mp hji) (Fin.val_ne_of_ne hij)
      congr 1; omega
  · intro k _ hk
    rw [hzero _ (Fin.succAbove_ne i k) fun h ↦ hk (Fin.succAbove_right_injective
      (h.trans (succAbove_predAboveIdx (n := 2 * m + 1) hij).symm)), mul_zero, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- **First-row single-nonzero cofactor reduction.** -/
theorem IsAlternating.pfaffian_row_zero_single_nonzero {m : ℕ}
    {M : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating)
    (k : Fin (2 * m + 1)) (hzero : ∀ l : Fin (2 * m + 1), l ≠ k → M 0 l.succ = 0) :
    hM.pfaffian =
      (-1 : R) ^ (k : ℕ) * M 0 k.succ * (hM.submatrix (Fin.succ ∘ k.succAbove)).pfaffian := by
  rw [IsAlternating.pfaffian_row hM 0, Finset.sum_eq_single k]
  · simp [Fin.succAbove_zero]
  · intro l _ hlk; rw [Fin.succAbove_zero, hzero l hlk, mul_zero, zero_mul]
  · exact fun h ↦ (h (Finset.mem_univ k)).elim

/-- **Single-nonzero column cofactor reduction.** -/
theorem IsAlternating.pfaffian_col_single_nonzero {m : ℕ}
    {M : _root_.Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating)
    {i j : Fin (2 * (m + 1))} (hij : i ≠ j)
    (hzero : ∀ k : Fin (2 * (m + 1)), k ≠ i → k ≠ j → M k j = 0) :
    hM.pfaffian =
      (if i < j then (-1 : R) ^ ((i : ℕ) + (j : ℕ) - 1) else (-1 : R) ^ ((i : ℕ) + (j : ℕ))) *
        M i j * (hM.submatrix (erasePairEmb hij)).pfaffian := by
  rw [IsAlternating.pfaffian_border_single_nonzero hM hij.symm fun k hkj hki ↦ by
      rw [hM.apply_symm k j, hzero k hki hkj, neg_zero],
    hM.apply_symm i j, erasePairEmb_symm hij]
  by_cases hij_lt : i < j
  · rw [ite_eq_left hij_lt, ite_eq_left hij_lt,
      show (j : ℕ) + (i : ℕ) = ((i : ℕ) + (j : ℕ) - 1) + 1 by omega, pow_succ]; ring
  · have : (j : ℕ) < (i : ℕ) := lt_of_le_of_ne (not_lt.mp hij_lt) (Fin.val_ne_of_ne hij.symm)
    rw [ite_eq_right hij_lt, ite_eq_right hij_lt,
      show (i : ℕ) + (j : ℕ) = ((j : ℕ) + (i : ℕ) - 1) + 1 by omega, pow_succ]; ring

section SkewBlock
variable {S : Type*} [Neg S] {r s : ℕ}
  (A : _root_.Matrix (Fin r) (Fin r) S) (B : _root_.Matrix (Fin r) (Fin s) S)
  (C : _root_.Matrix (Fin s) (Fin s) S)

/-- **`2 × 2` block skew-symmetric matrix** `[[A, B], [-Bᵀ, C]]` on `Fin (r + s)`. -/
def skewBlock : _root_.Matrix (Fin (r + s)) (Fin (r + s)) S :=
  (fromBlocks A B (-Bᵀ) C).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
/-- Definitional unfolding of `Matrix.skewBlock`. -/
theorem skewBlock_def :
    skewBlock A B C =
      (fromBlocks A B (-Bᵀ) C).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
@[simp, grind =] theorem skewBlock_castAdd_castAdd (i j : Fin r) :
    skewBlock A B C (Fin.castAdd s i) (Fin.castAdd s j) = A i j := by simp [skewBlock_def]
@[simp, grind =] theorem skewBlock_castAdd_natAdd (i : Fin r) (j : Fin s) :
    skewBlock A B C (Fin.castAdd s i) (Fin.natAdd r j) = B i j := by simp [skewBlock_def]
@[simp, grind =] theorem skewBlock_natAdd_castAdd (i : Fin s) (j : Fin r) :
    skewBlock A B C (Fin.natAdd r i) (Fin.castAdd s j) = -B j i := by simp [skewBlock_def]
@[simp, grind =] theorem skewBlock_natAdd_natAdd (i j : Fin s) :
    skewBlock A B C (Fin.natAdd r i) (Fin.natAdd r j) = C i j := by simp [skewBlock_def]

end SkewBlock

/-- If `A` and `C` are alternating over an additive group `G`, so is `skewBlock A B C`. -/
theorem IsAlternating.skewBlock {G : Type*} [AddGroup G] {r s : ℕ}
    {A : _root_.Matrix (Fin r) (Fin r) G} {C : _root_.Matrix (Fin s) (Fin s) G}
    (hA : A.IsAlternating) (B : _root_.Matrix (Fin r) (Fin s) G) (hC : C.IsAlternating) :
    (skewBlock A B C).IsAlternating :=
  (isAlternating_iff.mpr
    ⟨by simp [fromBlocks_transpose, fromBlocks_neg, hA.transpose_eq_neg, hC.transpose_eq_neg],
     by rintro (i | j) <;> simp [hA.diag_eq_zero, hC.diag_eq_zero]⟩).submatrix
    finSumFinEquiv.symm

/-- **Off-diagonal block Pfaffian identity**: `Pf [[0, B], [-Bᵀ, 0]] = (-1)^(m*(m-1)/2) * B.det`. -/
theorem pfaffian_skewBlock_zero_diag {m : ℕ} (B : _root_.Matrix (Fin m) (Fin m) R) :
    (((IsAlternating.skewBlock isAlternating_zero B isAlternating_zero).submatrix
      (finCongr (two_mul m)))).pfaffian =
      (-1 : R) ^ (m * (m - 1) / 2) * B.det := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m)).symm
  let P : _root_.Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
    (fromBlocks (1 : _root_.Matrix (Fin m) (Fin m) R) 0 0 B).submatrix e.symm e.symm
  have hP_det : P.det = B.det := by
    change ((fromBlocks (1 : _root_.Matrix (Fin m) (Fin m) R) 0 0 B).reindex e e).det = B.det
    rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]
  have hsplit_e : (symplecticSplit R m).submatrix e e =
      fromBlocks (0 : _root_.Matrix (Fin m) (Fin m) R) 1 (-1) 0 := by
    have heL (k : Fin m) : e (Sum.inl k) = ⟨k.1, by omega⟩ := Fin.ext (by simp [e])
    have heR (k : Fin m) : e (Sum.inr k) = ⟨k.1 + m, by omega⟩ := Fin.ext (by simp [e, add_comm])
    ext (i | i) (j | j)
    · simpa [heL] using symplecticSplit_apply_lt_lt R i j
    · simpa [heL, heR, _root_.Matrix.one_apply, Fin.ext_iff] using
        symplecticSplit_apply_lt_add R i j
    · by_cases hij : i = j
      · subst hij; simpa [heL, heR, _root_.Matrix.one_apply] using
          symplecticSplit_apply_add_lt R i i
      · simpa [heL, heR, _root_.Matrix.one_apply, hij, Fin.ext_iff] using
          symplecticSplit_apply_add_lt R i j
    · simpa [heR] using symplecticSplit_apply_add_add R i j
  have hcongr_eq : Pᵀ * symplecticSplit R m * P =
      (skewBlock (0 : _root_.Matrix (Fin m) (Fin m) R) B 0).submatrix
        (finCongr (two_mul m)) (finCongr (two_mul m)) := by
    have hmul : (Pᵀ * symplecticSplit R m * P).submatrix e e =
        (P.submatrix e e)ᵀ * (symplecticSplit R m).submatrix e e * P.submatrix e e := by
      ext x y; simp only [_root_.Matrix.submatrix_apply, _root_.Matrix.mul_apply,
        _root_.Matrix.transpose_apply]
      rw [← e.sum_comp]; exact Finset.sum_congr rfl fun u _ ↦ congrArg (· * _) (e.sum_comp _).symm
    have hP_e : P.submatrix e e = fromBlocks 1 0 0 B := by ext x y; simp [P]
    have hrhs_e : ((skewBlock 0 B 0).submatrix (finCongr (two_mul m))
        (finCongr (two_mul m))).submatrix e e = fromBlocks 0 B (-Bᵀ) 0 := by
      ext x y; simp [e, skewBlock_def]
    have he_eq : (Pᵀ * symplecticSplit R m * P).submatrix e e =
        ((skewBlock (0 : _root_.Matrix (Fin m) (Fin m) R) B 0).submatrix
          (finCongr (two_mul m)) (finCongr (two_mul m))).submatrix e e := by
      rw [hmul, hP_e, hsplit_e, hrhs_e, fromBlocks_transpose, transpose_one, transpose_zero,
        fromBlocks_multiply, fromBlocks_multiply]; simp
    ext x y; obtain ⟨u, rfl⟩ := e.surjective x; obtain ⟨v, rfl⟩ := e.surjective y
    exact congrFun (congrFun he_eq u) v
  have hpf := (isAlternating_symplecticSplit R m).pfaffian_congr P
  refine (_root_.Matrix.IsAlternating.pfaffian_eq_of_eq _
    ((isAlternating_symplecticSplit R m).congr P) rfl
    fun i j ↦ congrFun (congrFun hcongr_eq.symm i) j).trans ?_
  rw [hpf, hP_det, pfaffian_symplecticSplit R m, mul_comm]

private lemma finRotate_mul_viaCastSucc_revPerm (m : ℕ) :
    finRotate (m + 1) *
      (Fin.revPerm : _root_.Equiv.Perm (Fin m)).viaFintypeEmbedding Fin.castSuccEmb =
      (Fin.revPerm : _root_.Equiv.Perm (Fin (m + 1))) := by
  ext i; refine Fin.lastCases ?_ (fun x ↦ ?_) i
  · rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
      (by rintro ⟨x, hx⟩; exact Fin.castSucc_ne_last x hx), finRotate_last, Fin.revPerm_apply,
      Fin.rev_last]
  · rw [_root_.Equiv.Perm.mul_apply, ← Fin.castSuccEmb_apply,
      _root_.Equiv.Perm.viaFintypeEmbedding_apply_image, Fin.castSuccEmb_apply,
      _root_.coe_finRotate_of_ne_last (Fin.castSucc_ne_last _), Fin.revPerm_apply,
      Fin.revPerm_apply]
    simp only [Fin.castSuccEmb_apply, Fin.val_castSucc, Fin.val_rev]; omega

private lemma sign_revPerm : ∀ m : ℕ,
    _root_.Equiv.Perm.sign (Fin.revPerm : _root_.Equiv.Perm (Fin m)) =
      (-1 : ℤˣ) ^ (m * (m - 1) / 2)
  | 0 => by simp [Subsingleton.elim (Fin.revPerm : _root_.Equiv.Perm (Fin 0)) 1]
  | m + 1 => by
    rw [← finRotate_mul_viaCastSucc_revPerm m, map_mul, _root_.sign_finRotate,
      _root_.Equiv.Perm.viaFintypeEmbedding_sign, sign_revPerm m, ← pow_add]
    congr 1; simp only [Nat.add_sub_cancel]
    have : 2 * m + m * (m - 1) = (m + 1) * m := by
      cases m with | zero => simp | succ q => simp only [Nat.add_sub_cancel]; ring
    have := (Nat.even_mul_pred_self m).two_dvd; omega

/-- **Column-reversed off-diagonal block Pfaffian identity.** When `B i j = H i j.rev`,
`Pf [[0, B], [-Bᵀ, 0]] = H.det`. -/
theorem pfaffian_skewBlock_zero_diag_rev {m : ℕ} (H : _root_.Matrix (Fin m) (Fin m) R) :
    (((IsAlternating.skewBlock isAlternating_zero (H.submatrix id Fin.revPerm)
      isAlternating_zero).submatrix (finCongr (two_mul m)))).pfaffian = H.det := by
  rw [pfaffian_skewBlock_zero_diag, det_permute', sign_revPerm]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
    Int.cast_one, ← mul_assoc, ← pow_add]
  rw [show m * (m - 1) / 2 + m * (m - 1) / 2 = 2 * (m * (m - 1) / 2) by omega,
    pow_mul, neg_one_sq, one_pow, one_mul]

end MatrixToolkit

/-! ### 3. Bridge to the Real Algebraic Pfaffian -/

section ProbabilityTheoryBridge

private def pairFinEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun i := (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, by omega⟩)
  left_inv := fun ⟨s, r⟩ ↦ Prod.ext (Fin.ext (by fin_cases r <;> (dsimp; omega)))
    (Fin.ext (by fin_cases r <;> (dsimp; omega)))
  right_inv i := Fin.ext (by dsimp; omega)

private def hyperoctPerm {m : ℕ} (β : _root_.Equiv.Perm (Fin m)) (b : Fin m → Bool) :
    _root_.Equiv.Perm (Fin (2 * m)) :=
  (pairFinEquiv m).permCongr
    (Equiv.prodCongrLeft (fun _ : Fin 2 ↦ β) *
      Equiv.prodCongrRight (fun s : Fin m ↦ if b s then Equiv.swap 0 1 else 1))

private lemma hyperoctPerm_apply_even {m : ℕ} (β : _root_.Equiv.Perm (Fin m))
    (b : Fin m → Bool) (s : Fin m) : hyperoctPerm β b ⟨2 * s.1, by omega⟩ =
      if b s then ⟨2 * (β s).1 + 1, by omega⟩ else ⟨2 * (β s).1, by omega⟩ := by
  rw [show (⟨2 * s.1, by omega⟩ : Fin (2 * m)) = pairFinEquiv m (s, 0) from
      Fin.ext (by simp [pairFinEquiv]), hyperoctPerm, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, _root_.Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply,
    Equiv.prodCongrLeft_apply]
  cases b s <;> exact Fin.ext (by simp [pairFinEquiv])

private lemma hyperoctPerm_apply_odd {m : ℕ} (β : _root_.Equiv.Perm (Fin m))
    (b : Fin m → Bool) (s : Fin m) : hyperoctPerm β b ⟨2 * s.1 + 1, by omega⟩ =
      if b s then ⟨2 * (β s).1, by omega⟩ else ⟨2 * (β s).1 + 1, by omega⟩ := by
  rw [show (⟨2 * s.1 + 1, by omega⟩ : Fin (2 * m)) = pairFinEquiv m (s, 1) from
      Fin.ext (by simp [pairFinEquiv]), hyperoctPerm, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, _root_.Equiv.Perm.mul_apply, Equiv.prodCongrRight_apply,
    Equiv.prodCongrLeft_apply]
  cases b s <;> exact Fin.ext (by simp [pairFinEquiv])

private lemma hyperoctPerm_comm_stdOneFactor {m : ℕ} (β : _root_.Equiv.Perm (Fin m))
    (b : Fin m → Bool) :
    hyperoctPerm β b * (stdOneFactor m).toPerm = (stdOneFactor m).toPerm * hyperoctPerm β b := by
  ext i; let s : Fin m := ⟨i.1 / 2, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
  · rw [show i = ⟨2 * s.1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
      _root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply, OneFactor.toPerm_apply,
      OneFactor.toPerm_apply, stdOneFactor_even, hyperoctPerm_apply_even, hyperoctPerm_apply_odd]
    cases b s <;> simp
  · rw [show i = ⟨2 * s.1 + 1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
      _root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply, OneFactor.toPerm_apply,
      OneFactor.toPerm_apply, stdOneFactor_odd, hyperoctPerm_apply_even, hyperoctPerm_apply_odd]
    cases b s <;> simp

private lemma sign_hyperoctPerm {m : ℕ} (β : _root_.Equiv.Perm (Fin m)) (b : Fin m → Bool) :
    _root_.Equiv.Perm.sign (hyperoctPerm β b) = ∏ s : Fin m, if b s then (-1 : ℤˣ) else 1 := by
  rw [hyperoctPerm, _root_.Equiv.Perm.sign_permCongr, map_mul,
    _root_.Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two, Int.units_mul_self, one_mul,
    _root_.Equiv.Perm.sign_prodCongrRight]
  exact Finset.prod_congr rfl fun s _ ↦ by
    cases b s <;> simp [_root_.Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]

private lemma inv_permOfOneFactor_mul_comm {m : ℕ} (σ : _root_.Equiv.Perm (Fin (2 * m))) :
    ((permOfOneFactor (oneFactorOfPerm σ))⁻¹ * σ) * (stdOneFactor m).toPerm =
      (stdOneFactor m).toPerm * ((permOfOneFactor (oneFactorOfPerm σ))⁻¹ * σ) := by
  refine mul_inv_eq_iff_eq_mul.mp ?_
  have h2 := oneFactorOfPerm_toPerm (permOfOneFactor (oneFactorOfPerm σ))
  rw [oneFactorOfPerm_permOfOneFactor] at h2
  calc ((permOfOneFactor (oneFactorOfPerm σ))⁻¹ * σ) * (stdOneFactor m).toPerm *
          ((permOfOneFactor (oneFactorOfPerm σ))⁻¹ * σ)⁻¹
      = (permOfOneFactor (oneFactorOfPerm σ))⁻¹ * (σ * (stdOneFactor m).toPerm * σ⁻¹) *
          permOfOneFactor (oneFactorOfPerm σ) := by group
    _ = (stdOneFactor m).toPerm := by rw [← oneFactorOfPerm_toPerm σ, h2]; group

private noncomputable def invBeta {m : ℕ} (τ : _root_.Equiv.Perm (Fin (2 * m)))
    (hcomm : τ * (stdOneFactor m).toPerm = (stdOneFactor m).toPerm * τ) :
    _root_.Equiv.Perm (Fin m) :=
  Equiv.ofBijective (fun s ↦ ⟨(τ ⟨2 * s.1, by omega⟩).1 / 2, by omega⟩)
    (Finite.injective_iff_bijective.mp fun s₁ s₂ heq ↦ by
      have hdiv : (τ ⟨2 * s₁.1, by omega⟩).1 / 2 = (τ ⟨2 * s₂.1, by omega⟩).1 / 2 :=
        congrArg Fin.val heq
      by_cases hxy : τ ⟨2 * s₁.1, by omega⟩ = τ ⟨2 * s₂.1, by omega⟩
      · have := congrArg Fin.val ((τ : Fin (2 * m) ≃ Fin (2 * m)).injective hxy)
        exact Fin.ext (by dsimp at this; omega)
      · have hstd : stdOneFactor m (τ ⟨2 * s₁.1, by omega⟩) = τ ⟨2 * s₂.1, by omega⟩ := by
          ext; rw [val_stdOneFactor_apply]; have := Fin.val_ne_of_ne hxy; split_ifs <;> omega
        have h2 := congrFun (congrArg DFunLike.coe hcomm) ⟨2 * s₁.1, by omega⟩
        simp only [_root_.Equiv.Perm.mul_apply, OneFactor.toPerm_apply, stdOneFactor_even] at h2
        have hv := congrArg Fin.val ((τ : Fin (2 * m) ≃ Fin (2 * m)).injective (h2.trans hstd))
        dsimp at hv; omega)

private lemma val_invBeta {m : ℕ} (τ : _root_.Equiv.Perm (Fin (2 * m)))
    (hcomm : τ * (stdOneFactor m).toPerm = (stdOneFactor m).toPerm * τ) (s : Fin m) :
    (invBeta τ hcomm s).1 = (τ ⟨2 * s.1, by omega⟩).1 / 2 := rfl

private noncomputable def permEquivOneFactorProd (m : ℕ) :
    OneFactor m × _root_.Equiv.Perm (Fin m) × (Fin m → Bool) ≃
      _root_.Equiv.Perm (Fin (2 * m)) where
  toFun p := permOfOneFactor p.1 * hyperoctPerm p.2.1 p.2.2
  invFun σ :=
    let π := oneFactorOfPerm σ; let τ := (permOfOneFactor π)⁻¹ * σ
    (π, invBeta τ (inv_permOfOneFactor_mul_comm σ),
      fun s ↦ decide ((τ ⟨2 * s.1, by omega⟩).1 % 2 = 1))
  left_inv := fun ⟨π, β, b⟩ ↦ by
    have hπ : oneFactorOfPerm (permOfOneFactor π * hyperoctPerm β b) = π := by
      apply OneFactor.toPerm_injective
      calc (oneFactorOfPerm (permOfOneFactor π * hyperoctPerm β b)).toPerm
          = permOfOneFactor π * (hyperoctPerm β b * (stdOneFactor m).toPerm) *
              (hyperoctPerm β b)⁻¹ * (permOfOneFactor π)⁻¹ := by
              rw [oneFactorOfPerm_toPerm]; group
        _ = π.toPerm := by
              rw [hyperoctPerm_comm_stdOneFactor, ← mul_assoc, mul_inv_cancel_right,
                ← oneFactorOfPerm_toPerm, oneFactorOfPerm_permOfOneFactor]
    have hτ : (permOfOneFactor (oneFactorOfPerm (permOfOneFactor π * hyperoctPerm β b)))⁻¹ *
        (permOfOneFactor π * hyperoctPerm β b) = hyperoctPerm β b := by
      rw [hπ, inv_mul_cancel_left]
    dsimp only; refine Prod.ext hπ (Prod.ext (Equiv.ext fun s ↦ Fin.ext ?_) (funext fun s ↦ ?_))
    · rw [val_invBeta, hτ, hyperoctPerm_apply_even]; cases b s <;> (dsimp; omega)
    · dsimp only
      have hval := congrFun (congrArg DFunLike.coe hτ) ⟨2 * s.1, by omega⟩
      rw [hval, hyperoctPerm_apply_even]
      cases b s <;> simp [show (2 * (β s).1 + 1) % 2 = 1 by omega]
  right_inv σ := by
    dsimp only
    refine Eq.trans (congrArg (permOfOneFactor (oneFactorOfPerm σ) * ·) ?_)
      (mul_inv_cancel_left (permOfOneFactor (oneFactorOfPerm σ)) σ)
    let τ := (permOfOneFactor (oneFactorOfPerm σ))⁻¹ * σ
    have hcomm := inv_permOfOneFactor_mul_comm σ
    ext i; let s : Fin m := ⟨i.1 / 2, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one i.1 with hm | hm
    · rw [show i = ⟨2 * s.1, by omega⟩ from Fin.ext (by dsimp [s]; omega), hyperoctPerm_apply_even]
      by_cases hm' : (τ ⟨2 * s.1, by omega⟩).1 % 2 = 1 <;>
        · simp only [τ, hm', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, val_invBeta]
          dsimp only [τ] at hm'; omega
    · rw [show i = ⟨2 * s.1 + 1, by omega⟩ from Fin.ext (by dsimp [s]; omega),
        hyperoctPerm_apply_odd]
      have hodd : ((permOfOneFactor (oneFactorOfPerm σ))⁻¹ * σ) ⟨2 * s.1 + 1, by omega⟩ =
          stdOneFactor m
            (((permOfOneFactor (oneFactorOfPerm σ))⁻¹ * σ) ⟨2 * s.1, by omega⟩) := by
        simpa [_root_.Equiv.Perm.mul_apply, OneFactor.toPerm_apply, stdOneFactor_even] using
          congrFun (congrArg DFunLike.coe hcomm) ⟨2 * s.1, by omega⟩
      rw [hodd]
      by_cases hm' : (τ ⟨2 * s.1, by omega⟩).1 % 2 = 1 <;>
        · simp only [τ, hm', decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, val_invBeta]
          rw [val_stdOneFactor_apply]; dsimp only [τ] at hm'; split_ifs <;> omega

/-- **Bridge between `Matrix.IsAlternating.pfaffian` and `ProbabilityTheory.pfaffian`.** -/
theorem IsAlternating.pfaffian_eq_probabilityTheory_pfaffian {m : ℕ}
    {M : _root_.Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hM : M.IsAlternating) :
    hM.pfaffian = ProbabilityTheory.pfaffian M := by
  symm; rw [ProbabilityTheory.pfaffian_def, ← Equiv.sum_comp (permEquivOneFactorProd m)]
  have hterm (π : OneFactor m) (β : _root_.Equiv.Perm (Fin m)) (b : Fin m → Bool) :
      (_root_.Equiv.Perm.sign (permEquivOneFactorProd m (π, β, b)) : ℝ) *
          ∏ s : Fin m, M (permEquivOneFactorProd m (π, β, b) ⟨2 * s.1, by omega⟩)
            (permEquivOneFactorProd m (π, β, b) ⟨2 * s.1 + 1, by omega⟩) =
        (oneFactorSign π : ℝ) * ∏ p ∈ π.arcSet, M p.1 p.2 := by
    have hsgn : (_root_.Equiv.Perm.sign (permEquivOneFactorProd m (π, β, b)) : ℝ) =
        (oneFactorSign π : ℝ) * ∏ s : Fin m, (if b s then (-1 : ℝ) else 1) := by
      change (_root_.Equiv.Perm.sign (permOfOneFactor π * hyperoctPerm β b) : ℝ) = _
      rw [map_mul, sign_permOfOneFactor, sign_hyperoctPerm, Units.val_mul, Int.cast_mul,
        Units.coe_prod, Int.cast_prod]
      congr 1; exact Finset.prod_congr rfl fun s _ ↦ by cases b s <;> simp
    have hprod_s :
        (∏ s : Fin m, M (permEquivOneFactorProd m (π, β, b) ⟨2 * s.1, by omega⟩)
            (permEquivOneFactorProd m (π, β, b) ⟨2 * s.1 + 1, by omega⟩)) =
          (∏ s : Fin m, (if b s then (-1 : ℝ) else 1)) * ∏ p ∈ π.arcSet, M p.1 p.2 := by
      have hfac (s : Fin m) :
          M ((permOfOneFactor π * hyperoctPerm β b) ⟨2 * s.1, by omega⟩)
              ((permOfOneFactor π * hyperoctPerm β b) ⟨2 * s.1 + 1, by omega⟩) =
            (if b s then (-1 : ℝ) else 1) *
              M (permOfOneFactor π ⟨2 * (β s).1, by omega⟩)
                (permOfOneFactor π ⟨2 * (β s).1 + 1, by omega⟩) := by
        rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply, hyperoctPerm_apply_even,
          hyperoctPerm_apply_odd]
        cases b s
        · simp
        · simp only [↓reduceIte, neg_one_mul]; exact hM.apply_symm _ _
      simp_rw [permEquivOneFactorProd, Equiv.coe_fn_mk, hfac, Finset.prod_mul_distrib]
      congr 1
      rw [Equiv.prod_comp β (fun t : Fin m ↦ M (permOfOneFactor π ⟨2 * t.1, by omega⟩)
          (permOfOneFactor π ⟨2 * t.1 + 1, by omega⟩)),
        ← prod_arcSet_oneFactorOfPerm (isPfaffianPerm_permOfOneFactor π) (fun i j ↦ M i j),
        oneFactorOfPerm_permOfOneFactor]
    have hsq : (∏ s : Fin m, if b s then (-1 : ℝ) else 1) ^ 2 = 1 := by
      rw [sq, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun s _ ↦ by cases b s <;> simp
    rw [hsgn, hprod_s, ← mul_assoc, mul_assoc (oneFactorSign π : ℝ), ← sq, hsq, mul_one]
  simp_rw [Fintype.sum_prod_type, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [show (∑ π : OneFactor m, (oneFactorSign π : ℝ) * ∏ p ∈ π.arcSet, M p.1 p.2) =
      oneFactorPfaffian M from rfl, IsAlternating.oneFactorPfaffian_eq_pfaffian hM]
  have hp : ((2 : ℝ) ^ m * (m.factorial : ℝ)) ≠ 0 := by positivity
  push_cast; field_simp

/-- **Bridge between `Matrix.pfaffian` and `ProbabilityTheory.pfaffian`.** -/
theorem pfaffian_eq_probabilityTheory_pfaffian {m : ℕ}
    {M : _root_.Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hM : M.IsAlternating) :
    M.pfaffian = ProbabilityTheory.pfaffian M := by
  rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hM,
    IsAlternating.pfaffian_eq_probabilityTheory_pfaffian hM]

end ProbabilityTheoryBridge

/-! ### 4. Concrete `2 × 2` and `4 × 4` Non-Vacuity and Benchmark Checks -/

section Benchmarks

variable {R : Type*} [CommRing R]

/-- Concrete `2 × 2` check: the unique 1-factor on `Fin 2` has crossing number `0`, sign `1`, and
recovers `M 0 1` on any alternating `2 × 2` matrix. -/
theorem oneFactor_fin_two_benchmark :
    Fintype.card (OneFactor 1) = 1 ∧ crossingNumber (stdOneFactor 1) = 0 ∧
      oneFactorSign (stdOneFactor 1) = 1 ∧
      oneFactorPfaffian (of fun i j : Fin (2 * 1) ↦
        if i = 0 ∧ j = 1 then (7 : ℤ) else if i = 1 ∧ j = 0 then -7 else 0) = 7 := by
  refine ⟨by simpa using card_oneFactor 1, crossingNumber_stdOneFactor 1,
    oneFactorSign_stdOneFactor 1, ?_⟩; rw [oneFactorPfaffian_fin_two]; decide

/-- Concrete `4 × 4` 1-factor classification and crossing-sign benchmark. -/
theorem oneFactor_fin_four_benchmark :
    Fintype.card (OneFactor 2) = 3 ∧
      crossingNumber ((stdOneFactor 2).swapVertices 1 2) = 1 ∧
      oneFactorSign ((stdOneFactor 2).swapVertices 1 2) = -1 ∧
      crossingNumber ((stdOneFactor 2).swapVertices 0 2) = 0 ∧
      oneFactorSign ((stdOneFactor 2).swapVertices 0 2) = 1 := by
  refine ⟨by simpa using card_oneFactor 2, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Concrete `4 × 4` block-Pfaffian evaluation for `r = s = 2`. -/
theorem pfaffian_skewBlock_four_example (q qt h11 h12 h21 h22 : R) :
    let Q : _root_.Matrix (Fin 2) (Fin 2) R :=
      of fun i j ↦ if i = 0 ∧ j = 1 then q else if i = 1 ∧ j = 0 then -q else 0
    let Qt : _root_.Matrix (Fin 2) (Fin 2) R :=
      of fun i j ↦ if i = 0 ∧ j = 1 then qt else if i = 1 ∧ j = 0 then -qt else 0
    let H : _root_.Matrix (Fin 2) (Fin 2) R :=
      of fun i j ↦ if i = 0 ∧ j = 0 then h12 else if i = 0 ∧ j = 1 then h11
        else if i = 1 ∧ j = 0 then h22 else h21
    have hQ : Q.IsAlternating := isAlternating_iff.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Q], fun i ↦ by fin_cases i <;> simp [Q]⟩
    have hQt : Qt.IsAlternating := isAlternating_iff.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Qt], fun i ↦ by fin_cases i <;> simp [Qt]⟩
    (((IsAlternating.skewBlock hQ H hQt).submatrix
        (finCongr (by decide : 2 * 2 = 2 + 2)))).pfaffian =
      q * qt - h12 * h21 + h11 * h22 := by
  intro Q Qt H hQ hQt; rw [_root_.Matrix.IsAlternating.pfaffian_two]
  simp only [submatrix_apply, finCongr_apply]
  change (skewBlock Q H Qt) (Fin.castAdd 2 0) (Fin.castAdd 2 1) *
      (skewBlock Q H Qt) (Fin.natAdd 2 0) (Fin.natAdd 2 1) -
    (skewBlock Q H Qt) (Fin.castAdd 2 0) (Fin.natAdd 2 0) *
      (skewBlock Q H Qt) (Fin.castAdd 2 1) (Fin.natAdd 2 1) +
    (skewBlock Q H Qt) (Fin.castAdd 2 0) (Fin.natAdd 2 1) *
      (skewBlock Q H Qt) (Fin.castAdd 2 1) (Fin.natAdd 2 0) = _
  rw [skewBlock_castAdd_castAdd, skewBlock_natAdd_natAdd, skewBlock_castAdd_natAdd,
    skewBlock_castAdd_natAdd, skewBlock_castAdd_natAdd, skewBlock_castAdd_natAdd]
  simp [Q, Qt, H]

/-- Concrete `4 × 4` integer non-vacuity witness. -/
theorem pfaffian_toolkit_fin_four_witness :
    let M : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
      of fun i j ↦ if i = 0 ∧ j = 2 then 3 else if i = 2 ∧ j = 0 then -3
        else if i = 1 ∧ j = 3 then 5 else if i = 3 ∧ j = 1 then -5 else 0
    ∃ hM : M.IsAlternating, oneFactorPfaffian M = -15 ∧ hM.pfaffian = -15 ∧
      (hM.submatrix (Equiv.swap 0 1)).pfaffian = 15 := by
  intro M
  have hM : M.IsAlternating := isAlternating_iff.mpr
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  refine ⟨hM, ?_, ?_, ?_⟩
  · rw [oneFactorPfaffian_fin_four]; decide
  · rw [hM.pfaffian_two]; decide
  · rw [IsAlternating.pfaffian_congr_swap hM (by decide), hM.pfaffian_two]; decide

end Benchmarks

end Matrix

end Papers.arxiv_2404_00281
