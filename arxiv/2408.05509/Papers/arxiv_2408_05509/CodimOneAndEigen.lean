module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Nikseresht, Shohreh Namazi, Marziyeh
   Beygi Khormaei, "Linear Complementary Equi-Dual Codes", arXiv:2408.05509 (v1),
   https://arxiv.org/abs/2408.05509v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2408_05509.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Codimension-One LCED Classification, Eigenvalue Criteria, and Condition `\Pi_k` Consequences

Building on `Papers.arxiv_2408_05509.Basic`, this module formalizes the codimension-one and
dimension-one cases of `Conjecture \ref{guess}`, the eigenvalue `-1` criterion for non-LCED
standard-form matrices, row- and column-sum constancy under condition `\Pi_k`, and the
characteristic-free classification of `2 × 2` symmetric matrices with permutation eigenvalue `-1`.

## Main declarations

* `colMat`, `rowMat`: `k × 1` column and `1 × m` row matrix constructors (`@[simp]` API).
* `det_fromCols_one_col_mul_perm_mul_transpose`: determinant of `G * P_π * Gᵀ` for `G = (I_k | a)`
  and `π(k + 1) ≠ k + 1` (`Lemma \ref{l3}`).
* `det_one_add_sq_allOnes`, `not_isLCEDMatrix_fromCols_one_col_iff`,
  `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_fromCols_one_col`: `det (I_k + a^2 J_k)` and
  characterization of non-LCED `k × (k + 1)` standard-form matrices (`Theorem \ref{g4}`).
* `not_isLCEDMatrix_two_three_stdForm_iff`: `2 × 3` standard-form specialization (Example,
  lines 657–665).
* `not_isLCEDMatrix_fromCols_one_row_iff`,
  `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_fromCols_one_row`: characterization of non-LCED
  `1 × (m + 1)` standard-form matrices (`Corollary \ref{guess2}`).
* `hasEigenvalue_neg_one_perm_mul_of_not_isLCEDMatrix`,
  `hasEigenvalue_neg_one_mul_perm_of_not_isLCEDMatrix`,
  `hasEigenvalue_neg_one_mul_perm_mul_transpose_of_not_isLCEDMatrix`: `-1` is an eigenvalue of
  `A * Q * Aᵀ` and all of its row and column permutations (`Lemma \ref{eigen}`).
* `exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition`,
  `exists_rowSum_eq_of_not_isLCEDMatrix_of_piCondition`: constant column and row sums under
  `\Pi_k` / `\Pi_{n-k}` (`Proposition \ref{alpha}`).
* `rowSum_and_colSum_eq_one_of_char_two_odd`, `rowSum_and_colSum_eq_one_of_char_two_odd_even`:
  characteristic-2 odd-`k`, even-`n` corollary (`Corollary \ref{char2 odd k,n-k}`).
* `symm_two_eq_of_forall_perm_hasEigenvalue_neg_one`: characteristic-free classification of
  `2 × 2` symmetric matrices `M` with `-1` an eigenvalue of every `P * M` (`Lemma \ref{-1root2*2}`).

## Source correspondence (`main.tex`, `arXiv:2408.05509v1`)

* `\label{l3}` (L588–612): `det_fromCols_one_col_mul_perm_mul_transpose`
* `\label{g4}` (L615–654): `det_one_add_sq_allOnes`, `not_isLCEDMatrix_fromCols_one_col_iff`,
  `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_fromCols_one_col`
* Example (L657–665): `not_isLCEDMatrix_two_three_stdForm_iff`
* `\label{guess2}` (L668–685): `not_isLCEDMatrix_fromCols_one_row_iff`,
  `rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_fromCols_one_row`
* `\label{eigen}` (L688–701): `hasEigenvalue_neg_one_perm_mul_of_not_isLCEDMatrix`,
  `hasEigenvalue_neg_one_mul_perm_of_not_isLCEDMatrix`,
  `hasEigenvalue_neg_one_mul_perm_mul_transpose_of_not_isLCEDMatrix`
* `\label{alpha}` (L714–749): `exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition`,
  `exists_rowSum_eq_of_not_isLCEDMatrix_of_piCondition`
* `\label{char2 odd k,n-k}` (L752–761): `rowSum_and_colSum_eq_one_of_char_two_odd`,
  `rowSum_and_colSum_eq_one_of_char_two_odd_even`
* `\label{-1root2*2}` (L970–978): `symm_two_eq_of_forall_perm_hasEigenvalue_neg_one`

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2408_05509

/-! ### Column and row matrix constructors -/

section ColRowMat

/-- The `k × 1` column matrix with entries `a : Fin k → R`. -/
@[expose] def colMat {R : Type*} {k : ℕ} (a : Fin k → R) : Matrix (Fin k) (Fin 1) R :=
  Matrix.of fun i _ ↦ a i

/-- Entrywise evaluation of `colMat`. -/
@[simp]
theorem colMat_apply {R : Type*} {k : ℕ} (a : Fin k → R) (i : Fin k) (j : Fin 1) :
    colMat a i j = a i := rfl

/-- The `1 × m` row matrix with entries `a : Fin m → R`. -/
@[expose] def rowMat {R : Type*} {m : ℕ} (a : Fin m → R) : Matrix (Fin 1) (Fin m) R :=
  Matrix.of fun _ j ↦ a j

/-- Entrywise evaluation of `rowMat`. -/
@[simp]
theorem rowMat_apply {R : Type*} {m : ℕ} (a : Fin m → R) (i : Fin 1) (j : Fin m) :
    rowMat a i j = a j := rfl

/-- The transpose of `rowMat a` is `colMat a`. -/
@[simp]
theorem transpose_rowMat {R : Type*} {m : ℕ} (a : Fin m → R) :
    (rowMat a)ᵀ = colMat a := by ext i j; rfl

/-- The transpose of `colMat a` is `rowMat a`. -/
@[simp]
theorem transpose_colMat {R : Type*} {k : ℕ} (a : Fin k → R) :
    (colMat a)ᵀ = rowMat a := by ext i j; rfl

/-- Entrywise negation of `colMat a` is `colMat (-a)`. -/
@[simp]
theorem neg_colMat {R : Type*} [Neg R] {k : ℕ} (a : Fin k → R) :
    -colMat a = colMat (-a) := by ext i j; rfl

/-- Entrywise negation of `rowMat a` is `rowMat (-a)`. -/
@[simp]
theorem neg_rowMat {R : Type*} [Neg R] {m : ℕ} (a : Fin m → R) :
    -rowMat a = rowMat (-a) := by ext i j; rfl

end ColRowMat

/-! ### Codimension-one and dimension-one LCED classification (`\ref{l3}`, `\ref{g4}`,
`\ref{guess2}`) -/

section CodimOne

variable {F : Type*} [Field F]

/-- Any permutation of `Fin k ⊕ Fin 1` fixing `Sum.inr 0` restricts to a permutation of `Fin k`. -/
private theorem restrictPerm_of_fix_inr {k : ℕ} (π' : Equiv.Perm (Fin k ⊕ Fin 1))
    (hfix : π' (Sum.inr 0) = Sum.inr 0) :
    ∃ σ₀ : Equiv.Perm (Fin k), ∀ x : Fin k, π' (Sum.inl x) = Sum.inl (σ₀ x) := by
  have hmem : ∀ (τ : Equiv.Perm (Fin k ⊕ Fin 1)), τ (Sum.inr 0) = Sum.inr 0 →
      ∀ x : Fin k, ∃ s : Fin k, τ (Sum.inl x) = Sum.inl s := by
    intro τ hτ x
    cases hx : τ (Sum.inl x) with
    | inl s => exact ⟨s, rfl⟩
    | inr y =>
      rw [Subsingleton.elim y 0] at hx
      exact absurd (τ.injective (hx.trans hτ.symm)) (by simp)
  have h_inl := hmem π' hfix
  have h_symm := hmem π'.symm (π'.symm_apply_eq.mpr hfix.symm)
  refine ⟨⟨fun x ↦ Classical.choose (h_inl x), fun y ↦ Classical.choose (h_symm y), ?_, ?_⟩,
    fun x ↦ Classical.choose_spec (h_inl x)⟩
  · intro x
    apply Sum.inl_injective
    rw [← Classical.choose_spec (h_symm _), ← Classical.choose_spec (h_inl x),
      Equiv.symm_apply_apply]
  · intro y
    apply Sum.inl_injective
    rw [← Classical.choose_spec (h_inl _), ← Classical.choose_spec (h_symm y),
      Equiv.apply_symm_apply]

/-- A column-shear matrix equal to `I_k` except for adding `-v r` in column `j` (with `v j = 0`)
has determinant `1`. -/
private theorem det_shearCol {k : ℕ} (j : Fin k) (v : Fin k → F) (hvj : v j = 0) :
    (Matrix.of fun r l : Fin k ↦ (if r = l then (1 : F) else 0) -
      if l = j then v r else 0).det = 1 := by
  rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · simp only [map_one, one_smul, Matrix.of_apply, Equiv.Perm.one_apply, ↓reduceIte]
    refine Finset.prod_eq_one fun l _ ↦ ?_
    by_cases hlj : l = j
    · subst hlj; simp [hvj]
    · simp [hlj]
  · intro σ _ hσ
    suffices hprod : ∏ l : Fin k,
        ((if σ l = l then (1 : F) else 0) - if l = j then v (σ l) else 0) = 0 by
      simp [hprod]
    obtain ⟨x, hx⟩ : ∃ x : Fin k, σ x ≠ x := by
      by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
    by_cases hxj : x = j
    · subst hxj
      refine Finset.prod_eq_zero (Finset.mem_univ (σ x)) ?_
      have hne1 : σ (σ x) ≠ σ x := fun h ↦ hx (σ.injective h)
      simp [hne1, hx]
    · exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hx, hxj])
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Determinant of `G * P_π * Gᵀ` for `G = (I_k | a)` and a permutation `π` of `Fin k ⊕ Fin 1`
with `π (Sum.inr 0) = Sum.inl i` and `π (Sum.inl j) = Sum.inr 0`: it equals
`± (a j + a i - ∑_{r ≠ j} a_{π(r)} * a_r)`. -/
theorem det_fromCols_one_col_mul_perm_mul_transpose
    {k : ℕ} (a : Fin k → F) (π : Equiv.Perm (Fin k ⊕ Fin 1)) {i j : Fin k}
    (hi : π (Sum.inr 0) = Sum.inl i) (hj : π (Sum.inl j) = Sum.inr 0) :
    let G := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a)
    let d := a j + a i - ∑ r ∈ Finset.univ.erase j,
      (match π (Sum.inl r) with | Sum.inl s => a s | Sum.inr _ => 0) * a r
    (G * Matrix.permMatrixHom (R := F) π * Gᵀ).det = d ∨
      (G * Matrix.permMatrixHom (R := F) π * Gᵀ).det = -d := by
  dsimp only
  let G := Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a)
  let B := G * Matrix.permMatrixHom (R := F) π * Gᵀ
  let f : Fin k → F := fun r ↦
    match π (Sum.inl r) with | Sum.inl s => a s | Sum.inr _ => 0
  let d : F := a j + a i - ∑ r ∈ Finset.univ.erase j, f r * a r
  have hfj : f j = 0 := by simp [f, hj]
  have hπ_ne_i : ∀ l : Fin k, π (Sum.inl l) ≠ Sum.inl i := fun l h ↦
    absurd (π.injective (h.trans hi.symm)) (by simp)
  have hπ_ne_inr : ∀ l : Fin k, l ≠ j → ∀ y : Fin 1, π (Sum.inl l) ≠ Sum.inr y := by
    intro l hlj y h
    rw [Subsingleton.elim y 0] at h
    exact hlj (Sum.inl_injective (π.injective (h.trans hj.symm)))
  have hB : ∀ r l : Fin k, B r l = (if r = i then a l else 0) + (if l = j then a r else 0) +
      (if l ≠ j ∧ π (Sum.inl l) = Sum.inl r then 1 else 0) := by
    intro r l
    have hmul : B = G.submatrix id π * Gᵀ := by
      dsimp only [B]; rw [mul_permMatrixHom_eq_submatrix]
    rw [hmul, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.transpose_apply, G,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply, colMat_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hi, ite_mul,
      one_mul, zero_mul]
    by_cases hlj : l = j
    · subst hlj; simp [hj, add_comm]
    · cases hπl : π (Sum.inl l) with
      | inr y => exact absurd hπl (hπ_ne_inr l hlj y)
      | inl s =>
        simp only [hlj, ne_eq, not_false_eq_true, Sum.inl.injEq, true_and,
          Matrix.fromCols_apply_inl, Matrix.one_apply, ↓reduceIte, add_zero]
        rw [add_comm]
        simp [eq_comm]
  let π' : Equiv.Perm (Fin k ⊕ Fin 1) := Equiv.swap (Sum.inl i) (Sum.inr 0) * π
  obtain ⟨σ₀, hσ₀⟩ := restrictPerm_of_fix_inr π' (by simp [π', Equiv.Perm.mul_apply, hi])
  have hσ₀_j : σ₀ j = i := Sum.inl_injective (by
    rw [← hσ₀ j]; simp [π', Equiv.Perm.mul_apply, hj])
  have hσ₀_ne : ∀ l : Fin k, l ≠ j → π (Sum.inl l) = Sum.inl (σ₀ l) := by
    intro l hlj
    rw [← hσ₀ l]
    exact (Equiv.swap_apply_of_ne_of_ne (hπ_ne_i l) (hπ_ne_inr l hlj 0)).symm
  let C : Matrix (Fin k) (Fin k) F :=
    Matrix.of fun r l ↦ (if r = l then 1 else 0) - if l = j then f r else 0
  have hBC_ne : ∀ r l : Fin k, l ≠ j → (B * C) r l = B r l := fun r l hlj ↦ by
    simp [Matrix.mul_apply, C, hlj]
  have hBC_j : ∀ r : Fin k, (B * C) r j = B r j - ∑ x : Fin k, B r x * f x := fun r ↦ by
    simp [Matrix.mul_apply, C, mul_sub, Finset.sum_sub_distrib]
  have hBC_ij : (B * C) i j = d := by
    rw [hBC_j i, hB i j]
    simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hfj, mul_zero, zero_add]
    have hsum : ∑ x ∈ Finset.univ.erase j, B i x * f x =
        ∑ x ∈ Finset.univ.erase j, f x * a x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [hB i x]; simp [(Finset.mem_erase.mp hx).1, hπ_ne_i x, mul_comm]
    rw [hsum]
  have hBC_rj : ∀ r : Fin k, r ≠ i → (B * C) r j = 0 := by
    intro r hri
    rw [hBC_j r, hB r j]
    simp only [hri, ↓reduceIte, zero_add, ne_eq, not_true_eq_false, false_and, add_zero]
    let x₀ : Fin k := σ₀.symm r
    have hx₀_ne : x₀ ≠ j := fun h ↦ hri (by rw [← hσ₀_j, ← h]; simp [x₀])
    have hsum : ∑ x : Fin k, B r x * f x = a r := by
      rw [Finset.sum_eq_single x₀]
      · rw [hB r x₀]; simp [hri, hx₀_ne, hσ₀_ne x₀ hx₀_ne, f, x₀]
      · intro x _ hxx₀
        by_cases hxj : x = j
        · subst hxj; simp [hfj]
        · rw [hB r x, hσ₀_ne x hxj]
          have hσx : σ₀ x ≠ r := fun h ↦
            hxx₀ (by dsimp only [x₀]; rw [← h, Equiv.symm_apply_apply])
          simp [hri, hxj, hσx]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hsum, sub_self]
  have hdetC : C.det = 1 := det_shearCol j f hfj
  have hdet : B.det = Equiv.Perm.sign σ₀ • d := by
    rw [← mul_one B.det, ← hdetC, ← Matrix.det_mul, Matrix.det_apply, Finset.sum_eq_single σ₀]
    · congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hσ₀_j, hBC_ij]
      have hprod1 : ∏ l ∈ Finset.univ.erase j, (B * C) (σ₀ l) l = 1 := by
        refine Finset.prod_eq_one fun l hl ↦ ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hσi : σ₀ l ≠ i := fun h ↦ hlj (σ₀.injective (h.trans hσ₀_j.symm))
        rw [hBC_ne (σ₀ l) l hlj, hB (σ₀ l) l, hσ₀_ne l hlj]
        simp [hlj, hσi]
      rw [hprod1, mul_one]
    · intro σ _ hσ
      suffices hprod : ∏ l : Fin k, (B * C) (σ l) l = 0 by simp [hprod]
      by_cases hσj : σ j = i
      · obtain ⟨l, hl⟩ : ∃ l : Fin k, σ l ≠ σ₀ l := by
          by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
        have hlj : l ≠ j := fun h ↦ hl (by rw [h, hσj, hσ₀_j])
        have hσli : σ l ≠ i := fun h ↦ hlj (σ.injective (h.trans hσj.symm))
        refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
        rw [hBC_ne (σ l) l hlj, hB (σ l) l, hσ₀_ne l hlj]
        simp [hlj, hσli, hl.symm]
      · exact Finset.prod_eq_zero (Finset.mem_univ j) (hBC_rj (σ j) hσj)
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with hsign | hsign
  · rw [hsign, one_smul] at hdet
    exact Or.inl hdet
  · simp only [hsign, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hdet
    exact Or.inr hdet

/-- Determinant of `I_k + a^2 J_k`, where `J_k` is the `k × k` all-ones matrix:
`det (I_k + a^2 J_k) = 1 + k * a^2`. -/
theorem det_one_add_sq_allOnes (k : ℕ) (a : F) :
    (1 + Matrix.of fun (_ _ : Fin k) ↦ a ^ 2).det = 1 + (k : F) * a ^ 2 := by
  have hmat : (Matrix.of fun (_ _ : Fin k) ↦ a ^ 2) =
      colMat (fun _ : Fin k ↦ a) * rowMat (fun _ : Fin k ↦ a) := by
    ext i j; simp [Matrix.mul_apply, sq]
  rw [hmat, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  simp [Matrix.mul_apply, sq]

private theorem eq_zero_of_not_isLCEDMatrix_fromCols_one_col {k : ℕ} {a : Fin k → F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a)))
    (π : Equiv.Perm (Fin k ⊕ Fin 1)) {i j : Fin k}
    (hi : π (Sum.inr 0) = Sum.inl i) (hj : π (Sum.inl j) = Sum.inr 0) :
    a j + a i - ∑ r ∈ Finset.univ.erase j,
      (match π (Sum.inl r) with | Sum.inl s => a s | Sum.inr _ => 0) * a r = 0 := by
  have hdet0 : (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a) *
      Matrix.permMatrixHom (R := F) π *
      (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a))ᵀ).det = 0 := by
    by_contra hne
    exact hnot (isLCEDMatrix_iff_det_ne_zero.mpr ⟨π, hne⟩)
  rcases det_fromCols_one_col_mul_perm_mul_transpose a π hi hj with h | h
  · exact h.symm.trans hdet0
  · exact neg_eq_zero.mp (h.symm.trans hdet0)

private theorem swap_eq_zero_of_not_isLCEDMatrix_fromCols_one_col {k : ℕ} {a : Fin k → F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a)))
    (r₀ : Fin k) :
    2 * a r₀ - (∑ r : Fin k, a r ^ 2) + a r₀ ^ 2 = 0 := by
  let π : Equiv.Perm (Fin k ⊕ Fin 1) := Equiv.swap (Sum.inl r₀) (Sum.inr 0)
  have h0 := eq_zero_of_not_isLCEDMatrix_fromCols_one_col hnot π
    (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _)
  have hsum : ∑ r ∈ Finset.univ.erase r₀,
      (match π (Sum.inl r) with | Sum.inl s => a s | Sum.inr _ => 0) * a r =
      ∑ r ∈ Finset.univ.erase r₀, a r ^ 2 := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr0 : r ≠ r₀ := (Finset.mem_erase.mp hr).1
    have hπr : π (Sum.inl r) = Sum.inl r :=
      Equiv.swap_apply_of_ne_of_ne (by simp [hr0]) (by simp)
    simp [hπr, sq]
  rw [hsum] at h0
  have hadd := Finset.sum_erase_add Finset.univ (fun r ↦ a r ^ 2) (Finset.mem_univ r₀)
  linear_combination h0 + hadd

/-- A `k × (k + 1)` standard-form matrix `(I_k | a)` over `F` is not LCED if and only if
`ringChar F ∣ (k + 1)` and `a i = -1` for every `i : Fin k`. -/
theorem not_isLCEDMatrix_fromCols_one_col_iff {k : ℕ} (a : Fin k → F) :
    ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a)) ↔
      ringChar F ∣ (k + 1) ∧ ∀ i : Fin k, a i = -1 := by
  constructor
  · intro hnot
    have hconst : ∀ r₁ r₂ : Fin k, a r₁ = a r₂ := by
      intro r₁ r₂
      by_cases hreq : r₁ = r₂
      · exact congrArg a hreq
      · have he₁ := swap_eq_zero_of_not_isLCEDMatrix_fromCols_one_col hnot r₁
        have he₂ := swap_eq_zero_of_not_isLCEDMatrix_fromCols_one_col hnot r₂
        let π₃ : Equiv.Perm (Fin k ⊕ Fin 1) :=
          Equiv.swap (Sum.inl r₁) (Sum.inr 0) * Equiv.swap (Sum.inl r₁) (Sum.inl r₂)
        have h0 := eq_zero_of_not_isLCEDMatrix_fromCols_one_col hnot π₃ (i := r₁) (j := r₂)
          (by simp [π₃, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne])
          (by simp [π₃, Equiv.Perm.mul_apply])
        have hr₁_mem : r₁ ∈ Finset.univ.erase r₂ := Finset.mem_erase.mpr ⟨hreq, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hr₁_mem] at h0
        have hπ₃_r₁ : π₃ (Sum.inl r₁) = Sum.inl r₂ := by
          have hne' : (Sum.inl r₂ : Fin k ⊕ Fin 1) ≠ Sum.inl r₁ := by simp [Ne.symm hreq]
          simp [π₃, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne']
        have hsum3 : ∑ r ∈ (Finset.univ.erase r₂).erase r₁,
            (match π₃ (Sum.inl r) with | Sum.inl s => a s | Sum.inr _ => 0) * a r =
            ∑ r ∈ (Finset.univ.erase r₂).erase r₁, a r ^ 2 := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr1 : r ≠ r₁ := (Finset.mem_erase.mp hr).1
          have hr2 : r ≠ r₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          have hπr : π₃ (Sum.inl r) = Sum.inl r := by
            simp [π₃, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hr1, hr2]
          simp [hπr, sq]
        rw [hπ₃_r₁, hsum3] at h0
        have hadd1 := Finset.sum_erase_add (Finset.univ.erase r₂) (fun r ↦ a r ^ 2) hr₁_mem
        have hadd2 := Finset.sum_erase_add Finset.univ (fun r ↦ a r ^ 2) (Finset.mem_univ r₂)
        have hsq : (a r₁ - a r₂) ^ 2 = 0 := by
          linear_combination 2 * h0 + 2 * hadd1 + 2 * hadd2 - he₁ - he₂
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    cases k with
    | zero =>
      exfalso; apply hnot
      rw [isLCEDMatrix_iff_det_ne_zero]
      exact ⟨1, by simp⟩
    | succ n =>
      let c : F := a 0
      have hc : ∀ i : Fin (n + 1), a i = c := fun i ↦ hconst i 0
      have hGG : Matrix.fromCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (colMat a) *
          Matrix.permMatrixHom (R := F) 1 *
          (Matrix.fromCols (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (colMat a))ᵀ =
          1 + Matrix.of fun (_ _ : Fin (n + 1)) ↦ c ^ 2 := by
        ext r l
        simp [map_one, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_sum_type,
          Matrix.one_apply, hc, sq]
      have h1k : 1 + ((n + 1 : ℕ) : F) * c ^ 2 = 0 := by
        rw [← det_one_add_sq_allOnes (n + 1) c, ← hGG]
        by_contra hne
        exact hnot (isLCEDMatrix_iff_det_ne_zero.mpr ⟨1, hne⟩)
      have h2c : 2 * c - ((n + 1 : ℕ) : F) * c ^ 2 + c ^ 2 = 0 := by
        simpa [c, hc] using swap_eq_zero_of_not_isLCEDMatrix_fromCols_one_col hnot (0 : Fin (n + 1))
      have hceq : c = -1 :=
        eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (by linear_combination h1k + h2c))
      have hcast : (((n + 1) + 1 : ℕ) : F) = 0 := by
        rw [hceq] at h1k
        push_cast at h1k ⊢
        linear_combination h1k
      exact ⟨(CharP.cast_eq_zero_iff F (ringChar F) ((n + 1) + 1)).mp hcast,
        fun i ↦ (hc i).trans hceq⟩
  · rintro ⟨hdiv, ha⟩
    apply not_isLCEDMatrix_of_rowSum_zero_and_allOnes_mem
    · intro r; simp [Fintype.sum_sum_type, Matrix.one_apply, ha r]
    · rw [allOnes_mem_generatedBy_fromCols_one_iff_colSum_one]
      intro j
      have hcast : ((k + 1 : ℕ) : F) = 0 :=
        (CharP.cast_eq_zero_iff F (ringChar F) (k + 1)).mpr hdiv
      have hsum : ∑ i : Fin k, colMat a i j = -(k : F) := by simp [ha]
      rw [hsum]
      push_cast at hcast
      linear_combination -hcast

/-- If a `k × (k + 1)` standard-form matrix `(I_k | a)` is not LCED, then every row sums to `0`
and every column sums to `1`. -/
theorem rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_fromCols_one_col
    {k : ℕ} {a : Fin k → F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a))) :
    (∀ r : Fin k, ∑ c : Fin k ⊕ Fin 1,
        Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a) r c = 0) ∧
      (∀ c : Fin k ⊕ Fin 1, ∑ r : Fin k,
        Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) (colMat a) r c = 1) := by
  obtain ⟨hdiv, ha⟩ := (not_isLCEDMatrix_fromCols_one_col_iff a).mp hnot
  refine ⟨fun r ↦ by simp [Fintype.sum_sum_type, Matrix.one_apply, ha r],
    (colSum_fromCols_one_eq_one_iff (colMat a)).mpr fun j ↦ ?_⟩
  have hcast : ((k + 1 : ℕ) : F) = 0 :=
    (CharP.cast_eq_zero_iff F (ringChar F) (k + 1)).mpr hdiv
  have hsum : ∑ i : Fin k, colMat a i j = -(k : F) := by simp [ha]
  rw [hsum]
  push_cast at hcast
  linear_combination -hcast

/-- A `2 × 3` standard-form matrix `(I_2 | a)` over `F` is not LCED if and only if
`ringChar F = 3`, `a 0 = 2`, and `a 1 = 2`. -/
theorem not_isLCEDMatrix_two_three_stdForm_iff (a : Fin 2 → F) :
    ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 2) (Fin 2) F) (colMat a)) ↔
      ringChar F = 3 ∧ a 0 = 2 ∧ a 1 = 2 := by
  rw [not_isLCEDMatrix_fromCols_one_col_iff a, Fin.forall_fin_two]
  constructor
  · rintro ⟨hdiv, ha0, ha1⟩
    have hchar : ringChar F = 3 := by
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
      · exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
      · rw [h0, zero_dvd_iff] at hdiv; exact absurd hdiv (by decide)
    have h3 : (3 : F) = 0 := by
      simpa using (CharP.cast_eq_zero_iff F (ringChar F) 3).mpr (hchar ▸ dvd_rfl)
    have hneg : (-1 : F) = 2 := by linear_combination -h3
    exact ⟨hchar, ha0.trans hneg, ha1.trans hneg⟩
  · rintro ⟨hchar, ha0, ha1⟩
    have h3 : (3 : F) = 0 := by
      simpa using (CharP.cast_eq_zero_iff F (ringChar F) 3).mpr (hchar ▸ dvd_rfl)
    have hneg : (2 : F) = -1 := by linear_combination h3
    exact ⟨hchar ▸ dvd_rfl, ha0.trans hneg, ha1.trans hneg⟩

/-- A `1 × (m + 1)` standard-form matrix `(1 | a)` over `F` is not LCED if and only if
`ringChar F ∣ (m + 1)` and `a j = 1` for every `j : Fin m`. -/
theorem not_isLCEDMatrix_fromCols_one_row_iff {m : ℕ} (a : Fin m → F) :
    ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) F) (rowMat a)) ↔
      ringChar F ∣ (m + 1) ∧ ∀ j : Fin m, a j = 1 := by
  rw [isLCEDMatrix_fromCols_one_iff_neg_transpose (rowMat a), transpose_rowMat, neg_colMat,
    not_isLCEDMatrix_fromCols_one_col_iff (-a)]
  refine and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  simp [Pi.neg_apply]

/-- If a `1 × (m + 1)` standard-form matrix `(1 | a)` is not LCED, then its row sums to `0` and
every column sums to `1`. -/
theorem rowSum_zero_and_colSum_one_of_not_isLCEDMatrix_fromCols_one_row
    {m : ℕ} {a : Fin m → F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) F) (rowMat a))) :
    (∀ r : Fin 1, ∑ c : Fin 1 ⊕ Fin m,
        Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) F) (rowMat a) r c = 0) ∧
      (∀ c : Fin 1 ⊕ Fin m, ∑ r : Fin 1,
        Matrix.fromCols (1 : Matrix (Fin 1) (Fin 1) F) (rowMat a) r c = 1) := by
  obtain ⟨hdiv, ha⟩ := (not_isLCEDMatrix_fromCols_one_row_iff a).mp hnot
  refine ⟨fun r ↦ ?_, (colSum_fromCols_one_eq_one_iff (rowMat a)).mpr fun j ↦ by simp [ha j]⟩
  have hcast : ((m + 1 : ℕ) : F) = 0 :=
    (CharP.cast_eq_zero_iff F (ringChar F) (m + 1)).mpr hdiv
  simp only [Fintype.sum_sum_type, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
    Matrix.one_apply, Fin.sum_univ_one, Subsingleton.elim r (0 : Fin 1), ↓reduceIte, rowMat_apply,
    ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast at hcast
  linear_combination hcast

end CodimOne

/-! ### Eigenvalue `-1` criterion (`\ref{eigen}`) and consequences of `\Pi_k` (`\ref{alpha}`,
`\ref{char2 odd k,n-k}`) -/

section EigenAndPi

variable {F : Type*} [Field F]

private theorem det_perm_add_mul_perm_mul_transpose_eq_zero
    {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix κ μ F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A))
    (τ : Equiv.Perm μ) (σ : Equiv.Perm κ) :
    (Matrix.permMatrixHom (R := F) σ⁻¹ + A * Matrix.permMatrixHom (R := F) τ * Aᵀ).det = 0 := by
  rw [← fromCols_one_mul_permMatrixHom_sumCongr_mul_transpose A σ⁻¹ τ]
  by_contra hne
  exact hnot (isLCEDMatrix_iff_det_ne_zero.mpr ⟨Equiv.sumCongr σ⁻¹ τ, hne⟩)

/-- If `(I | A)` is not LCED, then for every permutation `τ` of the columns of `A` and every row
permutation `σ`, `-1` is an eigenvalue of `P_σ * (A * P_τ * Aᵀ)`. -/
theorem hasEigenvalue_neg_one_perm_mul_of_not_isLCEDMatrix
    {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix κ μ F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A))
    (τ : Equiv.Perm μ) (σ : Equiv.Perm κ) :
    Module.End.HasEigenvalue
      (Matrix.permMatrixHom (R := F) σ * (A * Matrix.permMatrixHom (R := F) τ * Aᵀ)).toLin'
      (-1) := by
  have heig := (hasEigenvalue_neg_one_inv_mul_iff_det_add_eq_zero
    (isUnit_permMatrixHom (R := F) σ⁻¹) (A * Matrix.permMatrixHom (R := F) τ * Aᵀ)).mpr
    (det_perm_add_mul_perm_mul_transpose_eq_zero hnot τ σ)
  rwa [nonsing_inv_permMatrixHom, inv_inv] at heig

/-- If `(I | A)` is not LCED, then for every permutation `τ` of the columns of `A` and every
column permutation `σ`, `-1` is an eigenvalue of `(A * P_τ * Aᵀ) * P_σ`. -/
theorem hasEigenvalue_neg_one_mul_perm_of_not_isLCEDMatrix
    {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix κ μ F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A))
    (τ : Equiv.Perm μ) (σ : Equiv.Perm κ) :
    Module.End.HasEigenvalue
      ((A * Matrix.permMatrixHom (R := F) τ * Aᵀ) * Matrix.permMatrixHom (R := F) σ).toLin'
      (-1) := by
  have heig := (hasEigenvalue_neg_one_mul_inv_iff_det_add_eq_zero
    (isUnit_permMatrixHom (R := F) σ⁻¹) (A * Matrix.permMatrixHom (R := F) τ * Aᵀ)).mpr
    (det_perm_add_mul_perm_mul_transpose_eq_zero hnot τ σ)
  rwa [nonsing_inv_permMatrixHom, inv_inv] at heig

/-- If `(I | A)` is not LCED, then for every permutation `τ` of the columns of `A`, `-1` is an
eigenvalue of `A * P_τ * Aᵀ`. -/
theorem hasEigenvalue_neg_one_mul_perm_mul_transpose_of_not_isLCEDMatrix
    {κ μ : Type*} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
    {A : Matrix κ μ F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix κ κ F) A))
    (τ : Equiv.Perm μ) :
    Module.End.HasEigenvalue (A * Matrix.permMatrixHom (R := F) τ * Aᵀ).toLin' (-1) := by
  simpa only [map_one, Matrix.one_mul] using
    hasEigenvalue_neg_one_perm_mul_of_not_isLCEDMatrix hnot τ 1

/-- Entry-sum identity for `A * P_τ * Aᵀ`: summing all entries yields
`∑ t, (∑ i, A i (τ t)) * (∑ j, A j t)`. -/
private theorem sum_entries_mul_perm_mul_transpose {k m : ℕ}
    (A : Matrix (Fin k) (Fin m) F) (τ : Equiv.Perm (Fin m)) :
    ∑ i : Fin k, ∑ j : Fin k, (A * Matrix.permMatrixHom (R := F) τ * Aᵀ) i j =
      ∑ t : Fin m, (∑ i : Fin k, A i (τ t)) * (∑ j : Fin k, A j t) := by
  rw [mul_permMatrixHom_eq_submatrix]
  simp_rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  calc
    ∑ j : Fin k, ∑ i : Fin k, ∑ t : Fin m, A i (τ t) * A j t
      = ∑ j : Fin k, ∑ t : Fin m, ∑ i : Fin k, A i (τ t) * A j t :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t : Fin m, ∑ j : Fin k, ∑ i : Fin k, A i (τ t) * A j t := Finset.sum_comm
    _ = ∑ t : Fin m, (∑ i : Fin k, A i (τ t)) * (∑ j : Fin k, A j t) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm

/-- If `(I_k | A)` is not LCED and `F` satisfies condition `\Pi_k`, then every column of `A` has
the same sum `β`, and `m * β^2 = -k`. -/
theorem exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition
    {k m : ℕ} {A : Matrix (Fin k) (Fin m) F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A))
    (hPi : PiCondition F k) :
    ∃ β : F, (m : F) * β ^ 2 = -(k : F) ∧ ∀ j : Fin m, ∑ i : Fin k, A i j = β := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hnot
    rw [isLCEDMatrix_def]
    refine ⟨1, ?_⟩
    have h1 : Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A *
        Matrix.permMatrixHom (R := F) 1 *
        (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A)ᵀ =
        (1 : Matrix (Fin k) (Fin k) F) := by
      ext i j
      simp [map_one, Matrix.mul_one, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [h1]
    exact isUnit_one
  let β : Fin m → F := fun t ↦ ∑ i : Fin k, A i t
  have hsymm_one : (A * Matrix.permMatrixHom (R := F) (1 : Equiv.Perm (Fin m)) * Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_permMatrixHom, inv_one, Matrix.mul_assoc]
  have hsum_one : ∑ t : Fin m, β t ^ 2 = -(k : F) := by
    have h := (piCondition_def F k).mp hPi _ hsymm_one
      (hasEigenvalue_neg_one_perm_mul_of_not_isLCEDMatrix hnot 1)
    rw [sum_entries_mul_perm_mul_transpose] at h
    simpa [β, sq] using h
  have hconst : ∀ j₁ j₂ : Fin m, β j₁ = β j₂ := by
    intro j₁ j₂
    by_cases hjeq : j₁ = j₂
    · exact congrArg β hjeq
    · let τ : Equiv.Perm (Fin m) := Equiv.swap j₁ j₂
      have hτinv : τ⁻¹ = τ := Equiv.symm_swap j₁ j₂
      have hsymm_τ : (A * Matrix.permMatrixHom (R := F) τ * Aᵀ).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          transpose_permMatrixHom, hτinv, Matrix.mul_assoc]
      have hsum_τ : ∑ t : Fin m, β (τ t) * β t = -(k : F) := by
        have h := (piCondition_def F k).mp hPi _ hsymm_τ
          (hasEigenvalue_neg_one_perm_mul_of_not_isLCEDMatrix hnot τ)
        rwa [sum_entries_mul_perm_mul_transpose] at h
      have hdiff0 : ∑ t : Fin m, (β t ^ 2 - β (τ t) * β t) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_one, hsum_τ, sub_self]
      have hpair : ∑ t : Fin m, (β t ^ 2 - β (τ t) * β t) =
          ∑ t ∈ ({j₁, j₂} : Finset (Fin m)), (β t ^ 2 - β (τ t) * β t) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        rw [Equiv.swap_apply_of_ne_of_ne ht.1 ht.2, sq, sub_self]
      rw [hpair, Finset.sum_pair hjeq] at hdiff0
      simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right] at hdiff0
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hdiff0))
  let j₀ : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
  refine ⟨β j₀, ?_, fun j ↦ hconst j j₀⟩
  have hsum_const : ∑ t : Fin m, β t ^ 2 = (m : F) * β j₀ ^ 2 := by
    rw [Finset.sum_congr rfl fun t _ ↦ by rw [hconst t j₀], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  exact hsum_const.symm.trans hsum_one

/-- If `(I_k | A)` is not LCED and `F` satisfies condition `\Pi_m`, then every row of `A` has
the same sum `α`, and `k * α^2 = -m`. -/
theorem exists_rowSum_eq_of_not_isLCEDMatrix_of_piCondition
    {k m : ℕ} {A : Matrix (Fin k) (Fin m) F}
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A))
    (hPi : PiCondition F m) :
    ∃ α : F, (k : F) * α ^ 2 = -(m : F) ∧ ∀ i : Fin k, ∑ j : Fin m, A i j = α := by
  have hnot' : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin m) (Fin m) F) (-Aᵀ)) := by
    rwa [← isLCEDMatrix_fromCols_one_iff_neg_transpose A]
  obtain ⟨β, hβsq, hβcol⟩ := exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition hnot' hPi
  refine ⟨-β, by simpa using hβsq, fun i ↦ ?_⟩
  have hi := hβcol i
  simp only [Matrix.neg_apply, Matrix.transpose_apply, Finset.sum_neg_distrib] at hi
  linear_combination -hi

/-- Over a field of characteristic `2` satisfying `\Pi_k` and `\Pi_m` with both `k` and `m` odd,
if `(I_k | A)` is not LCED, then every row and every column of `A` sums to `1`. -/
theorem rowSum_and_colSum_eq_one_of_char_two_odd
    [CharP F 2] {k m : ℕ} {A : Matrix (Fin k) (Fin m) F}
    (hk : Odd k) (hm : Odd m) (hPik : PiCondition F k) (hPim : PiCondition F m)
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A)) :
    (∀ i : Fin k, ∑ j : Fin m, A i j = 1) ∧ (∀ j : Fin m, ∑ i : Fin k, A i j = 1) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hcast_odd : ∀ t : ℕ, Odd t → (t : F) = 1 := by
    rintro t ⟨q, rfl⟩
    push_cast
    rw [h2, zero_mul, zero_add]
  have hsq1 : ∀ x : F, x ^ 2 = -(1 : F) → x = 1 := fun x hx ↦
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linear_combination hx - x * h2))
  obtain ⟨α, hαsq, hαrow⟩ := exists_rowSum_eq_of_not_isLCEDMatrix_of_piCondition hnot hPim
  obtain ⟨β, hβsq, hβcol⟩ := exists_colSum_eq_of_not_isLCEDMatrix_of_piCondition hnot hPik
  rw [hcast_odd k hk, hcast_odd m hm, one_mul] at hαsq hβsq
  exact ⟨fun i ↦ (hαrow i).trans (hsq1 α hαsq), fun j ↦ (hβcol j).trans (hsq1 β hβsq)⟩

/-- If `char F = 2`, `k` is odd, `k + m` is even, `F` satisfies `\Pi_k` and `\Pi_m`, and
`(I_k | A)` is not LCED, then every row and every column of `A` sums to `1`. -/
theorem rowSum_and_colSum_eq_one_of_char_two_odd_even
    [CharP F 2] {k m : ℕ} {A : Matrix (Fin k) (Fin m) F}
    (hk : Odd k) (hn : Even (k + m)) (hPik : PiCondition F k) (hPim : PiCondition F m)
    (hnot : ¬ IsLCEDMatrix (Matrix.fromCols (1 : Matrix (Fin k) (Fin k) F) A)) :
    (∀ i : Fin k, ∑ j : Fin m, A i j = 1) ∧ (∀ j : Fin m, ∑ i : Fin k, A i j = 1) := by
  have hm : Odd m := by
    rcases hk with ⟨a, rfl⟩; rcases hn with ⟨b, hb⟩; exact ⟨b - a - 1, by omega⟩
  exact rowSum_and_colSum_eq_one_of_char_two_odd hk hm hPik hPim hnot

end EigenAndPi

/-! ### `2 × 2` symmetric matrices with permutation eigenvalue `-1` (`\ref{-1root2*2}`) -/

section SymmTwoEigen

variable {F : Type*} [Field F]

/-- If `M` is a `2 × 2` symmetric matrix over an arbitrary field `F` such that `-1` is an
eigenvalue of `P * M` for every `2 × 2` permutation matrix `P`, then
`M = [[α, -1 - α], [-1 - α, α]]` (characteristic-free). -/
theorem symm_two_eq_of_forall_perm_hasEigenvalue_neg_one
    {M : Matrix (Fin 2) (Fin 2) F} (hM : M.IsSymm)
    (heig : ∀ σ : Equiv.Perm (Fin 2),
      Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) σ * M).toLin' (-1)) :
    M 1 1 = M 0 0 ∧ M 0 1 = -1 - M 0 0 ∧ M 1 0 = -1 - M 0 0 := by
  have hsymm : M 1 0 = M 0 1 := hM.apply 0 1
  have hdet1 : (1 + M).det = 0 := by
    simpa only [map_one, Matrix.one_mul] using
      (hasEigenvalue_neg_one_iff_det_one_add_eq_zero _).mp (heig 1)
  have hdet2 : (1 + Matrix.permMatrixHom (R := F) (Equiv.swap (0 : Fin 2) 1) * M).det = 0 :=
    (hasEigenvalue_neg_one_iff_det_one_add_eq_zero _).mp (heig (Equiv.swap 0 1))
  rw [Matrix.det_fin_two] at hdet1 hdet2
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
    one_ne_zero, zero_add, hsymm] at hdet1
  simp only [Matrix.add_apply, Matrix.one_apply, permMatrixHom_mul_eq_submatrix,
    Matrix.submatrix_apply, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    id_eq, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, zero_add, hsymm] at hdet2
  have hsum : M 0 0 + M 1 1 + 2 * (M 0 1 + 1) = 0 := by linear_combination hdet1 + hdet2
  have hlin : M 0 0 + M 0 1 + 1 = 0 :=
    sq_eq_zero_iff.mp (by linear_combination M 0 0 * hsum + hdet2)
  have h01 : M 0 1 = -1 - M 0 0 := by linear_combination hlin
  exact ⟨by linear_combination hsum - 2 * hlin, h01, hsymm.trans h01⟩

end SymmTwoEigen

end Papers.arxiv_2408_05509
