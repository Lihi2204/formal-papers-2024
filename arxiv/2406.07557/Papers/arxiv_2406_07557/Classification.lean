module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_07557/README.md.
-/

public import Papers.arxiv_2406_07557.MatrixNormalForm4
public import Papers.arxiv_2406_07557.ModelDerivDim
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Isomorphism Classification of Five-Dimensional Noncommutative Heisenberg Algebras

This module proves Theorem 3 of Ivan Kaygorodov and Yury Volkov, *Degenerations of noncommutative
Heisenberg algebras*, Communications in Algebra (2023) (`arXiv:2406.07557v1`): every nonzero
five-dimensional complex noncommutative Heisenberg algebra is isomorphic to a unique canonical
model `m : Heisenberg5Model` (`m.IsCanonical`) among $\mathfrak{H}_{01}$–$\mathfrak{H}_{15}$,
with derivation Lie algebra of complex dimension `m.derivationDim`.

## Main declarations

* `Papers.arxiv_2406_07557.isomorphic_model_iff`: two canonical models `m₁, m₂` define
  isomorphic five-dimensional noncommutative Heisenberg algebras if and only if `m₁ = m₂`.
* `Papers.arxiv_2406_07557.theorem1_classification`: existence and uniqueness of the canonical
  representative and its derivation dimension for every nonzero five-dimensional complex
  noncommutative Heisenberg algebra (Theorem 3 of the paper).

## Source correspondence

* `main.tex`, lines 392–483 (Theorem 3).
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open AlgebraVariety
open scoped Matrix

/-! ### Congruence-Invariant Ranks and Pencil Multiplicities -/

section CongruenceInvariants

private lemma isCongruent_symmPart_rank_eq {K : Type*} [Field K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (h : Matrix.IsCongruent M N) :
    (M + Mᵀ).rank = (N + Nᵀ).rank := by
  apply isCongruent_rank_eq
  rcases h with ⟨P, rfl⟩
  refine ⟨P, ?_⟩
  change P.val * (M + Mᵀ) * P.valᵀ = P.val * M * P.valᵀ + (P.val * M * P.valᵀ)ᵀ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_assoc]

private lemma isCongruent_skewPart_rank_eq {K : Type*} [Field K] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) K} (h : Matrix.IsCongruent M N) :
    (M - Mᵀ).rank = (N - Nᵀ).rank := by
  apply isCongruent_rank_eq
  rcases h with ⟨P, rfl⟩
  refine ⟨P, ?_⟩
  change P.val * (M - Mᵀ) * P.valᵀ = P.val * M * P.valᵀ - (P.val * M * P.valᵀ)ᵀ
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]

private lemma isCongruent_pencilMat_rank_eq {K : Type*} [Field K] {n : ℕ} (ξ : K)
    {M N : Matrix (Fin n) (Fin n) K} (h : Matrix.IsCongruent M N) :
    (Mᵀ - ξ • M).rank = (Nᵀ - ξ • N).rank := by
  apply isCongruent_rank_eq
  rcases h with ⟨P, rfl⟩
  refine ⟨P, ?_⟩
  change P.val * (Mᵀ - ξ • M) * P.valᵀ = (P.val * M * P.valᵀ)ᵀ - ξ • (P.val * M * P.valᵀ)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

private lemma isCongruent_pencilRootMult_eq (z : ℂ)
    {M N : Matrix (Fin 4) (Fin 4) ℂ} (h : Matrix.IsCongruent M N) :
    (matrixPencilPoly M).rootMultiplicity z = (matrixPencilPoly N).rootMultiplicity z := by
  rcases h with ⟨P, rfl⟩
  have hdet : P.val.det ^ 2 ≠ 0 :=
    pow_ne_zero 2 ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).ne_zero
  change (matrixPencilPoly M).rootMultiplicity z =
    (matrixPencilPoly (P.val * M * P.valᵀ)).rootMultiplicity z
  rw [matrixPencilPoly_congr, Polynomial.rootMultiplicity_C_mul hdet]

private lemma rank_eq_zero_of_eq_zero {M : Matrix (Fin 4) (Fin 4) ℂ} (h : M = 0) :
    M.rank = 0 := by
  rw [h, Matrix.rank_zero]

private lemma rank_le_one_of_row_ne_one_zero {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hrow : ∀ i j : Fin 4, i ≠ 1 → M i j = 0) : M.rank ≤ 1 := by
  refine Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mpr fun r c ↦ ?_
  by_cases hr0 : r 0 = 1
  · have hr1 : r 1 ≠ 1 := fun h ↦
      (by decide : (0 : Fin 2) ≠ 1) (r.injective (hr0.trans h.symm))
    exact Matrix.det_eq_zero_of_row_eq_zero 1 fun k ↦ hrow (r 1) (c k) hr1
  · exact Matrix.det_eq_zero_of_row_eq_zero 0 fun k ↦ hrow (r 0) (c k) hr0

private lemma rank_le_two_of_two_rows_zero {M : Matrix (Fin 4) (Fin 4) ℂ}
    (i₀ i₁ : Fin 4) (hne : i₀ ≠ i₁)
    (h0 : ∀ j : Fin 4, M i₀ j = 0) (h1 : ∀ j : Fin 4, M i₁ j = 0) : M.rank ≤ 2 := by
  refine Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mpr fun r c ↦ ?_
  by_cases ha : r 0 = i₀ ∨ r 0 = i₁
  · exact Matrix.det_eq_zero_of_row_eq_zero 0 fun k ↦ by rcases ha with h | h <;> simp [h, h0, h1]
  · by_cases hb : r 1 = i₀ ∨ r 1 = i₁
    · exact Matrix.det_eq_zero_of_row_eq_zero 1 fun k ↦ by rcases hb with h | h <;> simp [h, h0, h1]
    · by_cases hc : r 2 = i₀ ∨ r 2 = i₁
      · exact Matrix.det_eq_zero_of_row_eq_zero 2 fun k ↦ by
          rcases hc with h | h <;> simp [h, h0, h1]
      · exfalso
        push Not at ha hb hc
        have h0lt : (r 0).1 < 4 := (r 0).isLt
        have h1lt : (r 1).1 < 4 := (r 1).isLt
        have h2lt : (r 2).1 < 4 := (r 2).isLt
        have hi0lt : i₀.1 < 4 := i₀.isLt
        have hi1lt : i₁.1 < 4 := i₁.isLt
        have hne' : i₀.1 ≠ i₁.1 := Fin.val_ne_of_ne hne
        have h01 : (r 0).1 ≠ (r 1).1 := Fin.val_ne_of_ne (r.injective.ne (by decide))
        have h02 : (r 0).1 ≠ (r 2).1 := Fin.val_ne_of_ne (r.injective.ne (by decide))
        have h12 : (r 1).1 ≠ (r 2).1 := Fin.val_ne_of_ne (r.injective.ne (by decide))
        have ha0 : (r 0).1 ≠ i₀.1 := Fin.val_ne_of_ne ha.1
        have ha1 : (r 0).1 ≠ i₁.1 := Fin.val_ne_of_ne ha.2
        have hb0 : (r 1).1 ≠ i₀.1 := Fin.val_ne_of_ne hb.1
        have hb1 : (r 1).1 ≠ i₁.1 := Fin.val_ne_of_ne hb.2
        have hc0 : (r 2).1 ≠ i₀.1 := Fin.val_ne_of_ne hc.1
        have hc1 : (r 2).1 ≠ i₁.1 := Fin.val_ne_of_ne hc.2
        omega

private lemma rank_le_three_of_row_three_zero {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h3 : ∀ j : Fin 4, M 3 j = 0) : M.rank ≤ 3 := by
  refine Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mpr fun r c ↦ ?_
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective r.injective 3
  exact Matrix.det_eq_zero_of_row_eq_zero a fun k ↦ by simpa [ha] using h3 (c k)

private lemma one_le_rank_of_ne_zero {M : Matrix (Fin 4) (Fin 4) ℂ} {i j : Fin 4}
    (h : M i j ≠ 0) : 1 ≤ M.rank := by
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
     ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
  rw [Matrix.det_fin_one]
  exact h

private lemma two_le_rank_of_minor2 {M : Matrix (Fin 4) (Fin 4) ℂ} (r0 r1 c0 c1 : Fin 4)
    (h : M r0 c0 * M r1 c1 - M r0 c1 * M r1 c0 ≠ 0) : 2 ≤ M.rank := by
  have hr : r0 ≠ r1 := by
    intro hreq; subst hreq; apply h; ring
  have hc : c0 ≠ c1 := by
    intro hceq; subst hceq; apply h; ring
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨⟨![r0, r1], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
     ⟨![c0, c1], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩, ?_⟩
  rw [Matrix.det_fin_two]
  exact h

private lemma three_le_rank_of_minor3 {M : Matrix (Fin 4) (Fin 4) ℂ}
    (r0 r1 r2 c0 c1 c2 : Fin 4) (h : (M.submatrix ![r0, r1, r2] ![c0, c1, c2]).det ≠ 0) :
    3 ≤ M.rank := by
  have hr : Function.Injective ![r0, r1, r2] := by
    intro a b hab
    by_contra hne
    exact h (Matrix.det_zero_of_row_eq hne (funext fun j ↦
      congrArg (fun idx ↦ M idx (![c0, c1, c2] j)) hab))
  have hc : Function.Injective ![c0, c1, c2] := by
    intro a b hab
    by_contra hne
    exact h (Matrix.det_zero_of_column_eq hne fun i ↦
      congrArg (fun idx ↦ M (![r0, r1, r2] i) idx) hab)
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨⟨![r0, r1, r2], hr⟩, ⟨![c0, c1, c2], hc⟩, h⟩

private lemma four_le_rank_of_det_ne_zero {M : Matrix (Fin 4) (Fin 4) ℂ} (h : M.det ≠ 0) :
    4 ≤ M.rank := by
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨Function.Embedding.refl (Fin 4), Function.Embedding.refl (Fin 4), ?_⟩
  change M.det ≠ 0
  exact h

end CongruenceInvariants

/-! ### Explicit Invariants on Canonical Models -/

section ModelInvariants

private lemma symmPart_rank_matH02 : (matH02 + matH02ᵀ).rank = 1 := by
  apply le_antisymm
  · refine rank_le_one_of_row_ne_one_zero fun i j hi ↦ ?_
    fin_cases i <;> fin_cases j <;> simp at hi <;> simp [matH02_apply]
  · refine one_le_rank_of_ne_zero (i := 1) (j := 1) ?_
    simp [matH02_apply]

private lemma symmPart_rank_matH03 {lam : ℂ} (hlam : lam ≠ -1) :
    (matH03 lam + (matH03 lam)ᵀ).rank = 2 := by
  have h1p : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  apply le_antisymm
  · refine rank_le_two_of_two_rows_zero 2 3 (by decide) ?_ ?_
    · intro j; fin_cases j <;> simp [matH03_apply]
    · intro j; fin_cases j <;> simp [matH03_apply]
  · refine two_le_rank_of_minor2 0 1 0 1 ?_
    have hval : (matH03 lam + (matH03 lam)ᵀ) 0 0 * (matH03 lam + (matH03 lam)ᵀ) 1 1 -
        (matH03 lam + (matH03 lam)ᵀ) 0 1 * (matH03 lam + (matH03 lam)ᵀ) 1 0 =
        -(1 + lam) ^ 2 := by
      simp [matH03_apply]; ring
    rw [hval]
    exact neg_ne_zero.mpr (pow_ne_zero 2 h1p)

private lemma pencilMat_rank_matH03_self (lam : ℂ) :
    ((matH03 lam)ᵀ - lam • matH03 lam).rank ≤ 1 := by
  refine rank_le_one_of_row_ne_one_zero fun i j hi ↦ ?_
  fin_cases i <;> fin_cases j <;> simp at hi <;> simp [matH03_apply]

private lemma two_le_pencilMat_rank_matH03_of_ne {lam₁ lam₂ : ℂ}
    (h1 : inClosedUnitHalfDisk lam₁) (h2 : inClosedUnitHalfDisk lam₂) (hne : lam₂ ≠ lam₁) :
    2 ≤ ((matH03 lam₂)ᵀ - lam₁ • matH03 lam₂).rank := by
  have hprod : 1 - lam₁ * lam₂ ≠ 0 := one_sub_mul_ne_zero_of_inClosedUnitHalfDisk h1 h2 hne
  have hdiff : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne
  refine two_le_rank_of_minor2 0 1 0 1 ?_
  have hval : ((matH03 lam₂)ᵀ - lam₁ • matH03 lam₂) 0 0 *
        ((matH03 lam₂)ᵀ - lam₁ • matH03 lam₂) 1 1 -
      ((matH03 lam₂)ᵀ - lam₁ • matH03 lam₂) 0 1 *
        ((matH03 lam₂)ᵀ - lam₁ • matH03 lam₂) 1 0 =
      -(lam₂ - lam₁) * (1 - lam₁ * lam₂) := by
    simp [matH03_apply]; ring
  rw [hval]
  exact mul_ne_zero (neg_ne_zero.mpr hdiff) hprod

private lemma skewPart_rank_matH05_one : (matH05 1 - (matH05 1)ᵀ).rank = 0 := by
  refine rank_eq_zero_of_eq_zero ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [matH05_apply]

private lemma skewPart_rank_matH05_neg_one : (matH05 (-1) - (matH05 (-1))ᵀ).rank = 2 := by
  apply le_antisymm
  · refine rank_le_two_of_two_rows_zero 0 3 (by decide) ?_ ?_
    · intro j; fin_cases j <;> simp [matH05_apply]
    · intro j; fin_cases j <;> simp [matH05_apply]
  · refine two_le_rank_of_minor2 1 2 1 2 ?_
    simp only [Matrix.sub_apply, Matrix.transpose_apply, matH05_apply]
    norm_num

private lemma rank_matH06 : matH06.rank = 2 := by
  apply le_antisymm
  · refine rank_le_two_of_two_rows_zero 2 3 (by decide) ?_ ?_
    · intro j; fin_cases j <;> simp [matH06_apply]
    · intro j; fin_cases j <;> simp [matH06_apply]
  · refine two_le_rank_of_minor2 0 1 1 2 ?_
    simp [matH06_apply]

private lemma skewPart_rank_matH13_one_one : (matH13 1 1 - (matH13 1 1)ᵀ).rank = 0 := by
  refine rank_eq_zero_of_eq_zero ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [matH13_apply]

private lemma one_le_skewPart_rank_matH14_neg_one : 1 ≤ (matH14 (-1) - (matH14 (-1))ᵀ).rank := by
  refine one_le_rank_of_ne_zero (i := 0) (j := 1) ?_
  simp only [Matrix.sub_apply, Matrix.transpose_apply, matH14_apply]
  norm_num

private lemma symmPart_rank_matH04 : (matH04 + matH04ᵀ).rank = 2 := by
  apply le_antisymm
  · refine rank_le_two_of_two_rows_zero 1 3 (by decide) ?_ ?_
    · intro j; fin_cases j <;> simp [matH04_apply]
    · intro j; fin_cases j <;> simp [matH04_apply]
  · refine two_le_rank_of_minor2 0 2 0 2 ?_
    simp only [Matrix.add_apply, Matrix.transpose_apply, matH04_apply]
    norm_num

private lemma symmPart_rank_matH07 : (matH07 + matH07ᵀ).rank = 3 := by
  apply le_antisymm
  · refine rank_le_three_of_row_three_zero fun j ↦ ?_
    fin_cases j <;> simp [matH07_apply]
  · refine three_le_rank_of_minor3 0 1 2 0 1 2 ?_
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.transpose_apply, matH07_apply]
    norm_num

private lemma symmPart_rank_matH05 {lam : ℂ} (hlam : lam ≠ -1) :
    (matH05 lam + (matH05 lam)ᵀ).rank = 3 := by
  have h1p : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  apply le_antisymm
  · refine rank_le_three_of_row_three_zero fun j ↦ ?_
    fin_cases j <;> simp [matH05_apply]
  · refine three_le_rank_of_minor3 0 1 2 0 1 2 ?_
    have hdet : ((matH05 lam + (matH05 lam)ᵀ).submatrix ![0, 1, 2] ![0, 1, 2]).det =
        -2 * (1 + lam) ^ 2 := by
      rw [Matrix.det_fin_three]
      simp [matH05_apply]; ring
    rw [hdet]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 h1p)

private lemma pencilMat_rank_matH05_self (lam : ℂ) :
    ((matH05 lam)ᵀ - lam • matH05 lam).rank ≤ 2 := by
  refine rank_le_two_of_two_rows_zero 1 3 (by decide) ?_ ?_
  · intro j; fin_cases j <;> simp [matH05_apply]
  · intro j; fin_cases j <;> simp [matH05_apply]

private lemma three_le_pencilMat_rank_matH07 {ξ : ℂ} (hξ : ξ ≠ 1) :
    3 ≤ (matH07ᵀ - ξ • matH07).rank := by
  have h1m : 1 - ξ ≠ 0 := sub_ne_zero.mpr hξ.symm
  refine three_le_rank_of_minor3 0 1 2 0 1 2 ?_
  have hdet : ((matH07ᵀ - ξ • matH07).submatrix ![0, 1, 2] ![0, 1, 2]).det = (1 - ξ) ^ 3 := by
    rw [Matrix.det_fin_three]
    simp [matH07_apply]; ring
  rw [hdet]
  exact pow_ne_zero 3 h1m

private lemma three_le_pencilMat_rank_matH05_of_ne {lam₁ lam₂ : ℂ}
    (h1 : inClosedUnitHalfDisk lam₁) (h2 : inClosedUnitHalfDisk lam₂)
    (hone : lam₁ ≠ 1) (hne : lam₂ ≠ lam₁) :
    3 ≤ ((matH05 lam₂)ᵀ - lam₁ • matH05 lam₂).rank := by
  have h1m : 1 - lam₁ ≠ 0 := sub_ne_zero.mpr hone.symm
  have hdiff : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hne
  have hprod : 1 - lam₁ * lam₂ ≠ 0 := one_sub_mul_ne_zero_of_inClosedUnitHalfDisk h1 h2 hne
  refine three_le_rank_of_minor3 0 1 2 0 1 2 ?_
  have hdet : (((matH05 lam₂)ᵀ - lam₁ • matH05 lam₂).submatrix ![0, 1, 2] ![0, 1, 2]).det =
      -(1 - lam₁) * (lam₂ - lam₁) * (1 - lam₁ * lam₂) := by
    rw [Matrix.det_fin_three]
    simp [matH05_apply]; ring
  rw [hdet]
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1m) hdiff) hprod

private lemma rank_matH15 : matH15.rank = 3 := by
  apply le_antisymm
  · refine rank_le_three_of_row_three_zero fun j ↦ ?_
    fin_cases j <;> simp [matH15_apply]
  · refine three_le_rank_of_minor3 0 1 2 1 2 3 ?_
    rw [Matrix.det_fin_three]
    simp [matH15_apply]

private lemma rank_matH08 : matH08.rank = 4 := by
  refine le_antisymm (Matrix.rank_le_card_height _) (four_le_rank_of_det_ne_zero ?_)
  rw [det_fin_four]; simp [matH08_apply]

private lemma rank_matH09 {lam : ℂ} (h0 : lam ≠ 0) : (matH09 lam).rank = 4 := by
  refine le_antisymm (Matrix.rank_le_card_height _) (four_le_rank_of_det_ne_zero ?_)
  have hdet : (matH09 lam).det = lam ^ 2 := by
    rw [det_fin_four]; simp [matH09_apply]; ring
  rw [hdet]
  exact pow_ne_zero 2 h0

private lemma rank_matH11 : matH11.rank = 4 := by
  refine le_antisymm (Matrix.rank_le_card_height _) (four_le_rank_of_det_ne_zero ?_)
  rw [det_fin_four]; simp [matH11_apply]

private lemma rank_matH13 {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    (matH13 lam mu).rank = 4 := by
  refine le_antisymm (Matrix.rank_le_card_height _) (four_le_rank_of_det_ne_zero ?_)
  have hdet : (matH13 lam mu).det = mu * lam := by
    rw [det_fin_four]; simp [matH13_apply]
  rw [hdet]
  exact mul_ne_zero hmu hlam

private lemma rank_matH14 {lam : ℂ} (hlam : lam ≠ 0) : (matH14 lam).rank = 4 := by
  refine le_antisymm (Matrix.rank_le_card_height _) (four_le_rank_of_det_ne_zero ?_)
  have hdet : (matH14 lam).det = -lam := by
    rw [det_fin_four]; simp [matH14_apply]
  rw [hdet]
  exact neg_ne_zero.mpr hlam

private lemma rootMult_pencilProd {α β z : ℂ}
    (hα : inClosedUnitHalfDisk α) (hβ : inClosedUnitHalfDisk β) (hz : inClosedUnitHalfDisk z) :
    (pencilQuadFactor α * pencilQuadFactor β).rootMultiplicity z =
      (if z = α then (if α = 1 ∨ α = -1 then 2 else 1) else 0) +
      (if z = β then (if β = 1 ∨ β = -1 then 2 else 1) else 0) := by
  rw [Polynomial.rootMultiplicity_mul
    (mul_ne_zero (pencilQuadFactor_ne_zero α) (pencilQuadFactor_ne_zero β)),
    rootMultiplicity_pencilQuadFactor_of_inClosedUnitHalfDisk hz hα,
    rootMultiplicity_pencilQuadFactor_of_inClosedUnitHalfDisk hz hβ]

private lemma complex_one_ne_neg_one : (1 : ℂ) ≠ -1 := by norm_num
private lemma complex_neg_one_ne_one : (-1 : ℂ) ≠ 1 := by norm_num

end ModelInvariants

/-! ### Uniqueness of Canonical Representatives and Theorem 3 -/

section MainTheorem

private lemma h03_derivationDim_cases (lam : ℂ) :
    (Heisenberg5Model.h03 lam).derivationDim = 16 ∨
      (Heisenberg5Model.h03 lam).derivationDim = 14 := by
  simp only [Heisenberg5Model.derivationDim_h03]; split_ifs <;> omega

private lemma h05_derivationDim_cases (lam : ℂ) :
    (Heisenberg5Model.h05 lam).derivationDim = 12 ∨
      (Heisenberg5Model.h05 lam).derivationDim = 10 := by
  by_cases h1 : lam = 1
  · subst h1; left; simp [complex_one_ne_neg_one]
  · simp only [Heisenberg5Model.derivationDim_h05, h1, ↓reduceIte]; split_ifs <;> omega

private lemma h09_derivationDim_cases (lam : ℂ) :
    (Heisenberg5Model.h09 lam).derivationDim = 9 ∨
      (Heisenberg5Model.h09 lam).derivationDim = 7 := by
  simp only [Heisenberg5Model.derivationDim_h09]; split_ifs <;> omega

private lemma h13_derivationDim_cases (lam mu : ℂ) :
    (Heisenberg5Model.h13 lam mu).derivationDim = 15 ∨
      (Heisenberg5Model.h13 lam mu).derivationDim = 11 ∨
      (Heisenberg5Model.h13 lam mu).derivationDim = 9 ∨
      (Heisenberg5Model.h13 lam mu).derivationDim = 7 := by
  by_cases h1 : lam = -1
  · subst h1
    by_cases h2 : mu = -1
    · subst h2; left; simp
    · right; right; left; simp [thetaParam_neg_one_left mu h2]
  · by_cases h2 : mu = -1
    · subst h2; right; right; left; simp [thetaParam_neg_one_right lam h1]
    · by_cases h3 : mu = lam
      · subst h3
        by_cases h4 : mu = 1
        · subst h4; right; left; simp
        · right; right; left; simp [thetaParam_diag_of_ne mu h1 h4]
      · right; right; right; simp [thetaParam_generic h1 h2 h3]

private lemma h14_derivationDim_cases (lam : ℂ) :
    (Heisenberg5Model.h14 lam).derivationDim = 11 ∨
      (Heisenberg5Model.h14 lam).derivationDim = 7 := by
  simp only [Heisenberg5Model.derivationDim_h14]; split_ifs <;> omega

private def modelTag : Heisenberg5Model → ℕ
  | .h01 => 1 | .h02 => 2 | .h03 _ => 3 | .h04 => 4 | .h05 _ => 5
  | .h06 => 6 | .h07 => 7 | .h08 => 8 | .h09 _ => 9 | .h10 => 10
  | .h11 => 11 | .h12 => 12 | .h13 _ _ => 13 | .h14 _ => 14 | .h15 => 15

private lemma eq_of_isomorphic_h01 {m₂ : Heisenberg5Model}
    (hdim : Heisenberg5Model.h01.derivationDim = m₂.derivationDim) :
    Heisenberg5Model.h01 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h01] at hdim
  cases m₂ with
  | h01 => rfl
  | h02 => simp only [Heisenberg5Model.derivationDim_h02] at hdim; omega
  | h03 lam => rcases h03_derivationDim_cases lam with h | h <;> omega
  | h04 => simp only [Heisenberg5Model.derivationDim_h04] at hdim; omega
  | h05 lam => rcases h05_derivationDim_cases lam with h | h <;> omega
  | h06 => simp only [Heisenberg5Model.derivationDim_h06] at hdim; omega
  | h07 => simp only [Heisenberg5Model.derivationDim_h07] at hdim; omega
  | h08 => simp only [Heisenberg5Model.derivationDim_h08] at hdim; omega
  | h09 lam => rcases h09_derivationDim_cases lam with h | h <;> omega
  | h10 => simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega
  | h11 => simp only [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h13 lam mu => rcases h13_derivationDim_cases lam mu with h | h | h | h <;> omega
  | h14 lam => rcases h14_derivationDim_cases lam with h | h <;> omega
  | h15 => simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega

private lemma eq_of_isomorphic_h02 {m₂ : Heisenberg5Model}
    (hdim : Heisenberg5Model.h02.derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent Heisenberg5Model.h02.toMatrix m₂.toMatrix)
    (hle : 2 ≤ modelTag m₂) : Heisenberg5Model.h02 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h02] at hdim
  cases m₂ with
  | h01 => simp only [modelTag] at hle; omega
  | h02 => rfl
  | h03 lam =>
      have hlam : lam ≠ -1 := by
        intro h; subst h; simp only [Heisenberg5Model.derivationDim_h03, ↓reduceIte] at hdim
        omega
      have hrk := isCongruent_symmPart_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h02, Heisenberg5Model.toMatrix_h03] at hrk
      rw [symmPart_rank_matH02, symmPart_rank_matH03 hlam] at hrk
      omega
  | h04 => simp only [Heisenberg5Model.derivationDim_h04] at hdim; omega
  | h05 lam => rcases h05_derivationDim_cases lam with h | h <;> omega
  | h06 => simp only [Heisenberg5Model.derivationDim_h06] at hdim; omega
  | h07 => simp only [Heisenberg5Model.derivationDim_h07] at hdim; omega
  | h08 => simp only [Heisenberg5Model.derivationDim_h08] at hdim; omega
  | h09 lam => rcases h09_derivationDim_cases lam with h | h <;> omega
  | h10 => simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega
  | h11 => simp only [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h13 lam mu => rcases h13_derivationDim_cases lam mu with h | h | h | h <;> omega
  | h14 lam => rcases h14_derivationDim_cases lam with h | h <;> omega
  | h15 => simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega

private lemma eq_of_isomorphic_h03 {lam₁ : ℂ} {m₂ : Heisenberg5Model}
    (hm₁ : (Heisenberg5Model.h03 lam₁).IsCanonical) (hm₂ : m₂.IsCanonical)
    (hdim : (Heisenberg5Model.h03 lam₁).derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent (Heisenberg5Model.h03 lam₁).toMatrix m₂.toMatrix)
    (hle : 3 ≤ modelTag m₂) : Heisenberg5Model.h03 lam₁ = m₂ := by
  rcases h03_derivationDim_cases lam₁ with hd | hd <;> rw [hd] at hdim
  all_goals
    cases m₂ with
    | h01 | h02 => simp only [modelTag] at hle; omega
    | h03 lam₂ =>
        by_cases heq : lam₂ = lam₁
        · rw [heq]
        · exfalso
          have hrk := isCongruent_pencilMat_rank_eq lam₁ hcong
          simp only [Heisenberg5Model.toMatrix_h03] at hrk
          have hle1 := pencilMat_rank_matH03_self lam₁
          have hge2 := two_le_pencilMat_rank_matH03_of_ne hm₁ hm₂ heq
          omega
    | h04 => simp only [Heisenberg5Model.derivationDim_h04] at hdim; omega
    | h05 lam => rcases h05_derivationDim_cases lam with h | h <;> omega
    | h06 => simp only [Heisenberg5Model.derivationDim_h06] at hdim; omega
    | h07 => simp only [Heisenberg5Model.derivationDim_h07] at hdim; omega
    | h08 => simp only [Heisenberg5Model.derivationDim_h08] at hdim; omega
    | h09 lam => rcases h09_derivationDim_cases lam with h | h <;> omega
    | h10 => simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega
    | h11 => simp only [Heisenberg5Model.derivationDim_h11] at hdim; omega
    | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
    | h13 lam mu => rcases h13_derivationDim_cases lam mu with h | h | h | h <;> omega
    | h14 lam => rcases h14_derivationDim_cases lam with h | h <;> omega
    | h15 => simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega

private lemma eq_of_isomorphic_h04 {m₂ : Heisenberg5Model}
    (hdim : Heisenberg5Model.h04.derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent Heisenberg5Model.h04.toMatrix m₂.toMatrix)
    (hle : 4 ≤ modelTag m₂) : Heisenberg5Model.h04 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h04] at hdim
  cases m₂ with
  | h01 | h02 | h03 _ => simp only [modelTag] at hle; omega
  | h04 => rfl
  | h05 lam =>
      have hlam : lam ≠ -1 := by
        intro h; subst h
        simp only [Heisenberg5Model.derivationDim_h05, complex_neg_one_ne_one, ↓reduceIte] at hdim
        omega
      have hrk := isCongruent_symmPart_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h04, Heisenberg5Model.toMatrix_h05] at hrk
      rw [symmPart_rank_matH04, symmPart_rank_matH05 hlam] at hrk
      omega
  | h06 => simp only [Heisenberg5Model.derivationDim_h06] at hdim; omega
  | h07 =>
      have hrk := isCongruent_symmPart_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h04, Heisenberg5Model.toMatrix_h07] at hrk
      rw [symmPart_rank_matH04, symmPart_rank_matH07] at hrk
      omega
  | h08 => simp only [Heisenberg5Model.derivationDim_h08] at hdim; omega
  | h09 lam => rcases h09_derivationDim_cases lam with h | h <;> omega
  | h10 => simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega
  | h11 => simp only [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h13 lam mu => rcases h13_derivationDim_cases lam mu with h | h | h | h <;> omega
  | h14 lam => rcases h14_derivationDim_cases lam with h | h <;> omega
  | h15 => simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega

private lemma eq_of_isomorphic_h05 {lam₁ : ℂ} {m₂ : Heisenberg5Model}
    (hm₁ : (Heisenberg5Model.h05 lam₁).IsCanonical) (hm₂ : m₂.IsCanonical)
    (hdim : (Heisenberg5Model.h05 lam₁).derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent (Heisenberg5Model.h05 lam₁).toMatrix m₂.toMatrix)
    (hle : 5 ≤ modelTag m₂) : Heisenberg5Model.h05 lam₁ = m₂ := by
  cases m₂ with
  | h01 | h02 | h03 _ | h04 => simp only [modelTag] at hle; omega
  | h05 lam₂ =>
      by_cases h1 : lam₁ = 1
      · subst h1
        have h2 : lam₂ = 1 := by
          by_cases h2' : lam₂ = 1
          · exact h2'
          · by_cases hm2' : lam₂ = -1
            · subst hm2'
              have hrk := isCongruent_skewPart_rank_eq hcong
              simp only [Heisenberg5Model.toMatrix_h05] at hrk
              rw [skewPart_rank_matH05_one, skewPart_rank_matH05_neg_one] at hrk
              omega
            · simp only [Heisenberg5Model.derivationDim_h05, complex_one_ne_neg_one, h2', hm2',
                ↓reduceIte] at hdim
              omega
        rw [h2]
      · by_cases hm1 : lam₁ = -1
        · subst hm1
          have h2 : lam₂ = -1 := by
            by_cases hm2' : lam₂ = -1
            · exact hm2'
            · by_cases h2' : lam₂ = 1
              · subst h2'
                have hrk := isCongruent_skewPart_rank_eq hcong
                simp only [Heisenberg5Model.toMatrix_h05] at hrk
                rw [skewPart_rank_matH05_neg_one, skewPart_rank_matH05_one] at hrk
                omega
              · simp only [Heisenberg5Model.derivationDim_h05, complex_neg_one_ne_one, h2', hm2',
                  ↓reduceIte] at hdim
                omega
          rw [h2]
        · by_cases heq : lam₂ = lam₁
          · rw [heq]
          · exfalso
            have hrk := isCongruent_pencilMat_rank_eq lam₁ hcong
            simp only [Heisenberg5Model.toMatrix_h05] at hrk
            have hle2 := pencilMat_rank_matH05_self lam₁
            have hge3 := three_le_pencilMat_rank_matH05_of_ne hm₁ hm₂ h1 heq
            omega
  | h06 =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        (rw [hd] at hdim; simp only [Heisenberg5Model.derivationDim_h06] at hdim; omega)
  | h07 =>
      have hone : lam₁ ≠ 1 := by
        intro h; subst h
        simp only [Heisenberg5Model.derivationDim_h05, Heisenberg5Model.derivationDim_h07,
          complex_one_ne_neg_one, ↓reduceIte] at hdim
        omega
      have hrk := isCongruent_pencilMat_rank_eq lam₁ hcong
      simp only [Heisenberg5Model.toMatrix_h05, Heisenberg5Model.toMatrix_h07] at hrk
      have hle2 := pencilMat_rank_matH05_self lam₁
      have hge3 := three_le_pencilMat_rank_matH07 hone
      omega
  | h08 =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        (rw [hd] at hdim; simp only [Heisenberg5Model.derivationDim_h08] at hdim; omega)
  | h09 lam =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        rcases h09_derivationDim_cases lam with h | h <;> omega
  | h10 =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        (rw [hd] at hdim; simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega)
  | h11 =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        (rw [hd] at hdim; simp only [Heisenberg5Model.derivationDim_h11] at hdim; omega)
  | h12 =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        (rw [hd] at hdim; simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega)
  | h13 lam mu =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        rcases h13_derivationDim_cases lam mu with h | h | h | h <;> omega
  | h14 lam =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        rcases h14_derivationDim_cases lam with h | h <;> omega
  | h15 =>
      rcases h05_derivationDim_cases lam₁ with hd | hd <;>
        (rw [hd] at hdim; simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega)

private lemma eq_of_isomorphic_h06 {m₂ : Heisenberg5Model}
    (hdim : Heisenberg5Model.h06.derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent Heisenberg5Model.h06.toMatrix m₂.toMatrix)
    (hle : 6 ≤ modelTag m₂) : Heisenberg5Model.h06 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h06] at hdim
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ => simp only [modelTag] at hle; omega
  | h06 => rfl
  | h07 => simp only [Heisenberg5Model.derivationDim_h07] at hdim; omega
  | h08 => simp only [Heisenberg5Model.derivationDim_h08] at hdim; omega
  | h09 lam => rcases h09_derivationDim_cases lam with h | h <;> omega
  | h10 => simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega
  | h11 => simp only [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h13 lam mu =>
      have hrk := isCongruent_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h06, Heisenberg5Model.toMatrix_h13] at hrk
      have hlam0 : lam ≠ 0 := by
        intro h0; subst h0
        by_cases hmu1 : mu = -1
        · subst hmu1; norm_num [thetaParam_def] at hdim
        · by_cases hmu0 : mu = 0
          · subst hmu0; norm_num [thetaParam_def] at hdim
          · simp only [Heisenberg5Model.derivationDim_h13, thetaParam_def, hmu1, Ne.symm hmu0,
              ↓reduceIte, and_false, add_zero] at hdim
            norm_num at hdim
      have hmu0 : mu ≠ 0 := by
        intro h0; subst h0
        by_cases hlam1 : lam = -1
        · subst hlam1; norm_num [thetaParam_def] at hdim
        · by_cases hlam0 : lam = 0
          · subst hlam0; norm_num [thetaParam_def] at hdim
          · norm_num [Heisenberg5Model.derivationDim_h13, thetaParam_def, hlam1, hlam0] at hdim
      rw [rank_matH06, rank_matH13 hlam0 hmu0] at hrk
      omega
  | h14 lam =>
      have hlam : lam = -1 := by
        by_contra hne
        simp only [Heisenberg5Model.derivationDim_h14, hne, ↓reduceIte] at hdim; omega
      subst hlam
      have hrk := isCongruent_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h06, Heisenberg5Model.toMatrix_h14] at hrk
      rw [rank_matH06, rank_matH14 (by norm_num)] at hrk
      omega
  | h15 => simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega

private lemma eq_of_isomorphic_h07 {m₂ : Heisenberg5Model}
    (hdim : Heisenberg5Model.h07.derivationDim = m₂.derivationDim)
    (hle : 7 ≤ modelTag m₂) : Heisenberg5Model.h07 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h07] at hdim
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ | h06 => simp only [modelTag] at hle; omega
  | h07 => rfl
  | h08 => simp only [Heisenberg5Model.derivationDim_h08] at hdim; omega
  | h09 lam => rcases h09_derivationDim_cases lam with h | h <;> omega
  | h10 => simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega
  | h11 => simp only [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h13 lam mu => rcases h13_derivationDim_cases lam mu with h | h | h | h <;> omega
  | h14 lam => rcases h14_derivationDim_cases lam with h | h <;> omega
  | h15 => simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega

private lemma eq_of_isomorphic_h08 {m₂ : Heisenberg5Model}
    (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h08.derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent Heisenberg5Model.h08.toMatrix m₂.toMatrix)
    (hle : 8 ≤ modelTag m₂) : Heisenberg5Model.h08 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h08] at hdim
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ | h06 | h07 => simp only [modelTag] at hle; omega
  | h08 => rfl
  | h09 lam =>
      rw [Heisenberg5Model.isCanonical_h09] at hm₂
      have hm := isCongruent_pencilRootMult_eq (-1) hcong
      simp only [Heisenberg5Model.toMatrix_h08, Heisenberg5Model.toMatrix_h09,
        matrixPencilPoly_matH08, matrixPencilPoly_matH09, sq] at hm
      rw [rootMult_pencilProd inClosedUnitHalfDisk_neg_one inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one,
        rootMult_pencilProd hm₂.1 hm₂.1 inClosedUnitHalfDisk_neg_one] at hm
      simp [hm₂.2.1.symm] at hm
  | h10 => simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega
  | h11 =>
      have hm := isCongruent_pencilRootMult_eq (-1) hcong
      simp only [Heisenberg5Model.toMatrix_h08, Heisenberg5Model.toMatrix_h11,
        matrixPencilPoly_matH08, matrixPencilPoly_matH11, sq] at hm
      rw [rootMult_pencilProd inClosedUnitHalfDisk_neg_one inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one,
        rootMult_pencilProd inClosedUnitHalfDisk_one inClosedUnitHalfDisk_one
          inClosedUnitHalfDisk_neg_one] at hm
      norm_num [complex_neg_one_ne_one] at hm
  | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h13 lam mu =>
      rw [Heisenberg5Model.isCanonical_h13] at hm₂
      have hlam : lam ≠ -1 := by
        intro h; subst h
        have hmu1 := eq_neg_one_of_neg_one_sub_inRightHalfPlane hm₂.2.1 hm₂.2.2
        subst hmu1; norm_num at hdim
      have hmu : mu ≠ -1 := by
        intro h; subst h; simp [thetaParam_neg_one_right lam hlam] at hdim
      have hm := isCongruent_pencilRootMult_eq (-1) hcong
      simp only [Heisenberg5Model.toMatrix_h08, Heisenberg5Model.toMatrix_h13,
        matrixPencilPoly_matH08, matrixPencilPoly_matH13, sq] at hm
      rw [rootMult_pencilProd inClosedUnitHalfDisk_neg_one inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one,
        rootMult_pencilProd hm₂.1 hm₂.2.1 inClosedUnitHalfDisk_neg_one] at hm
      simp [hlam.symm, hmu.symm] at hm
  | h14 lam =>
      have hlam : lam ≠ -1 := by
        intro h; subst h; norm_num at hdim
      have hm := isCongruent_pencilRootMult_eq (-1) hcong
      simp only [Heisenberg5Model.toMatrix_h08, Heisenberg5Model.toMatrix_h14,
        matrixPencilPoly_matH08, matrixPencilPoly_matH14, sq] at hm
      rw [rootMult_pencilProd inClosedUnitHalfDisk_neg_one inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one,
        rootMult_pencilProd hm₂ inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one] at hm
      simp [hlam.symm] at hm
  | h15 =>
      have hrk := isCongruent_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h08, Heisenberg5Model.toMatrix_h15] at hrk
      rw [rank_matH08, rank_matH15] at hrk
      omega

private lemma eq_of_isomorphic_h09 {lam₁ : ℂ} {m₂ : Heisenberg5Model}
    (hm₁ : (Heisenberg5Model.h09 lam₁).IsCanonical) (hm₂ : m₂.IsCanonical)
    (hdim : (Heisenberg5Model.h09 lam₁).derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent (Heisenberg5Model.h09 lam₁).toMatrix m₂.toMatrix)
    (hle : 9 ≤ modelTag m₂) : Heisenberg5Model.h09 lam₁ = m₂ := by
  rw [Heisenberg5Model.isCanonical_h09] at hm₁
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ | h06 | h07 | h08 => simp only [modelTag] at hle; omega
  | h09 lam₂ =>
      rw [Heisenberg5Model.isCanonical_h09] at hm₂
      by_cases heq : lam₂ = lam₁
      · rw [heq]
      · exfalso
        have hm := isCongruent_pencilRootMult_eq lam₁ hcong
        simp only [Heisenberg5Model.toMatrix_h09, matrixPencilPoly_matH09, sq] at hm
        rw [rootMult_pencilProd hm₁.1 hm₁.1 hm₁.1, rootMult_pencilProd hm₂.1 hm₂.1 hm₁.1] at hm
        simp [Ne.symm heq] at hm
        by_cases hpm : lam₁ = 1 ∨ lam₁ = -1 <;> simp [hpm] at hm
  | h10 =>
      rcases h09_derivationDim_cases lam₁ with hd | hd <;>
        (rw [hd] at hdim; simp only [Heisenberg5Model.derivationDim_h10] at hdim; omega)
  | h11 =>
      have hm := isCongruent_pencilRootMult_eq 1 hcong
      simp only [Heisenberg5Model.toMatrix_h09, Heisenberg5Model.toMatrix_h11,
        matrixPencilPoly_matH09, matrixPencilPoly_matH11, sq] at hm
      rw [rootMult_pencilProd hm₁.1 hm₁.1 inClosedUnitHalfDisk_one,
        rootMult_pencilProd inClosedUnitHalfDisk_one inClosedUnitHalfDisk_one
          inClosedUnitHalfDisk_one] at hm
      have h1 : lam₁ ≠ 1 := by
        intro h; subst h; norm_num at hdim
      simp [h1.symm] at hm
  | h12 =>
      have hm := isCongruent_pencilRootMult_eq (-1) hcong
      simp only [Heisenberg5Model.toMatrix_h09, Heisenberg5Model.toMatrix_h12,
        matrixPencilPoly_matH09, matrixPencilPoly_matH12, sq] at hm
      rw [rootMult_pencilProd hm₁.1 hm₁.1 inClosedUnitHalfDisk_neg_one,
        rootMult_pencilProd inClosedUnitHalfDisk_neg_one inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one] at hm
      simp [hm₁.2.1.symm] at hm
  | h13 lam₂ mu₂ =>
      rw [Heisenberg5Model.isCanonical_h13] at hm₂
      by_cases h1 : lam₁ = 1
      · subst h1
        have hm2 := isCongruent_pencilRootMult_eq 1 hcong
        simp only [Heisenberg5Model.toMatrix_h09, Heisenberg5Model.toMatrix_h13,
          matrixPencilPoly_matH09, matrixPencilPoly_matH13, sq] at hm2
        rw [rootMult_pencilProd inClosedUnitHalfDisk_one inClosedUnitHalfDisk_one
            inClosedUnitHalfDisk_one,
          rootMult_pencilProd hm₂.1 hm₂.2.1 inClosedUnitHalfDisk_one] at hm2
        by_cases hL : lam₂ = 1 <;> by_cases hM : mu₂ = 1
        · subst hL; subst hM; norm_num at hdim
        · subst hL; simp [complex_one_ne_neg_one, Ne.symm hM] at hm2
        · subst hM; simp [complex_one_ne_neg_one, Ne.symm hL] at hm2
        · simp [complex_one_ne_neg_one, Ne.symm hL, Ne.symm hM] at hm2
      · have hm := isCongruent_pencilRootMult_eq lam₁ hcong
        simp only [Heisenberg5Model.toMatrix_h09, Heisenberg5Model.toMatrix_h13,
          matrixPencilPoly_matH09, matrixPencilPoly_matH13, sq] at hm
        rw [rootMult_pencilProd hm₁.1 hm₁.1 hm₁.1,
          rootMult_pencilProd hm₂.1 hm₂.2.1 hm₁.1] at hm
        have hpm : ¬ (lam₁ = 1 ∨ lam₁ = -1) := fun h ↦ h.elim h1 hm₁.2.1
        by_cases hL : lam₂ = lam₁ <;> by_cases hM : mu₂ = lam₁
        · subst hL; subst hM
          simp only [Heisenberg5Model.derivationDim_h09, Heisenberg5Model.derivationDim_h13,
            h1, ↓reduceIte, add_zero, thetaParam_diag_of_ne _ hm₁.2.1 h1] at hdim
          omega
        · subst hL; simp [hpm, Ne.symm hM] at hm
        · subst hM; simp [hpm, Ne.symm hL] at hm
        · simp [hpm, Ne.symm hL, Ne.symm hM] at hm
  | h14 lam₂ =>
      have hlam₂ : lam₂ ≠ -1 := by
        intro h; subst h
        simp only [Heisenberg5Model.derivationDim_h09, Heisenberg5Model.derivationDim_h14,
          ↓reduceIte] at hdim
        split_ifs at hdim <;> omega
      have hm := isCongruent_pencilRootMult_eq (-1) hcong
      simp only [Heisenberg5Model.toMatrix_h09, Heisenberg5Model.toMatrix_h14,
        matrixPencilPoly_matH09, matrixPencilPoly_matH14, sq] at hm
      rw [rootMult_pencilProd hm₁.1 hm₁.1 inClosedUnitHalfDisk_neg_one,
        rootMult_pencilProd hm₂ inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one] at hm
      simp [hm₁.2.1.symm, hlam₂.symm] at hm
  | h15 =>
      have hrk := isCongruent_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h09, Heisenberg5Model.toMatrix_h15] at hrk
      rw [rank_matH09 hm₁.2.2, rank_matH15] at hrk
      omega

private lemma eq_of_isomorphic_h10 {m₂ : Heisenberg5Model}
    (hdim : Heisenberg5Model.h10.derivationDim = m₂.derivationDim)
    (hle : 10 ≤ modelTag m₂) : Heisenberg5Model.h10 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h10] at hdim
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ | h06 | h07 | h08 | h09 _ =>
      simp only [modelTag] at hle; omega
  | h10 => rfl
  | h11 => simp only [Heisenberg5Model.derivationDim_h11] at hdim; omega
  | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h13 lam mu => rcases h13_derivationDim_cases lam mu with h | h | h | h <;> omega
  | h14 lam => rcases h14_derivationDim_cases lam with h | h <;> omega
  | h15 => simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega

private lemma eq_of_isomorphic_h11 {m₂ : Heisenberg5Model}
    (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h11.derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent Heisenberg5Model.h11.toMatrix m₂.toMatrix)
    (hle : 11 ≤ modelTag m₂) : Heisenberg5Model.h11 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h11] at hdim
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ | h06 | h07 | h08 | h09 _ | h10 =>
      simp only [modelTag] at hle; omega
  | h11 => rfl
  | h12 => simp only [Heisenberg5Model.derivationDim_h12] at hdim; omega
  | h13 lam mu =>
      rw [Heisenberg5Model.isCanonical_h13] at hm₂
      have hm := isCongruent_pencilRootMult_eq 1 hcong
      simp only [Heisenberg5Model.toMatrix_h11, Heisenberg5Model.toMatrix_h13,
        matrixPencilPoly_matH11, matrixPencilPoly_matH13, sq] at hm
      rw [rootMult_pencilProd inClosedUnitHalfDisk_one inClosedUnitHalfDisk_one
          inClosedUnitHalfDisk_one,
        rootMult_pencilProd hm₂.1 hm₂.2.1 inClosedUnitHalfDisk_one] at hm
      by_cases hL : lam = 1 <;> by_cases hM : mu = 1
      · subst hL; subst hM; norm_num at hdim
      · subst hL; simp [complex_one_ne_neg_one, Ne.symm hM] at hm
      · subst hM; simp [complex_one_ne_neg_one, Ne.symm hL] at hm
      · simp [complex_one_ne_neg_one, Ne.symm hL, Ne.symm hM] at hm
  | h14 lam =>
      have hlam : lam ≠ -1 := by
        intro h; subst h; norm_num at hdim
      have hm := isCongruent_pencilRootMult_eq (-1) hcong
      simp only [Heisenberg5Model.toMatrix_h11, Heisenberg5Model.toMatrix_h14,
        matrixPencilPoly_matH11, matrixPencilPoly_matH14, sq] at hm
      rw [rootMult_pencilProd inClosedUnitHalfDisk_one inClosedUnitHalfDisk_one
          inClosedUnitHalfDisk_neg_one,
        rootMult_pencilProd hm₂ inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one] at hm
      norm_num [complex_neg_one_ne_one, hlam.symm] at hm
  | h15 =>
      have hrk := isCongruent_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h11, Heisenberg5Model.toMatrix_h15] at hrk
      rw [rank_matH11, rank_matH15] at hrk
      omega

private lemma eq_of_isomorphic_h12 {m₂ : Heisenberg5Model}
    (hm₂ : m₂.IsCanonical)
    (hdim : Heisenberg5Model.h12.derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent Heisenberg5Model.h12.toMatrix m₂.toMatrix)
    (hle : 12 ≤ modelTag m₂) : Heisenberg5Model.h12 = m₂ := by
  simp only [Heisenberg5Model.derivationDim_h12] at hdim
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ | h06 | h07 | h08 | h09 _ | h10 | h11 =>
      simp only [modelTag] at hle; omega
  | h12 => rfl
  | h13 lam mu =>
      rw [Heisenberg5Model.isCanonical_h13] at hm₂
      have hlam : lam ≠ -1 := by
        intro h; subst h
        have hmu1 := eq_neg_one_of_neg_one_sub_inRightHalfPlane hm₂.2.1 hm₂.2.2
        subst hmu1; norm_num at hdim
      have hm := isCongruent_pencilRootMult_eq (-1) hcong
      simp only [Heisenberg5Model.toMatrix_h12, Heisenberg5Model.toMatrix_h13,
        matrixPencilPoly_matH12, matrixPencilPoly_matH13] at hm
      rw [rootMult_pencilProd inClosedUnitHalfDisk_neg_one inClosedUnitHalfDisk_neg_one
          inClosedUnitHalfDisk_neg_one,
        rootMult_pencilProd hm₂.1 hm₂.2.1 inClosedUnitHalfDisk_neg_one] at hm
      simp [hlam.symm] at hm
      split_ifs at hm <;> omega
  | h14 lam => rcases h14_derivationDim_cases lam with h | h <;> omega
  | h15 => simp only [Heisenberg5Model.derivationDim_h15] at hdim; omega

private lemma eq_of_isomorphic_h13 {lam₁ mu₁ : ℂ} {m₂ : Heisenberg5Model}
    (hm₁ : (Heisenberg5Model.h13 lam₁ mu₁).IsCanonical) (hm₂ : m₂.IsCanonical)
    (hdim : (Heisenberg5Model.h13 lam₁ mu₁).derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent (Heisenberg5Model.h13 lam₁ mu₁).toMatrix m₂.toMatrix)
    (hle : 13 ≤ modelTag m₂) : Heisenberg5Model.h13 lam₁ mu₁ = m₂ := by
  rw [Heisenberg5Model.isCanonical_h13] at hm₁
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ | h06 | h07 | h08 | h09 _ | h10 | h11 | h12 =>
      simp only [modelTag] at hle; omega
  | h13 lam₂ mu₂ =>
      rw [Heisenberg5Model.isCanonical_h13] at hm₂
      simp only [Heisenberg5Model.toMatrix_h13] at hcong
      rcases hcong with ⟨P, hP⟩
      have hdet : P.val.det ^ 2 ≠ 0 :=
        pow_ne_zero 2 ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).ne_zero
      have hp := matrixPencilPoly_congr P.val (matH13 lam₁ mu₁)
      rw [hP] at hp
      simp only [matrixPencilPoly_matH13] at hp
      obtain ⟨rfl, rfl⟩ := eq_of_pencilQuadFactor_mul_eq_of_inRightHalfPlane
        hm₁.1 hm₁.2.1 hm₂.1 hm₂.2.1 hm₁.2.2 hm₂.2.2 hdet hp
      rfl
  | h14 lam₂ =>
      by_cases hm2 : lam₂ = -1
      · subst hm2
        have h11 : lam₁ = 1 ∧ mu₁ = 1 := by
          by_cases hl : lam₁ = -1
          · subst hl
            have hmu1 := eq_neg_one_of_neg_one_sub_inRightHalfPlane hm₁.2.1 hm₁.2.2
            subst hmu1; norm_num at hdim
          · by_cases hm : mu₁ = -1
            · subst hm
              simp only [Heisenberg5Model.derivationDim_h13, Heisenberg5Model.derivationDim_h14,
                thetaParam_neg_one_right lam₁ hl, ↓reduceIte] at hdim
              omega
            · by_cases heq : mu₁ = lam₁
              · subst heq
                by_cases h1 : mu₁ = 1
                · subst h1; exact ⟨rfl, rfl⟩
                · simp only [Heisenberg5Model.derivationDim_h13, Heisenberg5Model.derivationDim_h14,
                    thetaParam_diag_of_ne mu₁ hl h1, ↓reduceIte] at hdim
                  omega
              · simp only [Heisenberg5Model.derivationDim_h13, Heisenberg5Model.derivationDim_h14,
                  thetaParam_generic hl hm heq, ↓reduceIte] at hdim
                omega
        rcases h11 with ⟨rfl, rfl⟩
        have hrk := isCongruent_skewPart_rank_eq hcong
        simp only [Heisenberg5Model.toMatrix_h13, Heisenberg5Model.toMatrix_h14] at hrk
        have hle1 := one_le_skewPart_rank_matH14_neg_one
        rw [skewPart_rank_matH13_one_one] at hrk
        omega
      · have hlam1 : lam₁ ≠ -1 := by
          intro h; subst h
          have hmu1 := eq_neg_one_of_neg_one_sub_inRightHalfPlane hm₁.2.1 hm₁.2.2
          subst hmu1
          simp only [Heisenberg5Model.derivationDim_h13, Heisenberg5Model.derivationDim_h14,
            thetaParam_neg_one_neg_one, hm2, ↓reduceIte] at hdim
          omega
        have hmu1 : mu₁ ≠ -1 := by
          intro h; subst h
          simp only [Heisenberg5Model.derivationDim_h13, Heisenberg5Model.derivationDim_h14,
            thetaParam_neg_one_right lam₁ hlam1, hm2, ↓reduceIte] at hdim
          omega
        have hm := isCongruent_pencilRootMult_eq (-1) hcong
        simp only [Heisenberg5Model.toMatrix_h13, Heisenberg5Model.toMatrix_h14,
          matrixPencilPoly_matH13, matrixPencilPoly_matH14] at hm
        rw [rootMult_pencilProd hm₁.1 hm₁.2.1 inClosedUnitHalfDisk_neg_one,
          rootMult_pencilProd hm₂ inClosedUnitHalfDisk_neg_one
            inClosedUnitHalfDisk_neg_one] at hm
        simp [hlam1.symm, hmu1.symm, Ne.symm hm2] at hm
  | h15 =>
      have hrk := isCongruent_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h13, Heisenberg5Model.toMatrix_h15] at hrk
      have hlam0 : lam₁ ≠ 0 := by
        intro h0; subst h0
        have hmu0 : mu₁ ≠ 0 := by
          intro h; subst h; norm_num [thetaParam_def] at hdim
        have hm := isCongruent_pencilRootMult_eq 0 hcong
        simp only [Heisenberg5Model.toMatrix_h13, Heisenberg5Model.toMatrix_h15,
          matrixPencilPoly_matH13, matrixPencilPoly_matH15] at hm
        rw [rootMult_pencilProd inClosedUnitHalfDisk_zero hm₁.2.1 inClosedUnitHalfDisk_zero,
          rootMult_pencilProd inClosedUnitHalfDisk_zero inClosedUnitHalfDisk_zero
            inClosedUnitHalfDisk_zero] at hm
        norm_num [hmu0.symm] at hm
      have hmu0 : mu₁ ≠ 0 := by
        intro h0; subst h0
        have hm := isCongruent_pencilRootMult_eq 0 hcong
        simp only [Heisenberg5Model.toMatrix_h13, Heisenberg5Model.toMatrix_h15,
          matrixPencilPoly_matH13, matrixPencilPoly_matH15] at hm
        rw [rootMult_pencilProd hm₁.1 inClosedUnitHalfDisk_zero inClosedUnitHalfDisk_zero,
          rootMult_pencilProd inClosedUnitHalfDisk_zero inClosedUnitHalfDisk_zero
            inClosedUnitHalfDisk_zero] at hm
        norm_num [hlam0.symm] at hm
      rw [rank_matH13 hlam0 hmu0, rank_matH15] at hrk
      omega

private lemma eq_of_isomorphic_h14 {lam₁ : ℂ} {m₂ : Heisenberg5Model}
    (hm₁ : (Heisenberg5Model.h14 lam₁).IsCanonical) (hm₂ : m₂.IsCanonical)
    (hdim : (Heisenberg5Model.h14 lam₁).derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent (Heisenberg5Model.h14 lam₁).toMatrix m₂.toMatrix)
    (hle : 14 ≤ modelTag m₂) : Heisenberg5Model.h14 lam₁ = m₂ := by
  cases m₂ with
  | h01 | h02 | h03 _ | h04 | h05 _ | h06 | h07 | h08 | h09 _ | h10 | h11 | h12 | h13 _ _ =>
      simp only [modelTag] at hle; omega
  | h14 lam₂ =>
      by_cases heq : lam₂ = lam₁
      · rw [heq]
      · exfalso
        have hm := isCongruent_pencilRootMult_eq lam₁ hcong
        simp only [Heisenberg5Model.toMatrix_h14, matrixPencilPoly_matH14] at hm
        rw [rootMult_pencilProd hm₁ inClosedUnitHalfDisk_neg_one hm₁,
          rootMult_pencilProd hm₂ inClosedUnitHalfDisk_neg_one hm₁] at hm
        simp [Ne.symm heq] at hm
        by_cases hpm : lam₁ = 1 ∨ lam₁ = -1 <;> simp [hpm] at hm
  | h15 =>
      have hrk := isCongruent_rank_eq hcong
      simp only [Heisenberg5Model.toMatrix_h14, Heisenberg5Model.toMatrix_h15] at hrk
      have hlam0 : lam₁ ≠ 0 := by
        intro h0; subst h0
        have hm := isCongruent_pencilRootMult_eq 0 hcong
        simp only [Heisenberg5Model.toMatrix_h14, Heisenberg5Model.toMatrix_h15,
          matrixPencilPoly_matH14, matrixPencilPoly_matH15] at hm
        rw [rootMult_pencilProd inClosedUnitHalfDisk_zero inClosedUnitHalfDisk_neg_one
            inClosedUnitHalfDisk_zero,
          rootMult_pencilProd inClosedUnitHalfDisk_zero inClosedUnitHalfDisk_zero
            inClosedUnitHalfDisk_zero] at hm
        norm_num at hm
      rw [rank_matH14 hlam0, rank_matH15] at hrk
      omega

private lemma eq_of_isomorphic_of_tag_le {m₁ m₂ : Heisenberg5Model}
    (hm₁ : m₁.IsCanonical) (hm₂ : m₂.IsCanonical)
    (hdim : m₁.derivationDim = m₂.derivationDim)
    (hcong : Matrix.IsCongruent m₁.toMatrix m₂.toMatrix)
    (hle : modelTag m₁ ≤ modelTag m₂) : m₁ = m₂ := by
  cases m₁ with
  | h01 => exact eq_of_isomorphic_h01 hdim
  | h02 => exact eq_of_isomorphic_h02 hdim hcong hle
  | h03 lam₁ => exact eq_of_isomorphic_h03 hm₁ hm₂ hdim hcong hle
  | h04 => exact eq_of_isomorphic_h04 hdim hcong hle
  | h05 lam₁ => exact eq_of_isomorphic_h05 hm₁ hm₂ hdim hcong hle
  | h06 => exact eq_of_isomorphic_h06 hdim hcong hle
  | h07 => exact eq_of_isomorphic_h07 hdim hle
  | h08 => exact eq_of_isomorphic_h08 hm₂ hdim hcong hle
  | h09 lam₁ => exact eq_of_isomorphic_h09 hm₁ hm₂ hdim hcong hle
  | h10 => exact eq_of_isomorphic_h10 hdim hle
  | h11 => exact eq_of_isomorphic_h11 hm₂ hdim hcong hle
  | h12 => exact eq_of_isomorphic_h12 hm₂ hdim hcong hle
  | h13 lam₁ mu₁ => exact eq_of_isomorphic_h13 hm₁ hm₂ hdim hcong hle
  | h14 lam₁ => exact eq_of_isomorphic_h14 hm₁ hm₂ hdim hcong hle
  | h15 =>
      cases m₂ with
      | h15 => rfl
      | h01 | h02 | h03 _ | h04 | h05 _ | h06 | h07 | h08 | h09 _ | h10 | h11 | h12 | h13 _ _
        | h14 _ => simp only [modelTag] at hle; omega

/-- Two canonical models `m₁, m₂ : Heisenberg5Model` yield isomorphic five-dimensional
noncommutative Heisenberg algebras if and only if `m₁ = m₂`. -/
theorem isomorphic_model_iff {m₁ m₂ : Heisenberg5Model}
    (hm₁ : m₁.IsCanonical) (hm₂ : m₂.IsCanonical) :
    Isomorphic (heisenbergStructOfMatrix m₁.toMatrix) (heisenbergStructOfMatrix m₂.toMatrix) ↔
      m₁ = m₂ := by
  refine ⟨fun hiso ↦ ?_, fun h ↦ by subst h; exact Isomorphic.refl _⟩
  have hdim : m₁.derivationDim = m₂.derivationDim :=
    (finrank_derivationLieAlgebra_model hm₁).symm.trans
      ((finrank_derivationLieAlgebra_eq_of_isomorphic hiso).trans
        (finrank_derivationLieAlgebra_model hm₂))
  have hcong : Matrix.IsCongruent m₁.toMatrix m₂.toMatrix :=
    (isomorphic_heisenbergStructOfMatrix_iff m₁.toMatrix m₂.toMatrix).mp hiso
  rcases le_total (modelTag m₁) (modelTag m₂) with hle | hle
  · exact eq_of_isomorphic_of_tag_le hm₁ hm₂ hdim hcong hle
  · exact (eq_of_isomorphic_of_tag_le hm₂ hm₁ hdim.symm hcong.symm hle).symm

private lemma heisenbergStructOfMatrix_ne_zero_of_isomorphic
    {A : AlgStruct ℂ 5} (hne : A ≠ 0) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hiso : Isomorphic A (heisenbergStructOfMatrix M)) : M ≠ 0 := by
  intro hM0
  subst hM0
  rw [heisenbergStructOfMatrix_zero] at hiso
  rcases hiso.symm with ⟨g, hg⟩
  change conjAction g 0 = A at hg
  rw [conjAction_zero] at hg
  exact hne hg.symm

/-- **Theorem 3** (`arXiv:2406.07557v1`, lines 392–483): Every nonzero five-dimensional complex
noncommutative Heisenberg algebra `A` is isomorphic to a unique canonical model
`m : Heisenberg5Model` (`m.IsCanonical`) from $\mathfrak{H}_{01}$–$\mathfrak{H}_{15}$, and its
derivation Lie algebra has complex dimension `m.derivationDim`. -/
theorem theorem1_classification (A : AlgStruct ℂ 5)
    (hH : IsNoncommHeisenberg A) (hne : A ≠ 0) :
    ∃! m : Heisenberg5Model,
      m.IsCanonical ∧
      Isomorphic A (heisenbergStructOfMatrix m.toMatrix) ∧
      Module.finrank ℂ (TauCeti.derivationLieAlgebra ℂ A.Alg) = m.derivationDim := by
  obtain ⟨M, hAM⟩ := exists_isomorphic_heisenbergStructOfMatrix hH
  have hM : M ≠ 0 := heisenbergStructOfMatrix_ne_zero_of_isomorphic hne hAM
  obtain ⟨m, hm, hMm⟩ := exists_canonical_model_congruent M hM
  have hMm_iso : Isomorphic (heisenbergStructOfMatrix M) (heisenbergStructOfMatrix m.toMatrix) :=
    (isomorphic_heisenbergStructOfMatrix_iff M m.toMatrix).mpr hMm
  have hAm_iso : Isomorphic A (heisenbergStructOfMatrix m.toMatrix) := hAM.trans hMm_iso
  refine ⟨m, ⟨hm, hAm_iso, ?_⟩, ?_⟩
  · exact (finrank_derivationLieAlgebra_eq_of_isomorphic hAm_iso).trans
      (finrank_derivationLieAlgebra_model hm)
  · rintro m' ⟨hm', hAm'_iso, -⟩
    exact (isomorphic_model_iff hm' hm).mp (hAm'_iso.symm.trans hAm_iso)

end MainTheorem

end Papers.arxiv_2406_07557
