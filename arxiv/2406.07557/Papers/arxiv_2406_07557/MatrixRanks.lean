module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Yury Volkov,
   "Degenerations of noncommutative Heisenberg algebras", arXiv:2406.07557,
   https://arxiv.org/abs/2406.07557, DOI: https://doi.org/10.1080/00927872.2023.2202752. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2406.07557/README.md.
-/

public import Papers.arxiv_2406_07557.MatrixBridge
public import Papers.arxiv_2406_07557.Models
import Mathlib.LinearAlgebra.Matrix.Rank
import Papers.arxiv_2406_07557.Congruence4
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Pencil Ranks for Canonical Five-Dimensional Heisenberg Algebras

This module computes the matrix ranks $\mathrm{rank}(M^T - \xi M)$ across all fifteen canonical
five-dimensional noncommutative Heisenberg matrix families `matH01`–`matH15` at $\xi = -1$,
$\xi = 1$, $\xi = 0$, and general spectral parameters $\xi$, from Ivan Kaygorodov and Yury Volkov,
*Degenerations of noncommutative Heisenberg algebras*, Communications in Algebra (2023)
(`arXiv:2406.07557v1`). Every theorem is proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2406.07557».rank_le_one_of_eq_outer`,
  `Papers.«arxiv-2406.07557».rank_le_two_of_eq_sum_outer`,
  `Papers.«arxiv-2406.07557».rank_le_three_of_row_zero`,
  `Papers.«arxiv-2406.07557».rank_le_three_of_det_eq_zero`,
  `Papers.«arxiv-2406.07557».one_le_rank_of_ne_zero`,
  `Papers.«arxiv-2406.07557».two_le_rank_of_minor`,
  `Papers.«arxiv-2406.07557».three_le_rank_of_minor`,
  `Papers.«arxiv-2406.07557».rank_eq_four_of_det_ne_zero`: $4 \times 4$ rank bounds via
  outer-product factorizations and nonvanishing minors.
* `Papers.«arxiv-2406.07557».pencilMat_rank_neg_one_h01` ..
  `Papers.«arxiv-2406.07557».pencilMat_rank_neg_one_model`: exact symmetric-part ranks
  $\mathrm{rank}(M^T + M)$ for all fifteen models.
* `Papers.«arxiv-2406.07557».pencilMat_rank_one_h01` ..
  `Papers.«arxiv-2406.07557».pencilMat_rank_one_model`: exact skew-part ranks
  $\mathrm{rank}(M^T - M)$ for all fifteen models.
* `Papers.«arxiv-2406.07557».rank_matH01` .. `Papers.«arxiv-2406.07557».rank_toMatrix_model`: exact
  matrix ranks ($\xi = 0$) for all fifteen models.
* `Papers.«arxiv-2406.07557».pencilMat_rank_matH02_of_ne` ..
  `Papers.«arxiv-2406.07557».pencilMat_rank_matH14_neg_one`: parameter-dependent pencil rank bounds
  for $\mathfrak{H}_{02}$, $\mathfrak{H}_{03}^\lambda$, $\mathfrak{H}_{04}$,
  $\mathfrak{H}_{05}^\lambda$, $\mathfrak{H}_{07}$, $\mathfrak{H}_{09}^\lambda$,
  $\mathfrak{H}_{13}^{\lambda;\mu}$, and $\mathfrak{H}_{14}^\lambda$.

## Source correspondence

* `main.tex`, lines 517–633 (Figure 1 non-edges) and
  lines 944–969 (twisted-center obstructions in Theorem 2).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07557

open scoped Matrix

/-! ### Reusable $4 \times 4$ Matrix Rank Bounds -/

section RankHelpers

lemma rank_le_one_of_eq_outer {M : Matrix (Fin 4) (Fin 4) ℂ} (u v : Fin 4 → ℂ)
    (h : ∀ i j : Fin 4, M i j = u i * v j) : M.rank ≤ 1 := by
  refine (Matrix.rank_le_iff_exists_eq_mul M 1).mpr
    ⟨Matrix.of fun i _ ↦ u i, Matrix.of fun _ j ↦ v j, ?_⟩
  ext i j
  simp [Matrix.mul_apply, h]

lemma rank_le_two_of_eq_sum_outer {M : Matrix (Fin 4) (Fin 4) ℂ} (u₁ u₂ v₁ v₂ : Fin 4 → ℂ)
    (h : ∀ i j : Fin 4, M i j = u₁ i * v₁ j + u₂ i * v₂ j) : M.rank ≤ 2 := by
  refine (Matrix.rank_le_iff_exists_eq_mul M 2).mpr
    ⟨Matrix.of fun i k ↦ if k = 0 then u₁ i else u₂ i,
     Matrix.of fun k j ↦ if k = 0 then v₁ j else v₂ j, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, h]

lemma rank_le_three_of_row_zero {M : Matrix (Fin 4) (Fin 4) ℂ} (i₀ : Fin 4)
    (h : ∀ j : Fin 4, M i₀ j = 0) : M.rank ≤ 3 := by
  refine Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mpr fun r c ↦ ?_
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective r.injective i₀
  exact Matrix.det_eq_zero_of_row_eq_zero a fun k ↦ by simpa [ha] using h (c k)

lemma rank_le_three_of_det_eq_zero {M : Matrix (Fin 4) (Fin 4) ℂ} (hdet : M.det = 0) :
    M.rank ≤ 3 := by
  have hle : M.rank ≤ 4 := by simpa using M.rank_le_card_width
  have hne : M.rank ≠ 4 := fun h ↦ by
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv0 ((M.rank_eq_card_iff_mulVec_injective.mp (by simpa using h)) (by simpa using hv))
  omega

lemma one_le_rank_of_ne_zero {M : Matrix (Fin 4) (Fin 4) ℂ} (i j : Fin 4) (h : M i j ≠ 0) :
    1 ≤ M.rank := by
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨⟨fun _ ↦ i, fun _ _ _ ↦ Subsingleton.elim _ _⟩,
     ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩, ?_⟩
  rw [Matrix.det_fin_one]; exact h

lemma two_le_rank_of_minor {M : Matrix (Fin 4) (Fin 4) ℂ} (r0 r1 c0 c1 : Fin 4)
    (h : M r0 c0 * M r1 c1 - M r0 c1 * M r1 c0 ≠ 0) : 2 ≤ M.rank := by
  have hr : r0 ≠ r1 := fun hreq ↦ h (by subst hreq; ring)
  have hc : c0 ≠ c1 := fun hceq ↦ h (by subst hceq; ring)
  refine Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨⟨![r0, r1], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
     ⟨![c0, c1], fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩, ?_⟩
  rw [Matrix.det_fin_two]; exact h

lemma three_le_rank_of_minor {M : Matrix (Fin 4) (Fin 4) ℂ} (r0 r1 r2 c0 c1 c2 : Fin 4)
    (h : (M.submatrix ![r0, r1, r2] ![c0, c1, c2]).det ≠ 0) : 3 ≤ M.rank := by
  have hr : Function.Injective ![r0, r1, r2] := fun a b hab ↦ by
    by_contra hne
    exact h (Matrix.det_zero_of_row_eq hne (funext fun j ↦
      congrArg (fun idx ↦ M idx (![c0, c1, c2] j)) hab))
  have hc : Function.Injective ![c0, c1, c2] := fun a b hab ↦ by
    by_contra hne
    exact h (Matrix.det_zero_of_column_eq hne fun i ↦
      congrArg (fun idx ↦ M (![r0, r1, r2] i) idx) hab)
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨⟨![r0, r1, r2], hr⟩, ⟨![c0, c1, c2], hc⟩, h⟩

lemma rank_eq_four_of_det_ne_zero {M : Matrix (Fin 4) (Fin 4) ℂ} (hdet : M.det ≠ 0) :
    M.rank = 4 := by
  simpa using Matrix.rank_of_det_ne_zero hdet

private lemma ne_zero_of_eq {a b : ℂ} (hb : b ≠ 0) (heq : a = b) : a ≠ 0 := heq.symm ▸ hb

private lemma rank_zero_of_all_zero {M : Matrix (Fin 4) (Fin 4) ℂ}
    (h : ∀ i j : Fin 4, M i j = 0) : M.rank = 0 := by
  have h0 : M = 0 := Matrix.ext h
  rw [h0, Matrix.rank_zero]

private lemma rank_one_of_single_entry {M : Matrix (Fin 4) (Fin 4) ℂ} (u v : Fin 4 → ℂ)
    (h : ∀ i j : Fin 4, M i j = u i * v j) (i₀ j₀ : Fin 4) (hne : M i₀ j₀ ≠ 0) :
    M.rank = 1 :=
  le_antisymm (rank_le_one_of_eq_outer u v h) (one_le_rank_of_ne_zero i₀ j₀ hne)

private lemma rank_two_of_outer_minor {M : Matrix (Fin 4) (Fin 4) ℂ} (u₁ u₂ v₁ v₂ : Fin 4 → ℂ)
    (h : ∀ i j : Fin 4, M i j = u₁ i * v₁ j + u₂ i * v₂ j)
    (r0 r1 c0 c1 : Fin 4) (hdet : M r0 c0 * M r1 c1 - M r0 c1 * M r1 c0 ≠ 0) :
    M.rank = 2 :=
  le_antisymm (rank_le_two_of_eq_sum_outer u₁ u₂ v₁ v₂ h) (two_le_rank_of_minor r0 r1 c0 c1 hdet)

private lemma rank_three_of_row_zero_det_eq {M : Matrix (Fin 4) (Fin 4) ℂ} (i₀ : Fin 4)
    (hrow : ∀ j : Fin 4, M i₀ j = 0) (r0 r1 r2 c0 c1 c2 : Fin 4) {d : ℂ} (hd : d ≠ 0)
    (heq : (M.submatrix ![r0, r1, r2] ![c0, c1, c2]).det = d) : M.rank = 3 :=
  le_antisymm (rank_le_three_of_row_zero i₀ hrow)
    (three_le_rank_of_minor r0 r1 r2 c0 c1 c2 (heq.symm ▸ hd))

private lemma rank_four_of_det_eq {M : Matrix (Fin 4) (Fin 4) ℂ} {d : ℂ} (hd : d ≠ 0)
    (heq : M.det = d) : M.rank = 4 :=
  rank_eq_four_of_det_ne_zero (heq.symm ▸ hd)

end RankHelpers

/-! ### Exact Ranks at $\xi = -1$ ($M^T + M$) Across All Fifteen Families -/

section PencilRanksNegOne

theorem pencilMat_rank_neg_one_h01 : (matH01ᵀ - (-1 : ℂ) • matH01).rank = 1 :=
  rank_one_of_single_entry ![2, 0, 0, 0] ![1, 0, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; norm_num) 0 0 (by norm_num)

theorem pencilMat_rank_neg_one_h02 : (matH02ᵀ - (-1 : ℂ) • matH02).rank = 1 :=
  rank_one_of_single_entry ![0, 2, 0, 0] ![0, 1, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; norm_num) 1 1 (by norm_num)

theorem pencilMat_rank_neg_one_h03_neg_one :
    ((matH03 (-1))ᵀ - (-1 : ℂ) • matH03 (-1)).rank = 0 :=
  rank_zero_of_all_zero fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

theorem pencilMat_rank_neg_one_h03_of_ne {lam : ℂ} (hlam : lam ≠ -1) :
    ((matH03 lam)ᵀ - (-1 : ℂ) • matH03 lam).rank = 2 := by
  have hne : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  refine rank_two_of_outer_minor ![1 + lam, 0, 0, 0] ![0, 1 + lam, 0, 0]
    ![0, 1, 0, 0] ![1, 0, 0, 0] (fun i j ↦ ?_) 0 1 0 1 ?_
  · fin_cases i <;> fin_cases j <;> simp; ring
  · exact ne_zero_of_eq (neg_ne_zero.mpr (mul_ne_zero hne hne)) (by (conv_lhs => simp); ring)

theorem pencilMat_rank_neg_one_h04 : (matH04ᵀ - (-1 : ℂ) • matH04).rank = 2 :=
  rank_two_of_outer_minor ![2, 0, 0, 0] ![0, 0, 2, 0] ![1, 0, 0, 0] ![0, 0, 1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num) 0 2 0 2 (by norm_num)

theorem pencilMat_rank_neg_one_h05_neg_one :
    ((matH05 (-1))ᵀ - (-1 : ℂ) • matH05 (-1)).rank = 1 :=
  rank_one_of_single_entry ![2, 0, 0, 0] ![1, 0, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; norm_num) 0 0 (by norm_num)

theorem pencilMat_rank_neg_one_h05_of_ne {lam : ℂ} (hlam : lam ≠ -1) :
    ((matH05 lam)ᵀ - (-1 : ℂ) • matH05 lam).rank = 3 := by
  have hne : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  refine rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 0 1 2
    (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) (mul_ne_zero hne hne)) ?_
  rw [Matrix.det_fin_three]; simp; ring

theorem pencilMat_rank_neg_one_h06 : (matH06ᵀ - (-1 : ℂ) • matH06).rank = 2 :=
  rank_two_of_outer_minor ![1, 0, 1, 0] ![0, 1, 0, 0] ![0, 1, 0, 0] ![1, 0, 1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 1 0 1 (by norm_num)

theorem pencilMat_rank_neg_one_h07 : (matH07ᵀ - (-1 : ℂ) • matH07).rank = 3 :=
  rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 0 1 2
    (by norm_num : (8 : ℂ) ≠ 0) (by rw [Matrix.det_fin_three]; norm_num)

theorem pencilMat_rank_neg_one_h08 : (matH08ᵀ - (-1 : ℂ) • matH08).rank = 3 :=
  rank_three_of_row_zero_det_eq 0 (fun j ↦ by fin_cases j <;> simp) 1 2 3 1 2 3
    (by norm_num : (8 : ℂ) ≠ 0) (by rw [Matrix.det_fin_three]; norm_num)

theorem pencilMat_rank_neg_one_h09_of_ne {lam : ℂ} (hlam : lam ≠ -1) :
    ((matH09 lam)ᵀ - (-1 : ℂ) • matH09 lam).rank = 4 := by
  have hne : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  refine rank_four_of_det_eq (pow_ne_zero 4 hne) ?_
  rw [det_fin_four]; simp; ring

theorem pencilMat_rank_neg_one_h10 : (matH10ᵀ - (-1 : ℂ) • matH10).rank = 3 := by
  refine le_antisymm (rank_le_three_of_det_eq_zero (by rw [det_fin_four]; norm_num)) ?_
  refine three_le_rank_of_minor 0 1 2 0 1 2 ?_
  rw [Matrix.det_fin_three]; norm_num

theorem pencilMat_rank_neg_one_h11 : (matH11ᵀ - (-1 : ℂ) • matH11).rank = 4 :=
  rank_four_of_det_eq (by norm_num : (16 : ℂ) ≠ 0) (by rw [det_fin_four]; norm_num)

theorem pencilMat_rank_neg_one_h12 : (matH12ᵀ - (-1 : ℂ) • matH12).rank = 2 :=
  rank_two_of_outer_minor ![0, 2, 0, 0] ![0, 0, 0, 2] ![0, 1, 0, 0] ![0, 0, 0, 1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num) 1 3 1 3 (by norm_num)

theorem pencilMat_rank_neg_one_h13_neg_one_neg_one :
    ((matH13 (-1) (-1))ᵀ - (-1 : ℂ) • matH13 (-1) (-1)).rank = 0 :=
  rank_zero_of_all_zero fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

theorem pencilMat_rank_neg_one_h13_left_neg_one {mu : ℂ} (hmu : mu ≠ -1) :
    ((matH13 (-1) mu)ᵀ - (-1 : ℂ) • matH13 (-1) mu).rank = 2 := by
  have hne : 1 + mu ≠ 0 := fun h ↦ hmu (by linear_combination h)
  refine rank_two_of_outer_minor ![1 + mu, 0, 0, 0] ![0, 1 + mu, 0, 0]
    ![0, 1, 0, 0] ![1, 0, 0, 0] (fun i j ↦ ?_) 0 1 0 1 ?_
  · fin_cases i <;> fin_cases j <;> simp; ring
  · exact ne_zero_of_eq (neg_ne_zero.mpr (mul_ne_zero hne hne)) (by (conv_lhs => simp); ring)

theorem pencilMat_rank_neg_one_h13_right_neg_one {lam : ℂ} (hlam : lam ≠ -1) :
    ((matH13 lam (-1))ᵀ - (-1 : ℂ) • matH13 lam (-1)).rank = 2 := by
  have hne : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  refine rank_two_of_outer_minor ![0, 0, 1 + lam, 0] ![0, 0, 0, 1 + lam]
    ![0, 0, 0, 1] ![0, 0, 1, 0] (fun i j ↦ ?_) 2 3 2 3 ?_
  · fin_cases i <;> fin_cases j <;> simp; ring
  · exact ne_zero_of_eq (neg_ne_zero.mpr (mul_ne_zero hne hne)) (by (conv_lhs => simp); ring)

theorem pencilMat_rank_neg_one_h13_of_ne {lam mu : ℂ} (hlam : lam ≠ -1) (hmu : mu ≠ -1) :
    ((matH13 lam mu)ᵀ - (-1 : ℂ) • matH13 lam mu).rank = 4 := by
  have h1 : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  have h2 : 1 + mu ≠ 0 := fun h ↦ hmu (by linear_combination h)
  refine rank_four_of_det_eq (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)) ?_
  rw [det_fin_four]; simp; ring

theorem pencilMat_rank_neg_one_h13_le_two {lam : ℂ} :
    ((matH13 lam (-1))ᵀ - (-1 : ℂ) • matH13 lam (-1)).rank ≤ 2 := by
  by_cases h : lam = -1
  · subst h; rw [pencilMat_rank_neg_one_h13_neg_one_neg_one]; exact Nat.zero_le 2
  · rw [pencilMat_rank_neg_one_h13_right_neg_one h]

theorem pencilMat_rank_neg_one_h14_neg_one :
    ((matH14 (-1))ᵀ - (-1 : ℂ) • matH14 (-1)).rank = 1 :=
  rank_one_of_single_entry ![0, 0, 0, 2] ![0, 0, 0, 1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; norm_num) 3 3 (by norm_num)

theorem pencilMat_rank_neg_one_h14_of_ne {lam : ℂ} (hlam : lam ≠ -1) :
    ((matH14 lam)ᵀ - (-1 : ℂ) • matH14 lam).rank = 3 := by
  have hne : 1 + lam ≠ 0 := fun h ↦ hlam (by linear_combination h)
  refine rank_three_of_row_zero_det_eq 2 (fun j ↦ by fin_cases j <;> simp) 0 1 3 0 1 3
    (mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) (pow_ne_zero 2 hne)) ?_
  rw [Matrix.det_fin_three]; simp; ring

theorem pencilMat_rank_neg_one_h15 : (matH15ᵀ - (-1 : ℂ) • matH15).rank = 4 :=
  rank_four_of_det_eq (by norm_num : (1 : ℂ) ≠ 0) (by rw [det_fin_four]; norm_num)

end PencilRanksNegOne

/-! ### Exact Ranks at $\xi = 1$ ($M^T - M$) Across All Fifteen Families -/

section PencilRanksOne

theorem pencilMat_rank_one_h01 : (matH01ᵀ - (1 : ℂ) • matH01).rank = 0 :=
  rank_zero_of_all_zero fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

theorem pencilMat_rank_one_h02 : (matH02ᵀ - (1 : ℂ) • matH02).rank = 2 :=
  rank_two_of_outer_minor ![0, -2, 0, 0] ![2, 0, 0, 0] ![1, 0, 0, 0] ![0, 1, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num) 0 1 0 1 (by norm_num)

theorem pencilMat_rank_one_h03_one : ((matH03 1)ᵀ - (1 : ℂ) • matH03 1).rank = 0 :=
  rank_zero_of_all_zero fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

theorem pencilMat_rank_one_h03_of_ne {lam : ℂ} (hlam : lam ≠ 1) :
    ((matH03 lam)ᵀ - (1 : ℂ) • matH03 lam).rank = 2 := by
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  refine rank_two_of_outer_minor ![lam - 1, 0, 0, 0] ![0, 1 - lam, 0, 0]
    ![0, 1, 0, 0] ![1, 0, 0, 0] (fun i j ↦ ?_) 0 1 0 1 ?_
  · fin_cases i <;> fin_cases j <;> simp
  · exact ne_zero_of_eq (mul_ne_zero hne hne) (by simp; ring)

theorem pencilMat_rank_one_h04 : (matH04ᵀ - (1 : ℂ) • matH04).rank = 2 :=
  rank_two_of_outer_minor ![0, 0, -2, 0] ![0, 2, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num) 1 2 1 2 (by norm_num)

theorem pencilMat_rank_one_h05_one : ((matH05 1)ᵀ - (1 : ℂ) • matH05 1).rank = 0 :=
  rank_zero_of_all_zero fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

theorem pencilMat_rank_one_h05_of_ne {lam : ℂ} (hlam : lam ≠ 1) :
    ((matH05 lam)ᵀ - (1 : ℂ) • matH05 lam).rank = 2 := by
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  refine rank_two_of_outer_minor ![0, lam - 1, 0, 0] ![0, 0, 1 - lam, 0]
    ![0, 0, 1, 0] ![0, 1, 0, 0] (fun i j ↦ ?_) 1 2 1 2 ?_
  · fin_cases i <;> fin_cases j <;> simp
  · exact ne_zero_of_eq (mul_ne_zero hne hne) (by simp; ring)

theorem pencilMat_rank_one_h06 : (matH06ᵀ - (1 : ℂ) • matH06).rank = 2 :=
  rank_two_of_outer_minor ![-1, 0, 1, 0] ![0, 1, 0, 0] ![0, 1, 0, 0] ![1, 0, -1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 1 0 1 (by norm_num)

theorem pencilMat_rank_one_h07 : (matH07ᵀ - (1 : ℂ) • matH07).rank = 2 :=
  rank_two_of_outer_minor ![0, 2, 0, 0] ![0, 0, -2, 0] ![0, 0, 1, 0] ![0, 1, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num) 1 2 1 2 (by norm_num)

theorem pencilMat_rank_one_h08 : (matH08ᵀ - (1 : ℂ) • matH08).rank = 4 :=
  rank_four_of_det_eq (by norm_num : (16 : ℂ) ≠ 0) (by rw [det_fin_four]; norm_num)

theorem pencilMat_rank_one_h09_one : ((matH09 1)ᵀ - (1 : ℂ) • matH09 1).rank = 2 :=
  rank_two_of_outer_minor ![0, 1, 0, 0] ![0, 0, -1, 0] ![0, 0, 1, 0] ![0, 1, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 1 2 1 2 (by norm_num)

theorem pencilMat_rank_one_h09_of_ne {lam : ℂ} (hlam : lam ≠ 1) :
    ((matH09 lam)ᵀ - (1 : ℂ) • matH09 lam).rank = 4 := by
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  refine rank_four_of_det_eq (pow_ne_zero 4 hne) ?_
  rw [det_fin_four]; simp; ring

theorem pencilMat_rank_one_h10 : (matH10ᵀ - (1 : ℂ) • matH10).rank = 2 :=
  rank_two_of_outer_minor ![0, -1, 0, 1] ![0, 0, 1, 0] ![0, 0, 1, 0] ![0, 1, 0, -1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 1 2 1 2 (by norm_num)

theorem pencilMat_rank_one_h11 : (matH11ᵀ - (1 : ℂ) • matH11).rank = 2 :=
  rank_two_of_outer_minor ![0, 0, 2, 0] ![0, 0, 0, -2] ![0, 0, 0, 1] ![0, 0, 1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num) 2 3 2 3 (by norm_num)

theorem pencilMat_rank_one_h12 : (matH12ᵀ - (1 : ℂ) • matH12).rank = 4 :=
  rank_four_of_det_eq (by norm_num : (16 : ℂ) ≠ 0) (by rw [det_fin_four]; norm_num)

theorem pencilMat_rank_one_h13_one_one : ((matH13 1 1)ᵀ - (1 : ℂ) • matH13 1 1).rank = 0 :=
  rank_zero_of_all_zero fun i j ↦ by fin_cases i <;> fin_cases j <;> simp

theorem pencilMat_rank_one_h13_left_one {mu : ℂ} (hmu : mu ≠ 1) :
    ((matH13 1 mu)ᵀ - (1 : ℂ) • matH13 1 mu).rank = 2 := by
  have hne : mu - 1 ≠ 0 := sub_ne_zero.mpr hmu
  refine rank_two_of_outer_minor ![mu - 1, 0, 0, 0] ![0, 1 - mu, 0, 0]
    ![0, 1, 0, 0] ![1, 0, 0, 0] (fun i j ↦ ?_) 0 1 0 1 ?_
  · fin_cases i <;> fin_cases j <;> simp
  · exact ne_zero_of_eq (mul_ne_zero hne hne) (by simp; ring)

theorem pencilMat_rank_one_h13_right_one {lam : ℂ} (hlam : lam ≠ 1) :
    ((matH13 lam 1)ᵀ - (1 : ℂ) • matH13 lam 1).rank = 2 := by
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  refine rank_two_of_outer_minor ![0, 0, lam - 1, 0] ![0, 0, 0, 1 - lam]
    ![0, 0, 0, 1] ![0, 0, 1, 0] (fun i j ↦ ?_) 2 3 2 3 ?_
  · fin_cases i <;> fin_cases j <;> simp
  · exact ne_zero_of_eq (mul_ne_zero hne hne) (by simp; ring)

theorem pencilMat_rank_one_h13_of_ne {lam mu : ℂ} (hlam : lam ≠ 1) (hmu : mu ≠ 1) :
    ((matH13 lam mu)ᵀ - (1 : ℂ) • matH13 lam mu).rank = 4 := by
  have h1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have h2 : mu - 1 ≠ 0 := sub_ne_zero.mpr hmu
  refine rank_four_of_det_eq (mul_ne_zero (pow_ne_zero 2 h1) (pow_ne_zero 2 h2)) ?_
  rw [det_fin_four]; simp; ring

theorem pencilMat_rank_one_h14_one : ((matH14 1)ᵀ - (1 : ℂ) • matH14 1).rank = 2 :=
  rank_two_of_outer_minor ![0, 0, 2, 0] ![0, 0, 0, -2] ![0, 0, 0, 1] ![0, 0, 1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp <;> norm_num) 2 3 2 3 (by norm_num)

theorem pencilMat_rank_one_h14_of_ne {lam : ℂ} (hlam : lam ≠ 1) :
    ((matH14 lam)ᵀ - (1 : ℂ) • matH14 lam).rank = 4 := by
  have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  refine rank_four_of_det_eq (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) (pow_ne_zero 2 hne)) ?_
  rw [det_fin_four]; simp; ring

theorem pencilMat_rank_one_h15 : (matH15ᵀ - (1 : ℂ) • matH15).rank = 4 :=
  rank_four_of_det_eq (by norm_num : (1 : ℂ) ≠ 0) (by rw [det_fin_four]; norm_num)

end PencilRanksOne

/-! ### Exact Matrix Ranks ($\xi = 0$) Across All Fifteen Families -/

section MatrixRanksZero

theorem rank_matH01 : matH01.rank = 1 :=
  rank_one_of_single_entry ![1, 0, 0, 0] ![1, 0, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 0 (by simp)

theorem rank_matH02 : matH02.rank = 2 :=
  rank_two_of_outer_minor ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, -1, 0, 0] ![1, 1, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 1 0 1 (by norm_num)

theorem rank_matH03_zero : (matH03 0).rank = 1 :=
  rank_one_of_single_entry ![1, 0, 0, 0] ![0, 1, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 1 (by simp)

theorem rank_matH03_of_ne {lam : ℂ} (hlam : lam ≠ 0) : (matH03 lam).rank = 2 :=
  rank_two_of_outer_minor ![1, 0, 0, 0] ![0, lam, 0, 0] ![0, 1, 0, 0] ![1, 0, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 1 0 1
    (ne_zero_of_eq (neg_ne_zero.mpr hlam) (by simp))

theorem rank_matH04 : matH04.rank = 3 :=
  rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 0 1 2
    (by norm_num : (1 : ℂ) ≠ 0) (by rw [Matrix.det_fin_three]; norm_num)

theorem rank_matH05_zero : (matH05 0).rank = 2 :=
  rank_two_of_outer_minor ![1, 0, 0, 0] ![0, 1, 0, 0] ![1, 0, 0, 0] ![0, 0, 1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 1 0 2 (by norm_num)

theorem rank_matH05_of_ne {lam : ℂ} (hlam : lam ≠ 0) : (matH05 lam).rank = 3 :=
  rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 0 1 2
    (neg_ne_zero.mpr hlam) (by rw [Matrix.det_fin_three]; simp)

theorem rank_matH06 : matH06.rank = 2 :=
  rank_two_of_outer_minor ![1, 0, 0, 0] ![0, 1, 0, 0] ![0, 1, 0, 0] ![0, 0, 1, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 1 1 2 (by norm_num)

theorem rank_matH07 : matH07.rank = 3 :=
  rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 0 1 2
    (by norm_num : (1 : ℂ) ≠ 0) (by rw [Matrix.det_fin_three]; norm_num)

theorem rank_matH08 : matH08.rank = 4 :=
  rank_four_of_det_eq (by norm_num : (1 : ℂ) ≠ 0) (by rw [det_fin_four]; norm_num)

theorem rank_matH09_zero : (matH09 0).rank = 3 :=
  rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 1 2 3
    (by norm_num : (1 : ℂ) ≠ 0) (by rw [Matrix.det_fin_three]; norm_num)

theorem rank_matH09_of_ne {lam : ℂ} (hlam : lam ≠ 0) : (matH09 lam).rank = 4 :=
  rank_four_of_det_eq (pow_ne_zero 2 hlam) (by rw [det_fin_four]; simp; ring)

theorem rank_matH10 : matH10.rank = 3 :=
  rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 0 2 3
    (by norm_num : (1 : ℂ) ≠ 0) (by rw [Matrix.det_fin_three]; norm_num)

theorem rank_matH11 : matH11.rank = 4 :=
  rank_four_of_det_eq (by norm_num : (1 : ℂ) ≠ 0) (by rw [det_fin_four]; norm_num)

theorem rank_matH12 : matH12.rank = 4 :=
  rank_four_of_det_eq (by norm_num : (1 : ℂ) ≠ 0) (by rw [det_fin_four]; norm_num)

theorem rank_matH13_zero_zero : (matH13 0 0).rank = 2 :=
  rank_two_of_outer_minor ![1, 0, 0, 0] ![0, 0, 1, 0] ![0, 1, 0, 0] ![0, 0, 0, 1]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 0 2 1 3 (by norm_num)

theorem rank_matH13_zero_right {lam : ℂ} (hlam : lam ≠ 0) : (matH13 lam 0).rank = 3 :=
  rank_three_of_row_zero_det_eq 1 (fun j ↦ by fin_cases j <;> simp) 0 2 3 1 2 3
    (neg_ne_zero.mpr hlam) (by rw [Matrix.det_fin_three]; simp)

theorem rank_matH13_zero_left {mu : ℂ} (hmu : mu ≠ 0) : (matH13 0 mu).rank = 3 :=
  rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 0 1 3
    (neg_ne_zero.mpr hmu) (by rw [Matrix.det_fin_three]; simp)

theorem rank_matH13_of_ne {lam mu : ℂ} (hlam : lam ≠ 0) (hmu : mu ≠ 0) :
    (matH13 lam mu).rank = 4 :=
  rank_four_of_det_eq (mul_ne_zero hlam hmu) (by rw [det_fin_four]; simp; ring)

theorem rank_matH14_zero : (matH14 0).rank = 3 :=
  rank_three_of_row_zero_det_eq 1 (fun j ↦ by fin_cases j <;> simp) 0 2 3 1 2 3
    (by norm_num : (1 : ℂ) ≠ 0) (by rw [Matrix.det_fin_three]; norm_num)

theorem rank_matH14_of_ne {lam : ℂ} (hlam : lam ≠ 0) : (matH14 lam).rank = 4 :=
  rank_four_of_det_eq (neg_ne_zero.mpr hlam) (by rw [det_fin_four]; simp)

theorem rank_matH15 : matH15.rank = 3 :=
  rank_three_of_row_zero_det_eq 3 (fun j ↦ by fin_cases j <;> simp) 0 1 2 1 2 3
    (by norm_num : (1 : ℂ) ≠ 0) (by rw [Matrix.det_fin_three]; norm_num)

end MatrixRanksZero

/-! ### Uniform Model Rank Formulas for `Heisenberg5Model` -/

section ModelRankSummaries

namespace Heisenberg5Model

/-- Closed-form symmetric-part rank $\mathrm{rank}(M^T + M)$ for each model in
`Heisenberg5Model`. -/
noncomputable def expectedRankNegOne : Heisenberg5Model → ℕ
  | .h01 | .h02 => 1
  | .h03 lam => if lam = -1 then 0 else 2
  | .h04 | .h06 | .h12 => 2
  | .h05 lam => if lam = -1 then 1 else 3
  | .h07 | .h08 | .h10 => 3
  | .h09 lam => if lam = -1 then 2 else 4
  | .h11 | .h15 => 4
  | .h13 lam mu => (if lam = -1 then 0 else 2) + (if mu = -1 then 0 else 2)
  | .h14 lam => if lam = -1 then 1 else 3

/-- Closed-form skew-part rank $\mathrm{rank}(M^T - M)$ for each model in `Heisenberg5Model`. -/
noncomputable def expectedRankOne : Heisenberg5Model → ℕ
  | .h01 => 0
  | .h02 | .h04 | .h06 | .h07 | .h10 | .h11 => 2
  | .h03 lam | .h05 lam => if lam = 1 then 0 else 2
  | .h08 | .h12 | .h15 => 4
  | .h09 lam | .h14 lam => if lam = 1 then 2 else 4
  | .h13 lam mu => (if lam = 1 then 0 else 2) + (if mu = 1 then 0 else 2)

/-- Closed-form matrix rank $\mathrm{rank}(M)$ for each model in `Heisenberg5Model`. -/
noncomputable def expectedMatrixRank : Heisenberg5Model → ℕ
  | .h01 => 1
  | .h02 | .h06 => 2
  | .h03 lam => if lam = 0 then 1 else 2
  | .h04 | .h07 | .h10 | .h15 => 3
  | .h05 lam => if lam = 0 then 2 else 3
  | .h08 | .h11 | .h12 => 4
  | .h09 lam | .h14 lam => if lam = 0 then 3 else 4
  | .h13 lam mu => (if lam = 0 then 1 else 2) + (if mu = 0 then 1 else 2)

end Heisenberg5Model

private lemma pencilMat_rank_neg_one_h09_neg_one :
    ((matH09 (-1))ᵀ - (-1 : ℂ) • matH09 (-1)).rank = 2 :=
  rank_two_of_outer_minor ![0, 1, 0, 0] ![0, 0, 1, 0] ![0, 0, 1, 0] ![0, 1, 0, 0]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp) 1 2 1 2 (by norm_num)

/-- Uniform symmetric-part rank formula $\mathrm{rank}(M^T + M)$ across all models in
`Heisenberg5Model`. -/
theorem pencilMat_rank_neg_one_model (m : Heisenberg5Model) :
    (m.toMatrixᵀ - (-1 : ℂ) • m.toMatrix).rank = m.expectedRankNegOne := by
  cases m with
  | h01 => exact pencilMat_rank_neg_one_h01
  | h02 => exact pencilMat_rank_neg_one_h02
  | h03 lam =>
    dsimp [Heisenberg5Model.expectedRankNegOne]; split_ifs with h
    · subst h; exact pencilMat_rank_neg_one_h03_neg_one
    · exact pencilMat_rank_neg_one_h03_of_ne h
  | h04 => exact pencilMat_rank_neg_one_h04
  | h05 lam =>
    dsimp [Heisenberg5Model.expectedRankNegOne]; split_ifs with h
    · subst h; exact pencilMat_rank_neg_one_h05_neg_one
    · exact pencilMat_rank_neg_one_h05_of_ne h
  | h06 => exact pencilMat_rank_neg_one_h06
  | h07 => exact pencilMat_rank_neg_one_h07
  | h08 => exact pencilMat_rank_neg_one_h08
  | h09 lam =>
    dsimp [Heisenberg5Model.expectedRankNegOne]; split_ifs with h
    · subst h; exact pencilMat_rank_neg_one_h09_neg_one
    · exact pencilMat_rank_neg_one_h09_of_ne h
  | h10 => exact pencilMat_rank_neg_one_h10
  | h11 => exact pencilMat_rank_neg_one_h11
  | h12 => exact pencilMat_rank_neg_one_h12
  | h13 lam mu =>
    dsimp [Heisenberg5Model.expectedRankNegOne]
    by_cases hl : lam = -1 <;> by_cases hm : mu = -1
    · subst hl hm; simp only [eq_self, ↓reduceIte, add_zero]
      exact pencilMat_rank_neg_one_h13_neg_one_neg_one
    · subst hl; simp only [eq_self, ↓reduceIte, hm, zero_add]
      exact pencilMat_rank_neg_one_h13_left_neg_one hm
    · subst hm; simp only [eq_self, ↓reduceIte, hl, add_zero]
      exact pencilMat_rank_neg_one_h13_right_neg_one hl
    · simp only [↓reduceIte, hl, hm]
      exact pencilMat_rank_neg_one_h13_of_ne hl hm
  | h14 lam =>
    dsimp [Heisenberg5Model.expectedRankNegOne]; split_ifs with h
    · subst h; exact pencilMat_rank_neg_one_h14_neg_one
    · exact pencilMat_rank_neg_one_h14_of_ne h
  | h15 => exact pencilMat_rank_neg_one_h15

/-- Uniform skew-part rank formula $\mathrm{rank}(M^T - M)$ across all models in
`Heisenberg5Model`. -/
theorem pencilMat_rank_one_model (m : Heisenberg5Model) :
    (m.toMatrixᵀ - (1 : ℂ) • m.toMatrix).rank = m.expectedRankOne := by
  cases m with
  | h01 => exact pencilMat_rank_one_h01
  | h02 => exact pencilMat_rank_one_h02
  | h03 lam =>
    dsimp [Heisenberg5Model.expectedRankOne]; split_ifs with h
    · subst h; exact pencilMat_rank_one_h03_one
    · exact pencilMat_rank_one_h03_of_ne h
  | h04 => exact pencilMat_rank_one_h04
  | h05 lam =>
    dsimp [Heisenberg5Model.expectedRankOne]; split_ifs with h
    · subst h; exact pencilMat_rank_one_h05_one
    · exact pencilMat_rank_one_h05_of_ne h
  | h06 => exact pencilMat_rank_one_h06
  | h07 => exact pencilMat_rank_one_h07
  | h08 => exact pencilMat_rank_one_h08
  | h09 lam =>
    dsimp [Heisenberg5Model.expectedRankOne]; split_ifs with h
    · subst h; exact pencilMat_rank_one_h09_one
    · exact pencilMat_rank_one_h09_of_ne h
  | h10 => exact pencilMat_rank_one_h10
  | h11 => exact pencilMat_rank_one_h11
  | h12 => exact pencilMat_rank_one_h12
  | h13 lam mu =>
    dsimp [Heisenberg5Model.expectedRankOne]
    by_cases hl : lam = 1 <;> by_cases hm : mu = 1
    · subst hl hm; simp only [eq_self, ↓reduceIte, add_zero]
      exact pencilMat_rank_one_h13_one_one
    · subst hl; simp only [eq_self, ↓reduceIte, hm, zero_add]
      exact pencilMat_rank_one_h13_left_one hm
    · subst hm; simp only [eq_self, ↓reduceIte, hl, add_zero]
      exact pencilMat_rank_one_h13_right_one hl
    · simp only [↓reduceIte, hl, hm]
      exact pencilMat_rank_one_h13_of_ne hl hm
  | h14 lam =>
    dsimp [Heisenberg5Model.expectedRankOne]; split_ifs with h
    · subst h; exact pencilMat_rank_one_h14_one
    · exact pencilMat_rank_one_h14_of_ne h
  | h15 => exact pencilMat_rank_one_h15

/-- Uniform matrix rank formula ($\xi = 0$) across all models in `Heisenberg5Model`. -/
theorem rank_toMatrix_model (m : Heisenberg5Model) :
    m.toMatrix.rank = m.expectedMatrixRank := by
  cases m with
  | h01 => exact rank_matH01
  | h02 => exact rank_matH02
  | h03 lam =>
    dsimp [Heisenberg5Model.expectedMatrixRank]; split_ifs with h
    · subst h; exact rank_matH03_zero
    · exact rank_matH03_of_ne h
  | h04 => exact rank_matH04
  | h05 lam =>
    dsimp [Heisenberg5Model.expectedMatrixRank]; split_ifs with h
    · subst h; exact rank_matH05_zero
    · exact rank_matH05_of_ne h
  | h06 => exact rank_matH06
  | h07 => exact rank_matH07
  | h08 => exact rank_matH08
  | h09 lam =>
    dsimp [Heisenberg5Model.expectedMatrixRank]; split_ifs with h
    · subst h; exact rank_matH09_zero
    · exact rank_matH09_of_ne h
  | h10 => exact rank_matH10
  | h11 => exact rank_matH11
  | h12 => exact rank_matH12
  | h13 lam mu =>
    dsimp [Heisenberg5Model.expectedMatrixRank]
    by_cases hl : lam = 0 <;> by_cases hm : mu = 0
    · subst hl hm; simp only [eq_self, ↓reduceIte]; exact rank_matH13_zero_zero
    · subst hl; simp only [eq_self, ↓reduceIte, hm]; exact rank_matH13_zero_left hm
    · subst hm; simp only [eq_self, ↓reduceIte, hl]; exact rank_matH13_zero_right hl
    · simp only [↓reduceIte, hl, hm]; exact rank_matH13_of_ne hl hm
  | h14 lam =>
    dsimp [Heisenberg5Model.expectedMatrixRank]; split_ifs with h
    · subst h; exact rank_matH14_zero
    · exact rank_matH14_of_ne h
  | h15 => exact rank_matH15

end ModelRankSummaries

/-! ### Parameter-Dependent Pencil Ranks for $\xi$-Twisted Center Obstructions -/

section GeneralPencilRanks

theorem pencilMat_rank_matH02_of_ne {ξ : ℂ} (hξ : ξ ≠ -1) :
    (matH02ᵀ - ξ • matH02).rank = 2 := by
  have hne : 1 + ξ ≠ 0 := fun h ↦ hξ (by linear_combination h)
  refine rank_two_of_outer_minor ![1, 0, 0, 0] ![0, 1, 0, 0]
    ![0, 1 + ξ, 0, 0] ![-1 - ξ, 1 - ξ, 0, 0] (fun i j ↦ ?_) 0 1 0 1 ?_
  · fin_cases i <;> fin_cases j <;> simp
  · exact ne_zero_of_eq (mul_ne_zero hne hne) (by (conv_lhs => simp); ring)

theorem pencilMat_rank_matH03_self_le (lam : ℂ) :
    ((matH03 lam)ᵀ - lam • matH03 lam).rank ≤ 1 := by
  refine rank_le_one_of_eq_outer ![0, 1 - lam ^ 2, 0, 0] ![1, 0, 0, 0] fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp; ring

theorem two_le_pencilMat_rank_matH03 {lam ξ : ℂ} (h1 : 1 - lam * ξ ≠ 0) (hne : lam ≠ ξ) :
    2 ≤ ((matH03 lam)ᵀ - ξ • matH03 lam).rank := by
  have h2 : lam - ξ ≠ 0 := sub_ne_zero.mpr hne
  exact two_le_rank_of_minor 0 1 0 1
    (ne_zero_of_eq (neg_ne_zero.mpr (mul_ne_zero h2 h1)) (by (conv_lhs => simp); ring))

theorem two_le_pencilMat_rank_matH03_neg_one {ξ : ℂ} (hξ : ξ ≠ -1) :
    2 ≤ ((matH03 (-1))ᵀ - ξ • matH03 (-1)).rank := by
  have hne : 1 + ξ ≠ 0 := fun h ↦ hξ (by linear_combination h)
  exact two_le_pencilMat_rank_matH03
    (ne_zero_of_eq hne (by ring)) (fun h ↦ hξ h.symm)

theorem three_le_pencilMat_rank_matH04 {ξ : ℂ} (hone : ξ ≠ 1) (hneg : ξ ≠ -1) :
    3 ≤ (matH04ᵀ - ξ • matH04).rank := by
  have h1 : 1 - ξ ≠ 0 := sub_ne_zero.mpr hone.symm
  have h2 : 1 + ξ ≠ 0 := fun h ↦ hneg (by linear_combination h)
  refine three_le_rank_of_minor 0 1 2 0 1 2
    (ne_zero_of_eq (mul_ne_zero h1 (pow_ne_zero 2 h2)) ?_)
  rw [Matrix.det_fin_three]; simp; ring

theorem pencilMat_rank_matH05_self_le (lam : ℂ) :
    ((matH05 lam)ᵀ - lam • matH05 lam).rank ≤ 2 := by
  refine rank_le_two_of_eq_sum_outer ![1 - lam, 0, 0, 0] ![0, 0, 1 - lam ^ 2, 0]
    ![1, 0, 0, 0] ![0, 1, 0, 0] fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp; ring

theorem three_le_pencilMat_rank_matH05 {lam ξ : ℂ} (hone : ξ ≠ 1) (hne : lam ≠ ξ)
    (h1 : 1 - lam * ξ ≠ 0) : 3 ≤ ((matH05 lam)ᵀ - ξ • matH05 lam).rank := by
  have h1ξ : 1 - ξ ≠ 0 := sub_ne_zero.mpr hone.symm
  have hlam : lam - ξ ≠ 0 := sub_ne_zero.mpr hne
  refine three_le_rank_of_minor 0 1 2 0 1 2
    (ne_zero_of_eq (neg_ne_zero.mpr (mul_ne_zero h1ξ (mul_ne_zero hlam h1))) ?_)
  rw [Matrix.det_fin_three]; simp; ring

theorem three_le_pencilMat_rank_matH07 {ξ : ℂ} (hone : ξ ≠ 1) :
    3 ≤ (matH07ᵀ - ξ • matH07).rank := by
  have h1 : 1 - ξ ≠ 0 := sub_ne_zero.mpr hone.symm
  refine three_le_rank_of_minor 0 1 2 0 1 2 (ne_zero_of_eq (pow_ne_zero 3 h1) ?_)
  rw [Matrix.det_fin_three]; simp; ring

theorem pencilMat_rank_matH09_self_le (lam : ℂ) :
    ((matH09 lam)ᵀ - lam • matH09 lam).rank ≤ 3 :=
  rank_le_three_of_row_zero 0 fun j ↦ by fin_cases j <;> simp

theorem pencilMat_rank_matH09_one {ξ : ℂ} (hone : ξ ≠ 1) :
    ((matH09 1)ᵀ - ξ • matH09 1).rank = 4 := by
  have hne : 1 - ξ ≠ 0 := sub_ne_zero.mpr hone.symm
  refine rank_four_of_det_eq (pow_ne_zero 4 hne) ?_
  rw [det_fin_four]; simp; ring

theorem pencilMat_rank_matH13_diag_self_le (lam : ℂ) :
    ((matH13 lam lam)ᵀ - lam • matH13 lam lam).rank ≤ 2 := by
  refine rank_le_two_of_eq_sum_outer ![0, 1 - lam ^ 2, 0, 0] ![0, 0, 0, 1 - lam ^ 2]
    ![1, 0, 0, 0] ![0, 0, 1, 0] fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem pencilMat_rank_matH13_left_self_le (lam mu : ℂ) :
    ((matH13 lam mu)ᵀ - lam • matH13 lam mu).rank ≤ 3 :=
  rank_le_three_of_row_zero 2 fun j ↦ by fin_cases j <;> simp

theorem pencilMat_rank_matH13_one_one {ξ : ℂ} (hone : ξ ≠ 1) :
    ((matH13 1 1)ᵀ - ξ • matH13 1 1).rank = 4 := by
  have hne : 1 - ξ ≠ 0 := sub_ne_zero.mpr hone.symm
  refine rank_four_of_det_eq (pow_ne_zero 4 hne) ?_
  rw [det_fin_four]; simp; ring

theorem pencilMat_rank_matH13_neg_one_neg_one {ξ : ℂ} (hneg : ξ ≠ -1) :
    ((matH13 (-1) (-1))ᵀ - ξ • matH13 (-1) (-1)).rank = 4 := by
  have hne : 1 + ξ ≠ 0 := fun h ↦ hneg (by linear_combination h)
  refine rank_four_of_det_eq (pow_ne_zero 4 hne) ?_
  rw [det_fin_four]; simp; ring

theorem pencilMat_rank_matH14_self_le (lam : ℂ) :
    ((matH14 lam)ᵀ - lam • matH14 lam).rank ≤ 3 :=
  rank_le_three_of_row_zero 0 fun j ↦ by fin_cases j <;> simp

theorem pencilMat_rank_matH14_neg_one {ξ : ℂ} (hneg : ξ ≠ -1) :
    ((matH14 (-1))ᵀ - ξ • matH14 (-1)).rank = 4 := by
  have hne : 1 + ξ ≠ 0 := fun h ↦ hneg (by linear_combination h)
  refine rank_four_of_det_eq (pow_ne_zero 4 hne) ?_
  rw [det_fin_four]; simp; ring

end GeneralPencilRanks

end Papers.arxiv_2406_07557
