module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregor Dolinar, Dijana Ilišević, Bojan
   Kuzma, Janko Marovt, "Bi-monotone maps on the set of all variance-covariance matrices with
   respect to minus partial order", arXiv:2402.13083 (v1), https://arxiv.org/abs/2402.13083,
   DOI: https://doi.org/10.1016/j.laa.2024.10.025. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2402_13083.Defs

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.LinearAlgebra.Projectivization.FundamentalTheorem
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Congruence, Prefix Projectors, and Projector Reduction (`arXiv:2402.13083v1`, Section 4a)

This module formalizes the first half of Section 4 (lines 1102–1272) of Gregor Dolinar, Dijana
Ilišević, Bojan Kuzma, and Janko Marovt, *"Bi-monotone maps on the set of all variance-covariance
matrices with respect to minus partial order"* (`arXiv:2402.13083v1`,
`MPO-PSD1.tex`), proved under standard Lean axioms: equivalence
invariance of Hartwig's minus partial order, matrix congruence and `⋆`-congruence, prefix
projectors `E_k` and real positive semidefinite Sylvester congruence, minus bi-monotone maps on the
positive semidefinite cone, Steps 1–5 of the main preserver reduction via Mackey's subspace lattice
theorem, and the extremal-ordered singular value decomposition opening Step 6.

## Main declarations

* `Papers.arxiv_2402_13083.minusLE_iff_forall_isUnit_mul_mul`,
  `Papers.arxiv_2402_13083.minusLE_iff_range_eq_sup_and_isUnit_mul_mul`.
* `Papers.arxiv_2402_13083.AreCongruent`, `Papers.arxiv_2402_13083.AreCongruent.refl`,
  `Papers.arxiv_2402_13083.AreCongruent.symm`, `Papers.arxiv_2402_13083.AreCongruent.trans`,
  `Papers.arxiv_2402_13083.AreCongruent.rank_eq`,
  `Papers.arxiv_2402_13083.AreStarCongruent`, `Papers.arxiv_2402_13083.AreStarCongruent.refl`,
  `Papers.arxiv_2402_13083.AreStarCongruent.symm`,
  `Papers.arxiv_2402_13083.AreStarCongruent.trans`,
  `Papers.arxiv_2402_13083.AreStarCongruent.rank_eq`,
  `Papers.arxiv_2402_13083.areStarCongruent_iff_areCongruent`.
* `Papers.arxiv_2402_13083.prefixProj`, `Papers.arxiv_2402_13083.prefixProj_zero`,
  `Papers.arxiv_2402_13083.prefixProj_self`, `Papers.arxiv_2402_13083.isOrthProj_prefixProj`,
  `Papers.arxiv_2402_13083.posSemidef_prefixProj`, `Papers.arxiv_2402_13083.rank_prefixProj`,
  `Papers.arxiv_2402_13083.prefixProj_minusLE_of_le`,
  `Papers.arxiv_2402_13083.prefixProj_minusLT_of_lt`,
  `Papers.arxiv_2402_13083.exists_isUnit_mul_mul_transpose_eq_prefixProj`,
  `Papers.arxiv_2402_13083.areCongruent_prefixProj`.
* `Papers.arxiv_2402_13083.PosSemidefCone`, `Papers.arxiv_2402_13083.IsMinusBiMonotone`,
  `Papers.arxiv_2402_13083.posSemidefCongr`,
  `Papers.arxiv_2402_13083.bijective_posSemidefCongr`,
  `Papers.arxiv_2402_13083.surjective_posSemidefCongr`,
  `Papers.arxiv_2402_13083.isMinusBiMonotone_posSemidefCongr`,
  `Papers.arxiv_2402_13083.posSemidefCongr_add`.
* `Papers.arxiv_2402_13083.IsMinusBiMonotone.injective`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.bijective_of_surjective`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.symm`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.map_zero_of_surjective`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.rank_eq_of_surjective`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.posDef_map_one_of_surjective`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.exists_isUnit_isSymm_congr_map_one`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.isOrthProj_iff`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.submoduleOrderIso`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.map_orthProjMatrix_eq`,
  `Papers.arxiv_2402_13083.IsMinusBiMonotone.exists_isUnit_map_orthProjMatrix`.
* `Papers.arxiv_2402_13083.exists_orthogonal_mul_diagonal_mul_orthogonal_max_min`,
  `Papers.arxiv_2402_13083.exists_fin_three_nontrivial_minusBiMonotone_witness`.

## Source correspondence

* `MPO-PSD1.tex` (`arXiv:2402.13083v1`):
  - `\label{eq_minus}` (lines 1104–1110): `minusLE_iff_forall_isUnit_mul_mul`,
    `minusLE_iff_range_eq_sup_and_isUnit_mul_mul`.
  - Lines 1110–1130: `AreCongruent`, `AreCongruent.rank_eq`, `AreStarCongruent`,
    `AreStarCongruent.rank_eq`.
  - Lines 1133–1136 & 1174–1184: `prefixProj`, `rank_prefixProj`, `prefixProj_minusLT_of_lt`,
    `exists_isUnit_mul_mul_transpose_eq_prefixProj`, `areCongruent_prefixProj`.
  - Lines 1150–1202: `posSemidefCongr`, `surjective_posSemidefCongr`,
    `isMinusBiMonotone_posSemidefCongr`, `IsMinusBiMonotone.injective`,
    `IsMinusBiMonotone.bijective_of_surjective`, `IsMinusBiMonotone.symm`,
    `IsMinusBiMonotone.map_zero_of_surjective`, `IsMinusBiMonotone.rank_eq_of_surjective`.
  - Lines 1203–1263:
    `IsMinusBiMonotone.posDef_map_one_of_surjective`,
    `IsMinusBiMonotone.exists_isUnit_isSymm_congr_map_one`,
    `IsMinusBiMonotone.isOrthProj_iff`, `IsMinusBiMonotone.submoduleOrderIso`,
    `IsMinusBiMonotone.map_orthProjMatrix_eq`,
    `IsMinusBiMonotone.exists_isUnit_map_orthProjMatrix`.
  - Lines 1267–1269: `exists_orthogonal_mul_diagonal_mul_orthogonal_max_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_13083

open Matrix PaperLib.Matrix
open scoped Matrix ComplexOrder

/-! ### 1. Equivalence invariance, congruence, and `⋆`-congruence -/

section MinusEquivalenceSummary

/-- Over any ring `R₀`, `A.MinusLE B` holds if and only if `(R * A * L).MinusLE (R * B * L)` holds
for all invertible matrices `R` and `L`. -/
theorem minusLE_iff_forall_isUnit_mul_mul {m n R₀ : Type*} [Ring R₀]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {A B : Matrix m n R₀} :
    A.MinusLE B ↔
      ∀ (R : Matrix m m R₀) (L : Matrix n n R₀),
        IsUnit R → IsUnit L → (R * A * L).MinusLE (R * B * L) := by
  refine ⟨fun h R L hR hL ↦ (PaperLib.Matrix.IsUnit.minusLE_mul_mul_iff hR hL).mpr h, fun h ↦ ?_⟩
  simpa only [Matrix.one_mul, Matrix.mul_one] using h 1 1 isUnit_one isUnit_one

/-- Over a field `K`, for invertible matrices `R` and `L`, the minus partial order `A.MinusLE B`,
the internal direct-sum decomposition `range B = range A ⊔ range (B - A)`, and the transformed
order `(R * A * L).MinusLE (R * B * L)` are pairwise equivalent. -/
theorem minusLE_iff_range_eq_sup_and_isUnit_mul_mul {m n K : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A B : Matrix m n K} {R : Matrix m m K} {L : Matrix n n K}
    (hR : IsUnit R) (hL : IsUnit L) :
    (A.MinusLE B ↔
      LinearMap.range B.mulVecLin =
        LinearMap.range A.mulVecLin ⊔ LinearMap.range (B - A).mulVecLin ∧
      Disjoint (LinearMap.range A.mulVecLin) (LinearMap.range (B - A).mulVecLin)) ∧
    (A.MinusLE B ↔ (R * A * L).MinusLE (R * B * L)) :=
  ⟨minusLE_iff_range_eq_sup_and_disjoint, (PaperLib.Matrix.IsUnit.minusLE_mul_mul_iff hR hL).symm⟩

end MinusEquivalenceSummary

section Congruence

variable {n R : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- Two square matrices `A, B : Matrix n n R` over a commutative ring `R` are *congruent* if
`B = S * A * Sᵀ` for some invertible matrix `S : Matrix n n R`. -/
def AreCongruent (A B : Matrix n n R) : Prop :=
  ∃ S : Matrix n n R, IsUnit S ∧ B = S * A * Sᵀ

/-- Definitional unfolding of `AreCongruent`. -/
theorem areCongruent_def (A B : Matrix n n R) :
    AreCongruent A B ↔ ∃ S : Matrix n n R, IsUnit S ∧ B = S * A * Sᵀ :=
  Iff.rfl

/-- Characterization of `AreCongruent`. -/
@[simp, grind =]
theorem areCongruent_iff {A B : Matrix n n R} :
    AreCongruent A B ↔ ∃ S : Matrix n n R, IsUnit S ∧ B = S * A * Sᵀ :=
  Iff.rfl

/-- Reflexivity of `AreCongruent`. -/
@[refl]
theorem AreCongruent.refl (A : Matrix n n R) : AreCongruent A A :=
  ⟨1, isUnit_one, by rw [Matrix.one_mul, transpose_one, Matrix.mul_one]⟩

/-- Symmetry of `AreCongruent`. -/
theorem AreCongruent.symm {A B : Matrix n n R} (h : AreCongruent A B) : AreCongruent B A := by
  obtain ⟨S, ⟨U, rfl⟩, rfl⟩ := h
  refine ⟨↑U⁻¹, Units.isUnit U⁻¹, (?_ : _ = A).symm⟩
  calc (↑U⁻¹ : Matrix n n R) * ((U : Matrix n n R) * A * (U : Matrix n n R)ᵀ) *
        (↑U⁻¹ : Matrix n n R)ᵀ
      = ((↑U⁻¹ : Matrix n n R) * (U : Matrix n n R)) * A *
          ((↑U⁻¹ : Matrix n n R) * (U : Matrix n n R))ᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [Units.inv_mul, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Transitivity of `AreCongruent`. -/
theorem AreCongruent.trans {A B C : Matrix n n R}
    (h₁ : AreCongruent A B) (h₂ : AreCongruent B C) : AreCongruent A C := by
  obtain ⟨S₁, hS₁, rfl⟩ := h₁; obtain ⟨S₂, hS₂, rfl⟩ := h₂
  exact ⟨S₂ * S₁, hS₂.mul hS₁, by simp only [transpose_mul, Matrix.mul_assoc]⟩

/-- Congruent matrices over a commutative ring have equal rank. -/
theorem AreCongruent.rank_eq {A B : Matrix n n R} (h : AreCongruent A B) : A.rank = B.rank := by
  obtain ⟨S, hS, rfl⟩ := h
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hdetT : IsUnit Sᵀ.det := by rwa [det_transpose]
  rw [rank_mul_eq_left_of_isUnit_det Sᵀ (S * A) hdetT, rank_mul_eq_right_of_isUnit_det S A hdet]

end Congruence

section StarCongruence

variable {n R : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

/-- Two square matrices `A, B : Matrix n n R` over a commutative `⋆`-ring `R` are *`⋆`-congruent*
if `B = S * A * Sᴴ` for some invertible matrix `S : Matrix n n R`. -/
def AreStarCongruent (A B : Matrix n n R) : Prop :=
  ∃ S : Matrix n n R, IsUnit S ∧ B = S * A * Sᴴ

/-- Definitional unfolding of `AreStarCongruent`. -/
theorem areStarCongruent_def (A B : Matrix n n R) :
    AreStarCongruent A B ↔ ∃ S : Matrix n n R, IsUnit S ∧ B = S * A * Sᴴ :=
  Iff.rfl

/-- Characterization of `AreStarCongruent`. -/
@[simp, grind =]
theorem areStarCongruent_iff {A B : Matrix n n R} :
    AreStarCongruent A B ↔ ∃ S : Matrix n n R, IsUnit S ∧ B = S * A * Sᴴ :=
  Iff.rfl

/-- Reflexivity of `AreStarCongruent`. -/
@[refl]
theorem AreStarCongruent.refl (A : Matrix n n R) : AreStarCongruent A A :=
  ⟨1, isUnit_one, by rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]⟩

/-- Symmetry of `AreStarCongruent`. -/
theorem AreStarCongruent.symm {A B : Matrix n n R} (h : AreStarCongruent A B) :
    AreStarCongruent B A := by
  obtain ⟨S, ⟨U, rfl⟩, rfl⟩ := h
  refine ⟨↑U⁻¹, Units.isUnit U⁻¹, (?_ : _ = A).symm⟩
  calc (↑U⁻¹ : Matrix n n R) * ((U : Matrix n n R) * A * (U : Matrix n n R)ᴴ) *
        (↑U⁻¹ : Matrix n n R)ᴴ
      = ((↑U⁻¹ : Matrix n n R) * (U : Matrix n n R)) * A *
          ((↑U⁻¹ : Matrix n n R) * (U : Matrix n n R))ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = A := by rw [Units.inv_mul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- Transitivity of `AreStarCongruent`. -/
theorem AreStarCongruent.trans {A B C : Matrix n n R}
    (h₁ : AreStarCongruent A B) (h₂ : AreStarCongruent B C) : AreStarCongruent A C := by
  obtain ⟨S₁, hS₁, rfl⟩ := h₁; obtain ⟨S₂, hS₂, rfl⟩ := h₂
  exact ⟨S₂ * S₁, hS₂.mul hS₁, by simp only [conjTranspose_mul, Matrix.mul_assoc]⟩

/-- `⋆`-congruent matrices over a commutative `⋆`-ring have equal rank. -/
theorem AreStarCongruent.rank_eq {A B : Matrix n n R} (h : AreStarCongruent A B) :
    A.rank = B.rank := by
  obtain ⟨S, hS, rfl⟩ := h
  have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
  have hSH : IsUnit Sᴴ := by simpa only [star_eq_conjTranspose] using hS.star
  have hdetH : IsUnit Sᴴ.det := (isUnit_iff_isUnit_det Sᴴ).mp hSH
  rw [rank_mul_eq_left_of_isUnit_det Sᴴ (S * A) hdetH, rank_mul_eq_right_of_isUnit_det S A hdet]

/-- Over a commutative ring with trivial `⋆`-operation, `⋆`-congruence coincides with congruence. -/
theorem areStarCongruent_iff_areCongruent [TrivialStar R] {A B : Matrix n n R} :
    AreStarCongruent A B ↔ AreCongruent A B := by
  simp only [areStarCongruent_iff, areCongruent_iff, conjTranspose_eq_transpose_of_trivial]

end StarCongruence

/-! ### 2. Canonical prefix projectors `E_k` and PSD Sylvester congruence -/

section PermMatrixHelpers

private def permRowMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix σ id

private lemma permRowMatrix_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permRowMatrix σ * (permRowMatrix σ)ᵀ = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [permRowMatrix, Matrix.one_apply, σ.injective.eq_iff, eq_comm]
  · intro b _ hb; simp [permRowMatrix, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma transpose_mul_permRowMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permRowMatrix σ)ᵀ * permRowMatrix σ = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm i)]
  · simp [permRowMatrix, Matrix.one_apply]
  · intro b _ hb
    have hne : σ b ≠ i := fun h ↦ hb (by rw [← h, σ.symm_apply_apply])
    simp [permRowMatrix, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma permRowMatrix_mem_orthogonalGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permRowMatrix σ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (permRowMatrix_mul_transpose σ)

private lemma transpose_permRowMatrix_mem_orthogonalGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permRowMatrix σ)ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr
    (by rw [transpose_transpose]; exact transpose_mul_permRowMatrix σ)

private lemma isUnit_permRowMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsUnit (permRowMatrix σ) :=
  isUnit_iff_exists.mpr ⟨(permRowMatrix σ)ᵀ, permRowMatrix_mul_transpose σ,
    transpose_mul_permRowMatrix σ⟩

private lemma permRowMatrix_mul_diagonal_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n))
    (d : Fin n → ℝ) :
    permRowMatrix σ * Matrix.diagonal d * (permRowMatrix σ)ᵀ = Matrix.diagonal (d ∘ σ) := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
  · rw [Matrix.mul_diagonal, Matrix.transpose_apply]; by_cases hij : i = j
    · subst hij; have h1 : permRowMatrix σ i (σ i) = 1 := Matrix.one_apply_eq (σ i)
      rw [h1, Matrix.diagonal_apply_eq, one_mul, mul_one, Function.comp_apply]
    · rw [diagonal_apply_ne _ hij]
      have h0 : permRowMatrix σ i (σ j) = 0 := by simp [permRowMatrix, σ.injective.ne hij]
      rw [h0, zero_mul, zero_mul]
  · intro b _ hb; rw [Matrix.transpose_apply]
    have h0 : permRowMatrix σ j b = 0 := by simp [permRowMatrix, Ne.symm hb]
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_perm_iff_of_card_eq {α : Type*} [Fintype α] {P Q : α → Prop}
    [DecidablePred P] [DecidablePred Q]
    (hcard : Fintype.card {x // P x} = Fintype.card {x // Q x}) :
    ∃ σ : Equiv.Perm α, ∀ x : α, P x ↔ Q (σ x) := by
  have hcompl : Fintype.card {x // ¬ P x} = Fintype.card {x // ¬ Q x} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard]
  let e₁ : {x // P x} ≃ {x // Q x} := Fintype.equivOfCardEq hcard
  let e₂ : {x // ¬ P x} ≃ {x // ¬ Q x} := Fintype.equivOfCardEq hcompl
  refine ⟨(Equiv.sumCompl P).symm.trans ((e₁.sumCongr e₂).trans (Equiv.sumCompl Q)), fun x ↦ ?_⟩
  by_cases hx : P x
  · have hsymm : (Equiv.sumCompl P).symm x = Sum.inl ⟨x, hx⟩ :=
      (Equiv.sumCompl P).symm_apply_eq.mpr rfl
    simp only [Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact ⟨fun _ ↦ (e₁ ⟨x, hx⟩).2, fun _ ↦ hx⟩
  · have hsymm : (Equiv.sumCompl P).symm x = Sum.inr ⟨x, hx⟩ :=
      (Equiv.sumCompl P).symm_apply_eq.mpr rfl
    simp only [Equiv.trans_apply, hsymm, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumCompl_apply_inr]
    exact ⟨fun hP ↦ absurd hP hx, fun hQ ↦ absurd hQ (e₂ ⟨x, hx⟩).2⟩

end PermMatrixHelpers

section PrefixProj

/-- The canonical `n × n` real diagonal prefix projector `E_k = E_{11} + ⋯ + E_{kk}` with `1` in
diagonal entries `i < k` and `0` elsewhere. -/
def prefixProj (n k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < k then 1 else 0

/-- Definitional unfolding of `prefixProj`. -/
theorem prefixProj_def (n k : ℕ) :
    prefixProj n k = Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < k then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `prefixProj`. -/
@[simp, grind =]
theorem prefixProj_apply (n k : ℕ) (i j : Fin n) :
    prefixProj n k i j = if i = j then (if (i : ℕ) < k then 1 else 0) else 0 := by
  rw [prefixProj_def, Matrix.diagonal_apply]

/-- The zero-rank prefix projector `prefixProj n 0` is the zero matrix. -/
@[simp]
theorem prefixProj_zero (n : ℕ) : prefixProj n 0 = 0 := by
  simp [prefixProj_def]

/-- When `n ≤ k`, `prefixProj n k` equals the `n × n` identity matrix. -/
theorem prefixProj_eq_one_of_le {n k : ℕ} (hk : n ≤ k) : prefixProj n k = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; simp [lt_of_lt_of_le i.2 hk]
  · simp [hij]

/-- The full-rank prefix projector `prefixProj n n` is the identity matrix. -/
@[simp]
theorem prefixProj_self (n : ℕ) : prefixProj n n = 1 :=
  prefixProj_eq_one_of_le le_rfl

/-- `prefixProj n k` is symmetric. -/
theorem isSymm_prefixProj (n k : ℕ) : (prefixProj n k).IsSymm := by
  rw [IsSymm, prefixProj_def, diagonal_transpose]

/-- `prefixProj n k` is Hermitian. -/
theorem isHermitian_prefixProj (n k : ℕ) : (prefixProj n k).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_prefixProj n k)

/-- `prefixProj n k` is idempotent. -/
theorem isIdempotentElem_prefixProj (n k : ℕ) : IsIdempotentElem (prefixProj n k) := by
  change prefixProj n k * prefixProj n k = prefixProj n k
  rw [prefixProj_def, diagonal_mul_diagonal]; congr 1; funext i; split_ifs <;> ring

/-- Every prefix projector `prefixProj n k` is an orthogonal projection matrix. -/
theorem isOrthProj_prefixProj (n k : ℕ) : IsOrthProj (prefixProj n k) :=
  isOrthProj_iff.mpr ⟨isHermitian_prefixProj n k, isIdempotentElem_prefixProj n k⟩

/-- Every prefix projector `prefixProj n k` is positive semidefinite. -/
theorem posSemidef_prefixProj (n k : ℕ) : (prefixProj n k).PosSemidef :=
  (isOrthProj_prefixProj n k).posSemidef

/-- For `k ≤ n`, `prefixProj n k` has rank `k`. -/
theorem rank_prefixProj {n k : ℕ} (hk : k ≤ n) : (prefixProj n k).rank = k := by
  rw [prefixProj_def, Matrix.rank_diagonal]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ (if (i : ℕ) < k then (1 : ℝ) else 0) ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : (i : ℕ) < k <;> simp [hi]
  rw [Fintype.card_subtype, hfilt, Fin.card_filter_val_lt]; omega

/-- Monotonicity of `prefixProj` in Hartwig's minus partial order. -/
theorem prefixProj_minusLE_of_le {n j k : ℕ} (hjk : j ≤ k) :
    (prefixProj n j).MinusLE (prefixProj n k) := by
  rw [Matrix.MinusLE, minusLE_iff_mul_eq_of_isHermitian (isHermitian_prefixProj n j)
    (isIdempotentElem_prefixProj n j) (isHermitian_prefixProj n k)
    (isIdempotentElem_prefixProj n k), prefixProj_def, prefixProj_def, diagonal_mul_diagonal]
  congr 1; funext i
  by_cases hij : (i : ℕ) < j
  · simp [hij, lt_of_lt_of_le hij hjk]
  · simp [hij]

/-- Strict monotonicity of `prefixProj` in Hartwig's minus partial order for `j < k ≤ n`. -/
theorem prefixProj_minusLT_of_lt {n j k : ℕ} (hjk : j < k) (hkn : k ≤ n) :
    (prefixProj n j).MinusLT (prefixProj n k) := by
  refine ⟨prefixProj_minusLE_of_le hjk.le, fun hEq ↦ hjk.ne ?_⟩
  have hrank := congrArg Matrix.rank hEq
  rwa [rank_prefixProj (hjk.le.trans hkn), rank_prefixProj hkn] at hrank

/-- **Real positive semidefinite Sylvester congruence to `E_k`.** For every positive semidefinite
matrix `A : Matrix (Fin n) (Fin n) ℝ`, there exists an invertible matrix
`R : Matrix (Fin n) (Fin n) ℝ` such that `R * A * Rᵀ = prefixProj n A.rank`. -/
theorem exists_isUnit_mul_mul_transpose_eq_prefixProj {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, IsUnit R ∧ R * A * Rᵀ = prefixProj n A.rank := by
  classical
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hA.isHermitian.eigenvalues
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℝ := hA.isHermitian.eigenvectorUnitary.2
  have hU_left : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hU_mem
  have hU_right : U * Uᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hU_mem
  have hUT_unit : IsUnit Uᵀ := isUnit_iff_exists.mpr ⟨U, hU_left, hU_right⟩
  have hspec : A = U * Matrix.diagonal d * Uᵀ := by
    simpa only [U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.isHermitian.spectral_theorem
  have hUTAU : Uᵀ * A * U = Matrix.diagonal d := by
    calc Uᵀ * A * U = (Uᵀ * U) * Matrix.diagonal d * (Uᵀ * U) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have hr_le : A.rank ≤ n := by simpa only [Fintype.card_fin] using A.rank_le_card_width
  have hcard_lt : Fintype.card {i : Fin n // (i : ℕ) < A.rank} = A.rank := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt]; omega
  obtain ⟨σ, hσ⟩ := exists_perm_iff_of_card_eq
    (hcard_lt.trans hA.isHermitian.rank_eq_card_non_zero_eigs)
  let s : Fin n → ℝ := fun i ↦ if (i : ℕ) < A.rank then (Real.sqrt (d (σ i)))⁻¹ else 1
  have hs_ne : ∀ i : Fin n, s i ≠ 0 := fun i ↦ by
    by_cases hi : (i : ℕ) < A.rank
    · have hd_pos : 0 < d (σ i) :=
        lt_of_le_of_ne (hA.eigenvalues_nonneg (σ i)) ((hσ i).mp hi).symm
      simp only [s, hi, ↓reduceIte]
      exact inv_ne_zero (Real.sqrt_pos.mpr hd_pos).ne'
    · simp [s, hi]
  let S_diag : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal s
  have hS_unit : IsUnit S_diag := by
    refine isUnit_iff_exists.mpr ⟨Matrix.diagonal fun i ↦ (s i)⁻¹, ?_, ?_⟩
    · dsimp only [S_diag]; ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (hs_ne i)]
      · simp [hij]
    · dsimp only [S_diag]; ext i j; by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ (hs_ne i)]
      · simp [hij]
  let P : Matrix (Fin n) (Fin n) ℝ := permRowMatrix σ
  refine ⟨S_diag * P * Uᵀ, (hS_unit.mul (isUnit_permRowMatrix σ)).mul hUT_unit, ?_⟩
  have hR_eval : (S_diag * P * Uᵀ) * A * (S_diag * P * Uᵀ)ᵀ =
      S_diag * (P * (Uᵀ * A * U) * Pᵀ) * S_diag := by
    simp only [S_diag, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  rw [hR_eval, hUTAU, permRowMatrix_mul_diagonal_mul_transpose]
  dsimp only [S_diag]
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal, prefixProj_def]
  congr 1; funext i; simp only [Function.comp_apply]
  by_cases hi : (i : ℕ) < A.rank
  · have hd_nn : 0 ≤ d (σ i) := hA.eigenvalues_nonneg (σ i)
    have hd_ne : d (σ i) ≠ 0 := (hσ i).mp hi
    simp only [s, hi, ↓reduceIte]
    calc (Real.sqrt (d (σ i)))⁻¹ * d (σ i) * (Real.sqrt (d (σ i)))⁻¹
        = ((Real.sqrt (d (σ i)) * Real.sqrt (d (σ i)))⁻¹) * d (σ i) := by rw [mul_inv]; ring
      _ = (d (σ i))⁻¹ * d (σ i) := by rw [Real.mul_self_sqrt hd_nn]
      _ = 1 := inv_mul_cancel₀ hd_ne
  · have hd_zero : d (σ i) = 0 := not_not.mp ((hσ i).not.mp hi)
    simp [s, hi, hd_zero]

/-- Every positive semidefinite matrix `A : Matrix (Fin n) (Fin n) ℝ` is congruent to the prefix
projector `prefixProj n A.rank`. -/
theorem areCongruent_prefixProj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) : AreCongruent A (prefixProj n A.rank) := by
  obtain ⟨R, hR, hRA⟩ := exists_isUnit_mul_mul_transpose_eq_prefixProj hA
  exact ⟨R, hR, hRA.symm⟩

end PrefixProj

/-! ### 3. PSD cone carrier, minus bi-monotone maps, and congruence preservers -/

section PosSemidefConeAndBiMonotone

/-- The convex cone `H_n⁺(R)` of positive semidefinite `n × n` matrices over `R`, represented as
the subtype `{A : Matrix n n R // A.PosSemidef}`. -/
abbrev PosSemidefCone (n R : Type*) [Ring R] [PartialOrder R] [StarRing R] : Type _ :=
  {A : Matrix n n R // A.PosSemidef}

/-- A map `Φ` on the positive semidefinite cone `{A : Matrix n n R // A.PosSemidef}` is
*bi-monotone with respect to Hartwig's minus partial order* if `A ≤⁻ B ↔ Φ(A) ≤⁻ Φ(B)` for all
positive semidefinite matrices `A` and `B`. -/
@[expose]
def IsMinusBiMonotone {n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [Fintype n]
    (Φ : {A : Matrix n n R // A.PosSemidef} → {A : Matrix n n R // A.PosSemidef}) : Prop :=
  ∀ A B : {A : Matrix n n R // A.PosSemidef}, A.1.MinusLE B.1 ↔ (Φ A).1.MinusLE (Φ B).1

/-- Definitional unfolding of `IsMinusBiMonotone`. -/
theorem isMinusBiMonotone_def {n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [Fintype n]
    (Φ : {A : Matrix n n R // A.PosSemidef} → {A : Matrix n n R // A.PosSemidef}) :
    IsMinusBiMonotone Φ ↔
      ∀ A B : {A : Matrix n n R // A.PosSemidef}, A.1.MinusLE B.1 ↔ (Φ A).1.MinusLE (Φ B).1 :=
  Iff.rfl

/-- Characterization of `IsMinusBiMonotone`. -/
@[simp, grind =]
theorem isMinusBiMonotone_iff {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [Fintype n] {Φ : {A : Matrix n n R // A.PosSemidef} → {A : Matrix n n R // A.PosSemidef}} :
    IsMinusBiMonotone Φ ↔
      ∀ A B : {A : Matrix n n R // A.PosSemidef}, A.1.MinusLE B.1 ↔ (Φ A).1.MinusLE (Φ B).1 :=
  Iff.rfl

/-- The identity map on positive semidefinite matrices is minus bi-monotone. -/
theorem IsMinusBiMonotone.id {n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [Fintype n] :
    IsMinusBiMonotone (id : {A : Matrix n n R // A.PosSemidef} → _) :=
  fun _ _ ↦ Iff.rfl

/-- Composition of minus bi-monotone maps is minus bi-monotone. -/
theorem IsMinusBiMonotone.comp {n R : Type*} [Ring R] [PartialOrder R] [StarRing R] [Fintype n]
    {Ψ Φ : {A : Matrix n n R // A.PosSemidef} → {A : Matrix n n R // A.PosSemidef}}
    (hΨ : IsMinusBiMonotone Ψ) (hΦ : IsMinusBiMonotone Φ) :
    IsMinusBiMonotone (Ψ ∘ Φ) :=
  fun A B ↦ (hΦ A B).trans (hΨ (Φ A) (Φ B))

end PosSemidefConeAndBiMonotone

section PosSemidefCongr

variable {n : Type*} [Fintype n]

/-- The real congruence map `A ↦ S * A * Sᵀ` on the positive semidefinite cone
`{A : Matrix n n ℝ // A.PosSemidef}`. -/
@[expose]
def posSemidefCongr (S : Matrix n n ℝ)
    (A : {A : Matrix n n ℝ // A.PosSemidef}) : {A : Matrix n n ℝ // A.PosSemidef} :=
  ⟨S * A.1 * Sᵀ, by
    simpa only [conjTranspose_eq_transpose_of_trivial] using A.2.mul_mul_conjTranspose_same S⟩

/-- Definitional unfolding of `posSemidefCongr`. -/
theorem posSemidefCongr_def (S : Matrix n n ℝ) :
    posSemidefCongr S = fun A : {A : Matrix n n ℝ // A.PosSemidef} ↦
      ⟨S * A.1 * Sᵀ, by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          A.2.mul_mul_conjTranspose_same S⟩ :=
  rfl

/-- Evaluation of `posSemidefCongr S` at `A`. -/
theorem posSemidefCongr_apply (S : Matrix n n ℝ) (A : {A : Matrix n n ℝ // A.PosSemidef}) :
    posSemidefCongr S A =
      ⟨S * A.1 * Sᵀ, by
        simpa only [conjTranspose_eq_transpose_of_trivial] using
          A.2.mul_mul_conjTranspose_same S⟩ :=
  rfl

/-- Underlying matrix of `posSemidefCongr S A`. -/
@[simp, grind =]
theorem coe_posSemidefCongr (S : Matrix n n ℝ)
    (A : {A : Matrix n n ℝ // A.PosSemidef}) : (posSemidefCongr S A).1 = S * A.1 * Sᵀ :=
  rfl

/-- Congruence fixes the zero positive semidefinite matrix. -/
@[simp]
theorem posSemidefCongr_zero (S : Matrix n n ℝ) :
    posSemidefCongr S ⟨0, PosSemidef.zero⟩ = ⟨0, PosSemidef.zero⟩ := by
  ext i j; simp

/-- Additivity of `posSemidefCongr S` on positive semidefinite matrices. -/
theorem posSemidefCongr_add (S : Matrix n n ℝ) (A B : {M : Matrix n n ℝ // M.PosSemidef}) :
    posSemidefCongr S ⟨A.1 + B.1, A.2.add B.2⟩ =
      ⟨(posSemidefCongr S A).1 + (posSemidefCongr S B).1,
        (posSemidefCongr S A).2.add (posSemidefCongr S B).2⟩ := by
  apply Subtype.ext; simp only [coe_posSemidefCongr, Matrix.mul_add, Matrix.add_mul]

/-- Multiplicative composition law for `posSemidefCongr`. -/
theorem posSemidefCongr_mul (S₁ S₂ : Matrix n n ℝ) (A : {M : Matrix n n ℝ // M.PosSemidef}) :
    posSemidefCongr (S₁ * S₂) A = posSemidefCongr S₁ (posSemidefCongr S₂ A) := by
  apply Subtype.ext; simp only [coe_posSemidefCongr, transpose_mul, Matrix.mul_assoc]

section DecidableEq

variable [DecidableEq n]

/-- Congruence by the identity matrix acts as the identity on positive semidefinite matrices. -/
@[simp]
theorem posSemidefCongr_one (A : {M : Matrix n n ℝ // M.PosSemidef}) :
    posSemidefCongr 1 A = A := by
  apply Subtype.ext; simp

/-- For an invertible matrix `S : Matrix n n ℝ`, `posSemidefCongr S` is a bijection on
`{A : Matrix n n ℝ // A.PosSemidef}`. -/
theorem bijective_posSemidefCongr {S : Matrix n n ℝ} (hS : IsUnit S) :
    Function.Bijective (posSemidefCongr S) := by
  obtain ⟨U, rfl⟩ := hS
  refine Function.bijective_iff_has_inverse.mpr ⟨posSemidefCongr ↑U⁻¹, fun A ↦ ?_, fun A ↦ ?_⟩
  · rw [← posSemidefCongr_mul, Units.inv_mul, posSemidefCongr_one]
  · rw [← posSemidefCongr_mul, Units.mul_inv, posSemidefCongr_one]

/-- For an invertible matrix `S : Matrix n n ℝ`, `posSemidefCongr S` is surjective on
`{A : Matrix n n ℝ // A.PosSemidef}`. -/
theorem surjective_posSemidefCongr {S : Matrix n n ℝ} (hS : IsUnit S) :
    Function.Surjective (posSemidefCongr S) :=
  (bijective_posSemidefCongr hS).surjective

/-- For an invertible matrix `S : Matrix n n ℝ`, `posSemidefCongr S` is bi-monotone with respect to
Hartwig's minus partial order. -/
theorem isMinusBiMonotone_posSemidefCongr {S : Matrix n n ℝ} (hS : IsUnit S) :
    IsMinusBiMonotone (posSemidefCongr S) := by
  have hST : IsUnit Sᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]; exact (isUnit_iff_isUnit_det S).mp hS
  intro A B; exact (PaperLib.Matrix.IsUnit.minusLE_mul_mul_iff hS hST).symm

end DecidableEq

end PosSemidefCongr

/-! ### 4. Bijectivity, zero preservation, rank preservation, and Mackey reduction -/

section BijectivityAndZero

/-- Over a field `K`, every minus bi-monotone map `Φ` on the positive semidefinite cone is
injective. -/
theorem IsMinusBiMonotone.injective {n K : Type*} [Field K] [PartialOrder K] [StarRing K]
    [Fintype n] {Φ : {A : Matrix n n K // A.PosSemidef} → {A : Matrix n n K // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) : Function.Injective Φ := fun A B hEq ↦
  Subtype.ext <| ((hbi A B).mpr (hEq ▸ minusLE_refl (Φ A).1)).antisymm
    ((hbi B A).mpr (hEq ▸ minusLE_refl (Φ A).1))

/-- Over a field `K`, every surjective minus bi-monotone map `Φ` on the positive semidefinite cone
is bijective. -/
theorem IsMinusBiMonotone.bijective_of_surjective {n K : Type*} [Field K] [PartialOrder K]
    [StarRing K] [Fintype n]
    {Φ : {A : Matrix n n K // A.PosSemidef} → {A : Matrix n n K // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ) : Function.Bijective Φ :=
  ⟨hbi.injective, hsurj⟩

/-- Over a field `K`, the inverse equivalence of a surjective minus bi-monotone map `Φ` is again
minus bi-monotone. -/
theorem IsMinusBiMonotone.symm {n K : Type*} [Field K] [PartialOrder K] [StarRing K] [Fintype n]
    {Φ : {A : Matrix n n K // A.PosSemidef} → {A : Matrix n n K // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ) :
    IsMinusBiMonotone (Equiv.ofBijective Φ (hbi.bijective_of_surjective hsurj)).symm := by
  let e := Equiv.ofBijective Φ (hbi.bijective_of_surjective hsurj); intro X Y
  have hX : (Φ (e.symm X)).1 = X.1 := congrArg Subtype.val (e.apply_symm_apply X)
  have hY : (Φ (e.symm Y)).1 = Y.1 := congrArg Subtype.val (e.apply_symm_apply Y)
  rw [← hX, ← hY]; exact (hbi (e.symm X) (e.symm Y)).symm

/-- Every surjective minus bi-monotone map `Φ` on the positive semidefinite cone fixes the zero
matrix. -/
theorem IsMinusBiMonotone.map_zero_of_surjective {n R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] [Fintype n]
    {Φ : {A : Matrix n n R // A.PosSemidef} → {A : Matrix n n R // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ) :
    (Φ ⟨0, PosSemidef.zero⟩).1 = 0 := by
  obtain ⟨Z, hZ⟩ := hsurj ⟨0, PosSemidef.zero⟩
  have hle : (Φ ⟨0, PosSemidef.zero⟩).1.MinusLE (Φ Z).1 :=
    (hbi ⟨0, PosSemidef.zero⟩ Z).mp (zero_minusLE Z.1)
  rw [hZ] at hle; exact minusLE_zero_iff.mp hle

end BijectivityAndZero

section RankAndIdentityNormalization

private lemma fin_chain_eq_val {n : ℕ} {f : Fin (n + 1) → ℕ}
    (h0 : f 0 = 0) (hstep : ∀ j : Fin n, f j.castSucc < f j.succ)
    (hlast : f (Fin.last n) ≤ n) (m : Fin (n + 1)) :
    f m = m.1 := by
  let g : ℕ → ℕ := fun k ↦ if hk : k < n + 1 then f ⟨k, hk⟩ else 0
  have hg_eq : ∀ (k : ℕ) (hk : k < n + 1), g k = f ⟨k, hk⟩ :=
    fun k hk ↦ dite_eq_left hk
  have hg0 : g 0 = 0 := (hg_eq 0 (Nat.zero_lt_succ n)).trans h0
  have hg_step : ∀ k : ℕ, k < n → g k < g (k + 1) := fun k hk ↦ by
    rw [hg_eq k (Nat.lt_trans hk (Nat.lt_succ_self n)), hg_eq (k + 1) (Nat.succ_lt_succ hk)]
    exact hstep ⟨k, hk⟩
  have hg_low : ∀ k : ℕ, k ≤ n → k ≤ g k := by
    intro k; induction k with
    | zero => intro _; omega
    | succ k ih =>
      intro hk; have h1 := ih (Nat.le_of_succ_le hk); have h2 := hg_step k (Nat.lt_of_succ_le hk)
      omega
  have hg_gap : ∀ d i : ℕ, i + d ≤ n → g i + d ≤ g (i + d) := by
    intro d; induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hid; have h1 := ih i (by omega); have h2 := hg_step (i + d) (by omega)
      have h3 : g (i + d + 1) = g (i + (d + 1)) := congrArg g (Nat.add_assoc i d 1)
      omega
  have hg_last : g n ≤ n := (hg_eq n (Nat.lt_succ_self n)).le.trans hlast
  have hm_le : m.1 ≤ n := Nat.le_of_lt_succ m.2
  have hup := hg_gap (n - m.1) m.1 (by omega)
  have hsum : g (m.1 + (n - m.1)) = g n := congrArg g (Nat.add_sub_of_le hm_le)
  have hlow := hg_low m.1 hm_le
  rw [← hg_eq m.1 m.2]; omega

/-- **Rank preservation for surjective minus bi-monotone maps.** Every surjective minus bi-monotone
map `Φ` on the real positive semidefinite cone `{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}`
preserves matrix rank. -/
theorem IsMinusBiMonotone.rank_eq_of_surjective {n : ℕ}
    {Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ)
    (A : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}) :
    (Φ A).1.rank = A.1.rank := by
  let k := A.1.rank
  have hk : k ≤ n := by simpa only [Fintype.card_fin] using A.1.rank_le_card_width
  obtain ⟨R, ⟨U, rfl⟩, hRA⟩ := exists_isUnit_mul_mul_transpose_eq_prefixProj A.2
  let S : Matrix (Fin n) (Fin n) ℝ := ↑U⁻¹
  have hS : IsUnit S := Units.isUnit U⁻¹
  have hST : IsUnit Sᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose]; exact (isUnit_iff_isUnit_det S).mp hS
  let X : Fin (n + 1) → {M : Matrix (Fin n) (Fin n) ℝ // M.PosSemidef} :=
    fun m ↦ posSemidefCongr S ⟨prefixProj n m.1, posSemidef_prefixProj n m.1⟩
  have hX0 : X 0 = ⟨0, PosSemidef.zero⟩ := by apply Subtype.ext; simp [X]
  have hXk : X ⟨k, Nat.lt_succ_of_le hk⟩ = A := by
    apply Subtype.ext; change S * prefixProj n k * Sᵀ = A.1; rw [← hRA]
    calc S * ((U : Matrix (Fin n) (Fin n) ℝ) * A.1 * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) * Sᵀ
        = (S * (U : Matrix (Fin n) (Fin n) ℝ)) * A.1 *
            (S * (U : Matrix (Fin n) (Fin n) ℝ))ᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = A.1 := by rw [Units.inv_mul, transpose_one, Matrix.one_mul, Matrix.mul_one]
  let f : Fin (n + 1) → ℕ := fun m ↦ (Φ (X m)).1.rank
  have hf0 : f 0 = 0 := by dsimp [f]; rw [hX0, hbi.map_zero_of_surjective hsurj, rank_zero]
  have hfstep : ∀ j : Fin n, f j.castSucc < f j.succ := fun j ↦ by
    have hE_lt : (prefixProj n j.1).MinusLT (prefixProj n (j.1 + 1)) :=
      prefixProj_minusLT_of_lt (Nat.lt_succ_self j.1) (Nat.succ_le_of_lt j.2)
    have hX_le : (X j.castSucc).1.MinusLE (X j.succ).1 := by
      simpa only [X, coe_posSemidefCongr, Fin.val_castSucc, Fin.val_succ] using
        (PaperLib.Matrix.IsUnit.minusLE_mul_mul_iff hS hST).mpr hE_lt.minusLE
    have hUS : (U : Matrix (Fin n) (Fin n) ℝ) * S = 1 := Units.mul_inv U
    have hX_ne : X j.castSucc ≠ X j.succ := fun hEq ↦ by
      have hval := congrArg (posSemidefCongr (U : Matrix (Fin n) (Fin n) ℝ)) hEq
      simp only [X, ← posSemidefCongr_mul, hUS, posSemidefCongr_one, Fin.val_castSucc,
        Fin.val_succ] at hval
      exact hE_lt.ne (congrArg Subtype.val hval)
    have hPhi_lt : (Φ (X j.castSucc)).1.MinusLT (Φ (X j.succ)).1 :=
      ⟨(hbi _ _).mp hX_le, fun hEq ↦ hX_ne (hbi.injective (Subtype.ext hEq))⟩
    exact hPhi_lt.rank_lt
  have hflast : f (Fin.last n) ≤ n := by
    simpa only [f, Fintype.card_fin] using (Φ (X (Fin.last n))).1.rank_le_card_width
  simpa only [f, hXk, k] using fin_chain_eq_val hf0 hfstep hflast ⟨k, Nat.lt_succ_of_le hk⟩

/-- Under a surjective minus bi-monotone map `Φ` on the real positive semidefinite cone, the image
`(Φ ⟨1, PosSemidef.one⟩).1` of the identity matrix is positive definite. -/
theorem IsMinusBiMonotone.posDef_map_one_of_surjective {n : ℕ}
    {Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ) :
    (Φ ⟨1, PosSemidef.one⟩).1.PosDef := by
  let B := (Φ ⟨1, PosSemidef.one⟩).1
  have hB : B.PosSemidef := (Φ ⟨1, PosSemidef.one⟩).2
  have hrank : B.rank = Fintype.card (Fin n) := by
    simpa only [B, Matrix.rank_one] using hbi.rank_eq_of_surjective hsurj ⟨1, PosSemidef.one⟩
  exact hB.posDef_iff_mulVec_injective.mpr ((Matrix.rank_eq_card_iff_mulVec_injective B).mp hrank)

/-- **Identity normalization via symmetric positive-definite square root.** For every surjective
minus bi-monotone map `Φ` on `{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}`, `B = (Φ ⟨1, _⟩).1`
is positive definite and admits a positive definite (hence invertible and symmetric) square root
`C` satisfying `C * C = B`, such that `Ψ = posSemidefCongr C⁻¹ ∘ Φ` is surjective, minus
bi-monotone, maps `1` to `1`, and satisfies `(Φ A).1 = C * (Ψ A).1 * Cᵀ` for all `A`. -/
theorem IsMinusBiMonotone.exists_isUnit_isSymm_congr_map_one {n : ℕ}
    {Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ) :
    (Φ ⟨1, PosSemidef.one⟩).1.PosDef ∧
      ∃ C : Matrix (Fin n) (Fin n) ℝ,
        C.PosDef ∧ IsUnit C ∧ C.IsSymm ∧ C * C = (Φ ⟨1, PosSemidef.one⟩).1 ∧
          Function.Surjective (posSemidefCongr C⁻¹ ∘ Φ) ∧
          IsMinusBiMonotone (posSemidefCongr C⁻¹ ∘ Φ) ∧
          ((posSemidefCongr C⁻¹ ∘ Φ) ⟨1, PosSemidef.one⟩).1 = 1 ∧
          ∀ A, (Φ A).1 = C * ((posSemidefCongr C⁻¹ ∘ Φ) A).1 * Cᵀ := by
  have hB_pd : (Φ ⟨1, PosSemidef.one⟩).1.PosDef := hbi.posDef_map_one_of_surjective hsurj
  refine ⟨hB_pd, ?_⟩
  let B := (Φ ⟨1, PosSemidef.one⟩).1
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hB_pd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let d : Fin n → ℝ := hB_pd.isHermitian.eigenvalues
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℝ := hB_pd.isHermitian.eigenvectorUnitary.2
  have hU_left : Uᵀ * U = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hU_mem
  have hU_right : U * Uᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp hU_mem
  have hU_unit : IsUnit U := isUnit_iff_exists.mpr ⟨Uᵀ, hU_right, hU_left⟩
  have hspec : B = U * Matrix.diagonal d * Uᵀ := by
    simpa only [B, U, d, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hB_pd.isHermitian.spectral_theorem
  let s : Fin n → ℝ := fun i ↦ Real.sqrt (d i)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i ↦ Real.sqrt_pos.mpr (hB_pd.eigenvalues_pos i)
  let C : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal s * Uᵀ
  have hC_pd : C.PosDef := by
    simpa only [C, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.IsUnit.posDef_star_right_conjugate_iff hU_unit (x := Matrix.diagonal s)).mpr
        (PosDef.diagonal hs_pos)
  have hC_unit : IsUnit C := hC_pd.isUnit
  have hC_det : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC_unit
  have hC_symm : C.IsSymm := isHermitian_iff_isSymm.mp hC_pd.isHermitian
  have hCC : C * C = B := by
    have hss : Matrix.diagonal s * Matrix.diagonal s = Matrix.diagonal d := by
      rw [diagonal_mul_diagonal]
      congr 1; funext i; exact Real.mul_self_sqrt (hB_pd.eigenvalues_pos i).le
    calc C * C = U * Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s * Uᵀ := by
          simp only [C, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal s * Matrix.diagonal s) * Uᵀ := by
          rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = B := by rw [hss, ← hspec]
  have hCinv_unit : IsUnit C⁻¹ := isUnit_nonsing_inv_iff.mpr hC_unit
  have hCCinv : C * C⁻¹ = 1 := mul_nonsing_inv C hC_det
  have hCinvC : C⁻¹ * C = 1 := nonsing_inv_mul C hC_det
  have hCinv_symm : (C⁻¹)ᵀ = C⁻¹ := by rw [transpose_nonsing_inv, hC_symm.eq]
  refine ⟨C, hC_pd, hC_unit, hC_symm, hCC,
    (surjective_posSemidefCongr hCinv_unit).comp hsurj,
    (isMinusBiMonotone_posSemidefCongr hCinv_unit).comp hbi, ?_, fun A ↦ ?_⟩
  · simp only [Function.comp_apply, coe_posSemidefCongr, hCinv_symm]; change C⁻¹ * B * C⁻¹ = 1
    calc C⁻¹ * B * C⁻¹ = (C⁻¹ * C) * (C * C⁻¹) := by rw [← hCC]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hCinvC, hCCinv, Matrix.mul_one]
  · simp only [Function.comp_apply, coe_posSemidefCongr]
    calc (Φ A).1 = (C * C⁻¹) * (Φ A).1 * (C * C⁻¹)ᵀ := by
          rw [hCCinv, transpose_one, Matrix.one_mul, Matrix.mul_one]
      _ = C * (C⁻¹ * (Φ A).1 * (C⁻¹)ᵀ) * Cᵀ := by simp only [transpose_mul, Matrix.mul_assoc]

end RankAndIdentityNormalization

section MackeyProjectorReduction

/-- **Orthogonal projector preservation.** Any minus bi-monotone map `Φ` on the positive
semidefinite cone satisfying `(Φ ⟨1, PosSemidef.one⟩).1 = 1` preserves and reflects orthogonal
projection matrices. -/
theorem IsMinusBiMonotone.isOrthProj_iff {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype n] [DecidableEq n]
    {Φ : {A : Matrix n n R // A.PosSemidef} → {A : Matrix n n R // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hI : (Φ ⟨1, PosSemidef.one⟩).1 = 1)
    (A : {A : Matrix n n R // A.PosSemidef}) :
    IsOrthProj A.1 ↔ IsOrthProj (Φ A).1 := by
  have h1 := hbi A ⟨1, PosSemidef.one⟩
  dsimp only at h1
  rw [hI, Matrix.MinusLE, Matrix.MinusLE, minusLE_one_iff_isIdempotentElem,
    minusLE_one_iff_isIdempotentElem] at h1
  rw [Papers.arxiv_2402_13083.isOrthProj_iff, Papers.arxiv_2402_13083.isOrthProj_iff]
  exact ⟨fun ⟨_, hidem⟩ ↦ ⟨(Φ A).2.isHermitian, h1.mp hidem⟩,
    fun ⟨_, hidem⟩ ↦ ⟨A.2.isHermitian, h1.mpr hidem⟩⟩

/-- **Induced subspace lattice automorphism.** A surjective minus bi-monotone map `Φ` on
`{A : Matrix n n 𝕜 // A.PosSemidef}` fixing `1` induces an order automorphism of
`Submodule 𝕜 (n → 𝕜)` sending `M` to the column space of `(Φ ⟨orthProjMatrix M, _⟩).1`. -/
noncomputable def IsMinusBiMonotone.submoduleOrderIso {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n]
    {Φ : {A : Matrix n n 𝕜 // A.PosSemidef} → {A : Matrix n n 𝕜 // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ)
    (hI : (Φ ⟨1, PosSemidef.one⟩).1 = 1) :
    Submodule 𝕜 (n → 𝕜) ≃o Submodule 𝕜 (n → 𝕜) :=
  let e := Equiv.ofBijective Φ (hbi.bijective_of_surjective hsurj)
  { toFun := fun M ↦
      LinearMap.range (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1.mulVecLin
    invFun := fun N ↦
      LinearMap.range (e.symm ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩).1.mulVecLin
    left_inv := fun M ↦ by
      have he_symm_bi : IsMinusBiMonotone e.symm := hbi.symm hsurj
      have he_one : e ⟨1, PosSemidef.one⟩ = ⟨1, PosSemidef.one⟩ := Subtype.ext hI
      have he_symm_I : (e.symm ⟨1, PosSemidef.one⟩).1 = 1 :=
        congrArg Subtype.val ((e.symm_apply_eq).mpr he_one.symm)
      have hproj_fwd : IsOrthProj (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 :=
        (hbi.isOrthProj_iff hI ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).mp
          (isOrthProj_orthProjMatrix M)
      have hproj_inv : ∀ N : Submodule 𝕜 (n → 𝕜),
          IsOrthProj (e.symm ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩).1 :=
        fun N ↦ (he_symm_bi.isOrthProj_iff he_symm_I
          ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩).mp (isOrthProj_orthProjMatrix N)
      apply orthProjMatrix_injective
      rw [(hproj_inv _).orthProjMatrix_range_mulVecLin]
      have harg : (⟨orthProjMatrix (LinearMap.range
          (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1.mulVecLin),
          posSemidef_orthProjMatrix _⟩ : {A : Matrix n n 𝕜 // A.PosSemidef}) =
          e ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩ :=
        Subtype.ext hproj_fwd.orthProjMatrix_range_mulVecLin
      rw [harg, e.symm_apply_apply]
    right_inv := fun N ↦ by
      have he_symm_bi : IsMinusBiMonotone e.symm := hbi.symm hsurj
      have he_one : e ⟨1, PosSemidef.one⟩ = ⟨1, PosSemidef.one⟩ := Subtype.ext hI
      have he_symm_I : (e.symm ⟨1, PosSemidef.one⟩).1 = 1 :=
        congrArg Subtype.val ((e.symm_apply_eq).mpr he_one.symm)
      have hproj_fwd : ∀ M : Submodule 𝕜 (n → 𝕜),
          IsOrthProj (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 :=
        fun M ↦ (hbi.isOrthProj_iff hI ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).mp
          (isOrthProj_orthProjMatrix M)
      have hproj_inv : IsOrthProj (e.symm ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩).1 :=
        (he_symm_bi.isOrthProj_iff he_symm_I
          ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩).mp (isOrthProj_orthProjMatrix N)
      apply orthProjMatrix_injective
      rw [(hproj_fwd _).orthProjMatrix_range_mulVecLin]
      have harg : (⟨orthProjMatrix (LinearMap.range
          (e.symm ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩).1.mulVecLin),
          posSemidef_orthProjMatrix _⟩ : {A : Matrix n n 𝕜 // A.PosSemidef}) =
          e.symm ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩ :=
        Subtype.ext hproj_inv.orthProjMatrix_range_mulVecLin
      change (e ⟨_, _⟩).1 = orthProjMatrix N; rw [harg, e.apply_symm_apply]
    map_rel_iff' := @fun M N ↦ by
      have hproj_fwd : ∀ K : Submodule 𝕜 (n → 𝕜),
          IsOrthProj (Φ ⟨orthProjMatrix K, posSemidef_orthProjMatrix K⟩).1 :=
        fun K ↦ (hbi.isOrthProj_iff hI ⟨orthProjMatrix K, posSemidef_orthProjMatrix K⟩).mp
          (isOrthProj_orthProjMatrix K)
      change LinearMap.range (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1.mulVecLin ≤
          LinearMap.range (Φ ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩).1.mulVecLin ↔ M ≤ N
      rw [← orthProjMatrix_minusLE_orthProjMatrix_iff (𝕜 := 𝕜),
        (hproj_fwd M).orthProjMatrix_range_mulVecLin,
        (hproj_fwd N).orthProjMatrix_range_mulVecLin,
        ← hbi ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩
          ⟨orthProjMatrix N, posSemidef_orthProjMatrix N⟩,
        orthProjMatrix_minusLE_orthProjMatrix_iff] }

/-- Underlying function of `IsMinusBiMonotone.submoduleOrderIso`. -/
theorem IsMinusBiMonotone.coe_submoduleOrderIso {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n]
    {Φ : {A : Matrix n n 𝕜 // A.PosSemidef} → {A : Matrix n n 𝕜 // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ)
    (hI : (Φ ⟨1, PosSemidef.one⟩).1 = 1) :
    (hbi.submoduleOrderIso hsurj hI : Submodule 𝕜 (n → 𝕜) → Submodule 𝕜 (n → 𝕜)) =
      fun M ↦ LinearMap.range (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1.mulVecLin := by
  rfl

/-- Evaluation of `IsMinusBiMonotone.submoduleOrderIso` at a subspace `M`. -/
@[simp, grind =]
theorem IsMinusBiMonotone.submoduleOrderIso_apply {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n]
    {Φ : {A : Matrix n n 𝕜 // A.PosSemidef} → {A : Matrix n n 𝕜 // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ)
    (hI : (Φ ⟨1, PosSemidef.one⟩).1 = 1) (M : Submodule 𝕜 (n → 𝕜)) :
    hbi.submoduleOrderIso hsurj hI M =
      LinearMap.range (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1.mulVecLin := by
  rfl

/-- `Φ` sends `orthProjMatrix M` to `orthProjMatrix (hbi.submoduleOrderIso hsurj hI M)`. -/
theorem IsMinusBiMonotone.map_orthProjMatrix_eq {n 𝕜 : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n]
    {Φ : {A : Matrix n n 𝕜 // A.PosSemidef} → {A : Matrix n n 𝕜 // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ)
    (hI : (Φ ⟨1, PosSemidef.one⟩).1 = 1) (M : Submodule 𝕜 (n → 𝕜)) :
    (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 =
      orthProjMatrix (hbi.submoduleOrderIso hsurj hI M) := by
  have hproj : IsOrthProj (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 :=
    (hbi.isOrthProj_iff hI ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).mp
      (isOrthProj_orthProjMatrix M)
  exact hproj.orthProjMatrix_range_mulVecLin.symm

/-- **Mackey projector reduction in dimension `n ≥ 3`.** If `3 ≤ n` and `Φ` is a surjective minus
bi-monotone map on `{A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}` satisfying
`(Φ ⟨1, PosSemidef.one⟩).1 = 1`, then there exists an invertible matrix
`T : Matrix (Fin n) (Fin n) ℝ` such that
`(Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 = orthProjMatrix (M.map T.mulVecLin)` for
every subspace `M : Submodule ℝ (Fin n → ℝ)`. -/
theorem IsMinusBiMonotone.exists_isUnit_map_orthProjMatrix {n : ℕ}
    {Φ : {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef} →
      {A : Matrix (Fin n) (Fin n) ℝ // A.PosSemidef}}
    (hbi : IsMinusBiMonotone Φ) (hsurj : Function.Surjective Φ)
    (hI : (Φ ⟨1, PosSemidef.one⟩).1 = 1) (hn : 3 ≤ n) :
    ∃ T : Matrix (Fin n) (Fin n) ℝ, IsUnit T ∧
      ∀ M : Submodule ℝ (Fin n → ℝ),
        (Φ ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 =
          orthProjMatrix (M.map T.mulVecLin) := by
  let τ := hbi.submoduleOrderIso hsurj hI
  obtain ⟨e, he⟩ := Submodule.exists_linearEquiv_real_fin_of_orderIso τ hn
  let T : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.toLinearMap
  let T_inv : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hTT_inv : T * T_inv = 1 := by
    rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]
  have hT_invT : T_inv * T = 1 := by
    rw [← LinearMap.toMatrix'_comp, e.symm_comp, LinearMap.toMatrix'_id]
  have hT_lin : T.mulVecLin = e.toLinearMap := by
    simpa only [T, Matrix.toLin'_apply'] using Matrix.toLin'_toMatrix' e.toLinearMap
  refine ⟨T, isUnit_iff_exists.mpr ⟨T_inv, hTT_inv, hT_invT⟩, fun M ↦ ?_⟩
  rw [hbi.map_orthProjMatrix_eq hsurj hI M, he M, hT_lin]

end MackeyProjectorReduction

/-! ### 5. Extremal-ordered singular value decomposition for invertible real matrices -/

section ExtremalSVD

/-- **Extremal-ordered real singular value decomposition.** For `2 ≤ n` and any invertible matrix
`T : Matrix (Fin n) (Fin n) ℝ`, there exist orthogonal matrices `U, V ∈ Matrix.orthogonalGroup
(Fin n) ℝ` and positive scalars `lam : Fin n → ℝ` such that `lam ⟨0, _⟩` is a maximum of `lam`,
`lam ⟨1, _⟩` is a minimum of `lam`, and `T = U * Matrix.diagonal lam * V`. -/
theorem exists_orthogonal_mul_diagonal_mul_orthogonal_max_min {n : ℕ} (hn : 2 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T) :
    ∃ (U V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      U ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (∀ i : Fin n, 0 < lam i) ∧ (∀ i : Fin n, lam i ≤ lam ⟨0, by omega⟩) ∧
      (∀ i : Fin n, lam ⟨1, by omega⟩ ≤ lam i) ∧ T = U * Matrix.diagonal lam * V := by
  obtain ⟨D, hD⟩ := exists_fullSVD T
  obtain ⟨hDU, hDV, hs_nn, hs_anti, hT_eval⟩ := (FullSVD.isFullSVD_iff D T).mp hD
  let e_min : Fin n ≃ Fin (min n n) := finCongr (min_self n).symm
  let s₀ : Fin n → ℝ := D.s ∘ e_min
  have hsigma : D.sigmaMatrix = Matrix.diagonal s₀ := by
    ext i j; rw [FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]; by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte, ↓reduceIte]; exact congrArg D.s (Fin.ext rfl)
    · simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Fin.ext h)]
  have hT_s₀ : T = D.U * Matrix.diagonal s₀ * D.Vᵀ := by rw [hT_eval, FullSVD.eval_def, hsigma]
  have hs₀_pos : ∀ i : Fin n, 0 < s₀ i := by
    have hdet_ne : T.det ≠ 0 := ((isUnit_iff_isUnit_det T).mp hT).ne_zero
    rw [hT_s₀, det_mul, det_mul, det_diagonal] at hdet_ne
    intro i; refine lt_of_le_of_ne (hs_nn (e_min i)) fun hzero ↦ hdet_ne ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm, mul_zero, zero_mul]
  have hs₀_anti : Antitone s₀ := fun a b hab ↦ hs_anti (show e_min a ≤ e_min b from hab)
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  let i_last : Fin n := ⟨n - 1, by omega⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₁ i_last
  have hσ0 : σ i₀ = i₀ := Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega)
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i_last] at hv; omega)
  have hσ1 : σ i₁ = i_last := Equiv.swap_apply_left i₁ i_last
  let lam : Fin n → ℝ := s₀ ∘ σ; let P : Matrix (Fin n) (Fin n) ℝ := permRowMatrix σ
  have hDVT_orth : D.Vᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hDV
  have hdiag_conj : Pᵀ * Matrix.diagonal lam * P = Matrix.diagonal s₀ := by
    rw [← permRowMatrix_mul_diagonal_mul_transpose σ s₀]
    calc Pᵀ * (P * Matrix.diagonal s₀ * Pᵀ) * P
        = (Pᵀ * P) * Matrix.diagonal s₀ * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal s₀ := by
          rw [transpose_mul_permRowMatrix σ, Matrix.one_mul, Matrix.mul_one]
  refine ⟨D.U * Pᵀ, P * D.Vᵀ, lam,
    Submonoid.mul_mem _ hDU (transpose_permRowMatrix_mem_orthogonalGroup σ),
    Submonoid.mul_mem _ (permRowMatrix_mem_orthogonalGroup σ) hDVT_orth,
    fun i ↦ hs₀_pos (σ i),
    fun i ↦ by
      change s₀ (σ i) ≤ s₀ (σ i₀); rw [hσ0]
      exact hs₀_anti (show (0 : ℕ) ≤ (σ i).1 from Nat.zero_le _),
    fun i ↦ by
      change s₀ (σ i₁) ≤ s₀ (σ i); rw [hσ1]
      exact hs₀_anti (show (σ i).1 ≤ n - 1 from Nat.le_pred_of_lt (σ i).2),
    ?_⟩
  calc T = D.U * (Pᵀ * Matrix.diagonal lam * P) * D.Vᵀ := by rw [hdiag_conj, ← hT_s₀]
    _ = (D.U * Pᵀ) * Matrix.diagonal lam * (P * D.Vᵀ) := by simp only [Matrix.mul_assoc]

end ExtremalSVD

/-! ### 6. Non-degenerate `Fin 3` intended-domain witness -/

section FinThreeWitness

/-- **Non-degenerate `Fin 3` intended-domain witness.** For `S = diagonal ![2, 3, 5]`,
`Φ = posSemidefCongr S` is surjective and minus bi-monotone on
`{A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef}`, satisfies `(Φ ⟨1, PosSemidef.one⟩).1 ≠ 1`, and
normalizes via `IsMinusBiMonotone.exists_isUnit_isSymm_congr_map_one` to satisfy all hypotheses of
`IsMinusBiMonotone.exists_isUnit_map_orthProjMatrix` at `n = 3`. -/
theorem exists_fin_three_nontrivial_minusBiMonotone_witness :
    ∃ Φ : {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef} →
        {A : Matrix (Fin 3) (Fin 3) ℝ // A.PosSemidef},
      Function.Surjective Φ ∧ IsMinusBiMonotone Φ ∧ (Φ ⟨1, PosSemidef.one⟩).1 ≠ 1 ∧
      ∃ C : Matrix (Fin 3) (Fin 3) ℝ, C.PosDef ∧ IsUnit C ∧ C.IsSymm ∧
        Function.Surjective (posSemidefCongr C⁻¹ ∘ Φ) ∧
        IsMinusBiMonotone (posSemidefCongr C⁻¹ ∘ Φ) ∧
        ((posSemidefCongr C⁻¹ ∘ Φ) ⟨1, PosSemidef.one⟩).1 = 1 ∧
        ∃ T : Matrix (Fin 3) (Fin 3) ℝ, IsUnit T ∧
          ∀ M : Submodule ℝ (Fin 3 → ℝ),
            ((posSemidefCongr C⁻¹ ∘ Φ) ⟨orthProjMatrix M, posSemidef_orthProjMatrix M⟩).1 =
              orthProjMatrix (M.map T.mulVecLin) := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 5]
  have hS_pd : S.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS : IsUnit S := hS_pd.isUnit
  let Φ := posSemidefCongr S
  have hsurj : Function.Surjective Φ := surjective_posSemidefCongr hS
  have hbi : IsMinusBiMonotone Φ := isMinusBiMonotone_posSemidefCongr hS
  have hne1 : (Φ ⟨1, PosSemidef.one⟩).1 ≠ 1 := fun hEq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) hEq
    simp [Φ, S, Matrix.diagonal_transpose] at h00; norm_num at h00
  obtain ⟨-, C, hC_pd, hC_unit, hC_symm, -, hΨ_surj, hΨ_bi, hΨ_I, -⟩ :=
    hbi.exists_isUnit_isSymm_congr_map_one hsurj
  obtain ⟨T, hT, hT_proj⟩ := hΨ_bi.exists_isUnit_map_orthProjMatrix hΨ_surj hΨ_I (le_refl 3)
  exact ⟨Φ, hsurj, hbi, hne1, C, hC_pd, hC_unit, hC_symm, hΨ_surj, hΨ_bi, hΨ_I, T, hT, hT_proj⟩

end FinThreeWitness

end Papers.arxiv_2402_13083
