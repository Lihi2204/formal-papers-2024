module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Skandera, Daniel Soskin, "Permanental
   Inequalities for Totally Positive Matrices", arXiv:2406.00963,
   https://arxiv.org/abs/2406.00963v2, DOI: https://doi.org/10.37236/13098. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00963.DensityBounds

import PaperLib.Analysis.TotalPositivity.Density
import PaperLib.LinearAlgebra.Permanent.TotallyNonneg
import Papers.arxiv_2406_00963.MonomialOrder

/-!
# Boundedness Criteria and Factorial Bounds for Ratios of Permanents

Formalizes Section 3 and the permanental Koteljanskii ratio bounds of `arXiv:2406.00963`
(`arXiv:2406.00963v2`):
ratios of products of generalized-submatrix permanents, Proposition 3.1,
Theorem 3.3, Corollary 3.4 and the `4 × 4` example,
Corollary 3.5, and the permanental Koteljanskii ratio bounds.

## Main declarations

* Ratios & multiset union: `multisetUnion_example_1124_1233`, `permSeqProd`, `permRatio`,
  `MultisetUnionEq`, `MultisetUnionEq.size_eq`, `multisetUnionEq_iff_multisetSeqUnion`
* Proposition 3.1: `permRatio_diagonal_mul_mul_diagonal`, `multisetUnionEq_of_bddAbove_permRatio`,
  `multisetUnionEq_of_bddAbove_image_permRatio`, `multisetUnionEq_of_pos_lowerBound_permRatio`,
  `multisetUnionEq_of_bounded_or_pos_lowerBound`
* Exponent matrices & Theorem 3.3: `seqDiagExpMatrix`, `hasMarginals_seqDiagExpMatrix`,
  `prod_permMonomial_eq_expMonomial_seqDiagExpMatrix`, `permSeqProd_bounds_of_isTotallyNonneg`,
  `permRatio_le_prod_factorial_of_isTotallyNonneg`, `permRatio_le_prod_factorial_of_prefixSum_le`,
  `exists_upperBound_permRatio_iff_prefixSum_le`, `permRatio_bddAbove_iff_prefixSum_le`,
  `permRatio_bddAbove_iff`, `permRatio_pos_lowerBound_iff`,
  `permRatio_bddAbove_and_pos_lowerBound_iff`
* Corollaries 3.4–3.5 & Koteljanskii ratios: `permRatio_bounds_of_seqDiagExpMatrix_eq`,
  `fourByFourExampleRatio_eq_permRatio`, `seqDiagExpMatrix_fourByFourExample`,
  `fourByFourExampleRatio_bounds`, `seqDiagExpMatrix_principal_eq_diagonal`,
  `permRatio_principal_bounds`, `permRatio_principal_tfae`, `seqDiagExpMatrix_koteljanskii`,
  `koteljanskii_permRatio_bounds`, `seqDiagExpMatrix_threeByThreeKotel`,
  `threeByThreeKotelRatio_corollary_bounds`

## Source correspondence

* `main.tex` (`arXiv:2406.00963v2`):
  - `\label{eq:mainratio}`,
    `\label{eq:ST0}` (ll. 1618–1664) -> `multisetUnion_example_1124_1233`, `permSeqProd`,
    `permRatio`, `MultisetUnionEq`, `multisetUnionEq_iff_multisetSeqUnion`
  - `\label{p:ST0necc}` (Proposition 3.1, ll. 1651–1690) -> `permRatio_diagonal_mul_mul_diagonal`,
    `multisetUnionEq_of_bddAbove_permRatio`, `multisetUnionEq_of_pos_lowerBound_permRatio`,
    `multisetUnionEq_of_bounded_or_pos_lowerBound`
  - `\label{eq:CandD}`, `\label{t:main}` (Theorem 3.3, ll. 1735–1821) -> `seqDiagExpMatrix`,
    `prod_permMonomial_eq_expMonomial_seqDiagExpMatrix`, `hasMarginals_seqDiagExpMatrix`,
    `permRatio_le_prod_factorial_of_prefixSum_le`, `permRatio_bddAbove_iff_prefixSum_le`,
    `permRatio_bddAbove_iff`, `permRatio_pos_lowerBound_iff`,
    `permRatio_bddAbove_and_pos_lowerBound_iff`
  - `\label{cor:bothbounds}` (Corollary 3.4, ll. 1828–1856) ->
    `permRatio_bounds_of_seqDiagExpMatrix_eq`, `fourByFourExampleRatio_eq_permRatio`,
    `seqDiagExpMatrix_fourByFourExample`, `fourByFourExampleRatio_bounds`
  - `\label{cor:principalbounds}` (Corollary 3.5, ll. 1906–1921) ->
    `seqDiagExpMatrix_principal_eq_diagonal`, `permRatio_principal_bounds`,
    `permRatio_principal_tfae`
  - `\label{eq:kotelratio}`, `\label{eq:worsebounds}` (ll. 792–802, 1923–1951) ->
    `seqDiagExpMatrix_koteljanskii`, `koteljanskii_permRatio_bounds`,
    `seqDiagExpMatrix_threeByThreeKotel`, `threeByThreeKotelRatio_corollary_bounds`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_00963

open scoped Matrix BigOperators

/-! ### 1. Products and ratios of permanents and the multiset-union condition -/

/-- Worked `0`-indexed multiset union identity `1124 ⊎ 1233 = 11122334` on `Fin 4`. -/
theorem multisetUnion_example_1124_1233 :
    multisetUnion
      (⟨![0, 0, 1, 3], fun a b h ↦ by revert a b h; decide⟩ : Fin 4 →o Fin 4)
      (⟨![0, 1, 2, 2], fun a b h ↦ by revert a b h; decide⟩ : Fin 4 →o Fin 4) =
      (⟨![0, 0, 0, 1, 1, 2, 2, 3], fun a b h ↦ by revert a b h; decide⟩ : Fin 8 →o Fin 4) := by
  rw [orderHom_ext_multisetMultiplicity]; intro i
  rw [multisetMultiplicity_multisetUnion, multisetMultiplicity_def, multisetMultiplicity_def,
    multisetMultiplicity_def]; revert i; decide

section SeqProd
variable {n m : ℕ} (k : Fin m → ℕ) (I I' : ∀ a : Fin m, Fin (k a) →o Fin n)

/-- Product `∏ a, per(x_{I_a, I'_a})` of generalized submatrix permanents. -/
noncomputable def permSeqProd (x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ a : Fin m, (x.submatrix (I a) (I' a)).permanent
theorem permSeqProd_def :
    permSeqProd k I I' = fun x ↦ ∏ a : Fin m, (x.submatrix (I a) (I' a)).permanent := by rfl
@[simp, grind =] theorem permSeqProd_apply (x : Matrix (Fin n) (Fin n) ℝ) :
    permSeqProd k I I' x = ∏ a : Fin m, (x.submatrix (I a) (I' a)).permanent := by rfl

/-- On any real totally nonnegative matrix `x`, `permSeqProd k I I' x` is nonnegative. -/
theorem permSeqProd_nonneg_of_isTotallyNonneg {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x.IsTotallyNonneg) : 0 ≤ permSeqProd k I I' x := by
  rw [permSeqProd_apply]; exact Finset.prod_nonneg fun a _ ↦
    (Finset.prod_nonneg fun t _ ↦ hx.nonneg _ _).trans
      (permanent_submatrix_bounds_of_isTotallyNonneg hx (I a) (I' a)).1

/-- On any real totally positive matrix `x`, `permSeqProd k I I' x` is strictly positive. -/
theorem permSeqProd_pos_of_isTotallyPositive {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x.IsTotallyPositive) : 0 < permSeqProd k I I' x := by
  rw [permSeqProd_apply]; exact Finset.prod_pos fun a _ ↦
    (Finset.prod_pos fun t _ ↦ hx.entry_pos _ _).trans_le
      (permanent_submatrix_bounds_of_isTotallyNonneg hx.isTotallyNonneg (I a) (I' a)).1
end SeqProd

section RatioAndUnionEq
variable {n r q : ℕ} (kI : Fin r → ℕ) (I I' : ∀ a : Fin r, Fin (kI a) →o Fin n)
  (kJ : Fin q → ℕ) (J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n)

/-- Ratio `(∏ a, per(x_{I_a, I'_a})) / (∏ b, per(x_{J_b, J'_b}))` of permanent products. -/
noncomputable def permRatio (x : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  permSeqProd kI I I' x / permSeqProd kJ J J' x
theorem permRatio_def :
    permRatio kI I I' kJ J J' = fun x ↦ permSeqProd kI I I' x / permSeqProd kJ J J' x := by rfl
@[simp, grind =] theorem permRatio_apply (x : Matrix (Fin n) (Fin n) ℝ) :
    permRatio kI I I' kJ J J' x = permSeqProd kI I I' x / permSeqProd kJ J J' x := by rfl

/-- Every permanent ratio `permRatio kI I I' kJ J J' x` is strictly positive on `TP_n`. -/
theorem permRatio_pos_of_isTotallyPositive {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x.IsTotallyPositive) : 0 < permRatio kI I I' kJ J J' x :=
  div_pos (permSeqProd_pos_of_isTotallyPositive kI I I' hx)
    (permSeqProd_pos_of_isTotallyPositive kJ J J' hx)

/-- Inverting `permRatio` swaps the numerator and denominator multiset sequences. -/
theorem permRatio_inv (x : Matrix (Fin n) (Fin n) ℝ) :
    (permRatio kI I I' kJ J J' x)⁻¹ = permRatio kJ J J' kI I I' x := by simp [inv_div]

/-- Equality of combined row-multiset multiplicities and combined column-multiset multiplicities
between `(I, I')` and `(J, J')`. -/
def MultisetUnionEq : Prop :=
  (∀ i : Fin n,
      ∑ a : Fin r, multisetMultiplicity (I a) i = ∑ b : Fin q, multisetMultiplicity (J b) i) ∧
    (∀ j : Fin n,
      ∑ a : Fin r, multisetMultiplicity (I' a) j = ∑ b : Fin q, multisetMultiplicity (J' b) j)
theorem multisetUnionEq_def :
    MultisetUnionEq kI I I' kJ J J' =
      ((∀ i : Fin n, ∑ a : Fin r, multisetMultiplicity (I a) i =
          ∑ b : Fin q, multisetMultiplicity (J b) i) ∧
        (∀ j : Fin n, ∑ a : Fin r, multisetMultiplicity (I' a) j =
          ∑ b : Fin q, multisetMultiplicity (J' b) j)) := by rfl
@[simp, grind =] theorem multisetUnionEq_iff :
    MultisetUnionEq kI I I' kJ J J' ↔
      (∀ i : Fin n, ∑ a : Fin r, multisetMultiplicity (I a) i =
          ∑ b : Fin q, multisetMultiplicity (J b) i) ∧
        (∀ j : Fin n, ∑ a : Fin r, multisetMultiplicity (I' a) j =
          ∑ b : Fin q, multisetMultiplicity (J' b) j) := Iff.rfl

/-- `MultisetUnionEq` is equivalent to equal total degree together with equality of the row and
column multiset unions `multisetSeqUnion`. -/
theorem multisetUnionEq_iff_multisetSeqUnion :
    MultisetUnionEq kI I I' kJ J J' ↔
      (∑ a : Fin r, kI a = ∑ b : Fin q, kJ b) ∧
        HEq (multisetSeqUnion kI I) (multisetSeqUnion kJ J) ∧
        HEq (multisetSeqUnion kI I') (multisetSeqUnion kJ J') := by
  have heq_iff {s₁ s₂ : ℕ} (M₁ : Fin s₁ →o Fin n) (M₂ : Fin s₂ →o Fin n) (hs : s₁ = s₂) :
      HEq M₁ M₂ ↔ ∀ i : Fin n, multisetMultiplicity M₁ i = multisetMultiplicity M₂ i := by
    subst hs; simp [orderHom_ext_multisetMultiplicity]
  refine ⟨fun h ↦ ?_, fun ⟨hs, hIJ, hIJ'⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · have hsize : ∑ a : Fin r, kI a = ∑ b : Fin q, kJ b := by
      calc ∑ a : Fin r, kI a
        _ = ∑ i : Fin n, ∑ a : Fin r, multisetMultiplicity (I a) i := by
              rw [Finset.sum_comm]; simp only [sum_multisetMultiplicity]
        _ = ∑ i : Fin n, ∑ b : Fin q, multisetMultiplicity (J b) i :=
              Finset.sum_congr rfl fun i _ ↦ h.1 i
        _ = ∑ b : Fin q, kJ b := by rw [Finset.sum_comm]; simp only [sum_multisetMultiplicity]
    exact ⟨hsize, (heq_iff _ _ hsize).mpr fun i ↦ by simp [h.1 i],
      (heq_iff _ _ hsize).mpr fun j ↦ by simp [h.2 j]⟩
  · simpa using (heq_iff _ _ hs).mp hIJ i
  · simpa using (heq_iff _ _ hs).mp hIJ' j
end RatioAndUnionEq

section MultisetUnionEqProps
variable {n r q : ℕ} {kI : Fin r → ℕ} {I I' : ∀ a : Fin r, Fin (kI a) →o Fin n}
  {kJ : Fin q → ℕ} {J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n}

/-- Symmetry of `MultisetUnionEq`. -/
@[symm] theorem MultisetUnionEq.symm (h : MultisetUnionEq kI I I' kJ J J') :
    MultisetUnionEq kJ J J' kI I I' := ⟨fun i ↦ (h.1 i).symm, fun j ↦ (h.2 j).symm⟩

/-- `MultisetUnionEq` implies equal total submatrix sizes in numerator and denominator. -/
theorem MultisetUnionEq.size_eq (h : MultisetUnionEq kI I I' kJ J J') :
    ∑ a : Fin r, kI a = ∑ b : Fin q, kJ b :=
  ((multisetUnionEq_iff_multisetSeqUnion kI I I' kJ J J').mp h).1
end MultisetUnionEqProps

/-! ### 2. Proposition 3.1: Necessity of the multiset-union condition -/

private lemma permSeqProd_diagonal_mul_mul_diagonal {n m : ℕ} (k : Fin m → ℕ)
    (I I' : ∀ a : Fin m, Fin (k a) →o Fin n) (x : Matrix (Fin n) (Fin n) ℝ) (d₁ d₂ : Fin n → ℝ) :
    permSeqProd k I I' (Matrix.diagonal d₁ * x * Matrix.diagonal d₂) =
      (∏ i : Fin n, d₁ i ^ (∑ a : Fin m, multisetMultiplicity (I a) i)) *
        (∏ j : Fin n, d₂ j ^ (∑ a : Fin m, multisetMultiplicity (I' a) j)) *
        permSeqProd k I I' x := by
  simp only [permSeqProd_apply, permanent_submatrix_diagonal_mul_mul_diagonal,
    Finset.prod_mul_distrib]; congr 2
  · rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_pow_eq_pow_sum _ _ _
  · rw [Finset.prod_comm]; exact Finset.prod_congr rfl fun _ _ ↦ Finset.prod_pow_eq_pow_sum _ _ _

/-- Scaling `x` on the left and right by positive diagonal matrices multiplies `permRatio` by the
row and column diagonal entries raised to the net multiplicity differences. -/
theorem permRatio_diagonal_mul_mul_diagonal {n r q : ℕ} (kI : Fin r → ℕ)
    (I I' : ∀ a : Fin r, Fin (kI a) →o Fin n) (kJ : Fin q → ℕ)
    (J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n) (x : Matrix (Fin n) (Fin n) ℝ)
    {d₁ d₂ : Fin n → ℝ} (hd₁ : ∀ i : Fin n, 0 < d₁ i) (hd₂ : ∀ j : Fin n, 0 < d₂ j) :
    permRatio kI I I' kJ J J' (Matrix.diagonal d₁ * x * Matrix.diagonal d₂) =
      (∏ i : Fin n, d₁ i ^ (((∑ a : Fin r, multisetMultiplicity (I a) i : ℕ) : ℤ) -
          ((∑ b : Fin q, multisetMultiplicity (J b) i : ℕ) : ℤ))) *
        (∏ j : Fin n, d₂ j ^ (((∑ a : Fin r, multisetMultiplicity (I' a) j : ℕ) : ℤ) -
          ((∑ b : Fin q, multisetMultiplicity (J' b) j : ℕ) : ℤ))) *
        permRatio kI I I' kJ J J' x := by
  rw [permRatio_apply, permRatio_apply, permSeqProd_diagonal_mul_mul_diagonal,
    permSeqProd_diagonal_mul_mul_diagonal, mul_div_mul_comm, mul_div_mul_comm,
    ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]; congr 2
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [zpow_sub₀ (hd₁ i).ne', zpow_natCast, zpow_natCast]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [zpow_sub₀ (hd₂ j).ne', zpow_natCast, zpow_natCast]

private lemma eq_zero_of_forall_pos_zpow_mul_le {e : ℤ} {r₀ : ℝ} (M : ℝ) (hr₀ : 0 < r₀)
    (h : ∀ t : ℝ, 0 < t → t ^ e * r₀ ≤ M) : e = 0 := by
  have hno {m : ℕ} (hm : 1 ≤ m) : ¬ ∀ t : ℝ, 0 < t → t ^ m * r₀ ≤ M := fun hm_le ↦ by
    let t : ℝ := max 1 ((|M| + 1) / r₀)
    have ht1 : 1 ≤ t := le_max_left _ _
    have hbound : |M| + 1 ≤ t * r₀ := (div_le_iff₀ hr₀).mp (le_max_right _ _)
    have hle : t * r₀ ≤ t ^ m * r₀ :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ ht1 (by omega)) hr₀.le
    linarith [hm_le t (zero_lt_one.trans_le ht1), le_abs_self M]
  rcases lt_trichotomy e 0 with hneg | rfl | hpos
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, -e = (m : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
    refine (hno (by omega : 1 ≤ m) fun s hs ↦ ?_).elim
    have hinv := h s⁻¹ (inv_pos.mpr hs); rwa [inv_zpow, ← zpow_neg, hm, zpow_natCast] at hinv
  · rfl
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, e = (m : ℤ) := Int.eq_ofNat_of_zero_le hpos.le
    have hm1 : 1 ≤ m := by omega
    subst hm; exact (hno hm1 fun t ht ↦ by simpa using h t ht).elim

private lemma prod_update_one_zpow {n : ℕ} (f : Fin n → ℤ) (i₀ : Fin n) (t : ℝ) :
    (∏ i : Fin n, (Function.update (1 : Fin n → ℝ) i₀ t i) ^ f i) = t ^ f i₀ := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
  have h1 : (∏ i ∈ Finset.univ.erase i₀, (Function.update (1 : Fin n → ℝ) i₀ t i) ^ f i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]; simp
  rw [h1, mul_one]

section Prop31
variable {n r q : ℕ} {kI : Fin r → ℕ} {I I' : ∀ a : Fin r, Fin (kI a) →o Fin n}
  {kJ : Fin q → ℕ} {J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n}

/-- If `permRatio kI I I' kJ J J'` is bounded above by a constant on all totally positive `n × n`
matrices, then `MultisetUnionEq kI I I' kJ J J'` holds. -/
theorem multisetUnionEq_of_bddAbove_permRatio
    (hbdd : ∃ M : ℝ, ∀ x : Matrix (Fin n) (Fin n) ℝ,
      x.IsTotallyPositive → permRatio kI I I' kJ J J' x ≤ M) :
    MultisetUnionEq kI I I' kJ J J' := by
  obtain ⟨M, hM⟩ := hbdd
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.gaussianSmoothing n 1
  have hA : A.IsTotallyPositive := Matrix.isTotallyPositive_gaussianSmoothing zero_lt_one
  have hr₀ : 0 < permRatio kI I I' kJ J J' A := permRatio_pos_of_isTotallyPositive _ _ _ _ _ _ hA
  have hd_one : ∀ k : Fin n, 0 < (1 : Fin n → ℝ) k := fun _ ↦ zero_lt_one
  have hd_upd (k₀ : Fin n) {t : ℝ} (ht : 0 < t) :
      ∀ k : Fin n, 0 < Function.update (1 : Fin n → ℝ) k₀ t k := fun k ↦ by
    by_cases hk : k = k₀; · subst hk; simpa using ht
    · simp [hk]
  refine ⟨fun i₀ ↦ ?_, fun j₀ ↦ ?_⟩
  · have hz : (((∑ a : Fin r, multisetMultiplicity (I a) i₀ : ℕ) : ℤ) -
        ((∑ b : Fin q, multisetMultiplicity (J b) i₀ : ℕ) : ℤ)) = 0 :=
      eq_zero_of_forall_pos_zpow_mul_le M hr₀ fun t ht ↦ by
        have hle := hM _ ((Matrix.isTotallyPositive_diagonal_mul_mul_diagonal_iff A
          (hd_upd i₀ ht) hd_one).mpr hA)
        rw [permRatio_diagonal_mul_mul_diagonal kI I I' kJ J J' A (hd_upd i₀ ht) hd_one,
          prod_update_one_zpow] at hle; simpa using hle
    omega
  · have hz : (((∑ a : Fin r, multisetMultiplicity (I' a) j₀ : ℕ) : ℤ) -
        ((∑ b : Fin q, multisetMultiplicity (J' b) j₀ : ℕ) : ℤ)) = 0 :=
      eq_zero_of_forall_pos_zpow_mul_le M hr₀ fun t ht ↦ by
        have hle := hM _ ((Matrix.isTotallyPositive_diagonal_mul_mul_diagonal_iff A
          hd_one (hd_upd j₀ ht)).mpr hA)
        rw [permRatio_diagonal_mul_mul_diagonal kI I I' kJ J J' A hd_one (hd_upd j₀ ht),
          prod_update_one_zpow] at hle; simpa using hle
    omega

/-- Set-image `BddAbove` form of the multiset-union necessary condition on `TP_n`. -/
theorem multisetUnionEq_of_bddAbove_image_permRatio
    (hbdd : BddAbove (permRatio kI I I' kJ J J' ''
      {x : Matrix (Fin n) (Fin n) ℝ | x.IsTotallyPositive})) :
    MultisetUnionEq kI I I' kJ J J' :=
  let ⟨M, hM⟩ := hbdd; multisetUnionEq_of_bddAbove_permRatio ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩

/-- If `permRatio kI I I' kJ J J'` admits a strictly positive lower bound on `TP_n`, then
`MultisetUnionEq kI I I' kJ J J'` holds. -/
theorem multisetUnionEq_of_pos_lowerBound_permRatio
    (hlow : ∃ m : ℝ, 0 < m ∧ ∀ x : Matrix (Fin n) (Fin n) ℝ,
      x.IsTotallyPositive → m ≤ permRatio kI I I' kJ J J' x) :
    MultisetUnionEq kI I I' kJ J J' :=
  let ⟨m, hm, hle⟩ := hlow
  (multisetUnionEq_of_bddAbove_permRatio
    ⟨m⁻¹, fun x hx ↦ by rw [← permRatio_inv]; exact inv_anti₀ hm (hle x hx)⟩).symm

/-- If `permRatio kI I I' kJ J J'` is either bounded above or bounded below by a positive constant
on `TP_n`, then `MultisetUnionEq kI I I' kJ J J'` holds. -/
theorem multisetUnionEq_of_bounded_or_pos_lowerBound
    (h : BddAbove (permRatio kI I I' kJ J J' ''
        {x : Matrix (Fin n) (Fin n) ℝ | x.IsTotallyPositive}) ∨
      (∃ m : ℝ, 0 < m ∧ ∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyPositive → m ≤ permRatio kI I I' kJ J J' x)) :
    MultisetUnionEq kI I I' kJ J J' :=
  h.elim multisetUnionEq_of_bddAbove_image_permRatio multisetUnionEq_of_pos_lowerBound_permRatio
end Prop31

/-! ### 3. Diagonal exponent matrices and Theorem 3.3 -/

section SeqDiagExp
variable {n m : ℕ} (k : Fin m → ℕ) (I I' : ∀ a : Fin m, Fin (k a) →o Fin n)

/-- Exponent matrix `∑ a, expMatrixOfPerm (I a) (I' a) 1 1` of `∏ a, (x_{I_a, I'_a})^{1, 1}`. -/
def seqDiagExpMatrix : Matrix (Fin n) (Fin n) ℕ := ∑ a : Fin m, expMatrixOfPerm (I a) (I' a) 1 1
theorem seqDiagExpMatrix_def :
    seqDiagExpMatrix k I I' = ∑ a : Fin m, expMatrixOfPerm (I a) (I' a) 1 1 := by rfl
@[simp, grind =] theorem seqDiagExpMatrix_apply (i j : Fin n) :
    seqDiagExpMatrix k I I' i j =
      ∑ a : Fin m, (Finset.univ.filter fun t : Fin (k a) ↦ I a t = i ∧ I' a t = j).card := by
  simp only [seqDiagExpMatrix, Matrix.sum_apply, expMatrixOfPerm_apply, Equiv.Perm.one_apply]; rfl

/-- Product identity `(∏ a, (x_{I_a, I'_a})^{1, 1}) = expMonomial R (seqDiagExpMatrix k I I')`. -/
theorem prod_permMonomial_eq_expMonomial_seqDiagExpMatrix (R : Type*) [CommSemiring R] :
    (∏ a : Fin m, permMonomial R (I a) (I' a) 1 1) = expMonomial R (seqDiagExpMatrix k I I') := by
  rw [seqDiagExpMatrix_def, expMonomial_sum]
  exact Finset.prod_congr rfl fun a _ ↦ permMonomial_eq_expMonomial R (I a) (I' a) 1 1

/-- Evaluating `expMonomial R (seqDiagExpMatrix k I I')` at `x` yields
`∏ a, ∏ t, x (I a t) (I' a t)`. -/
theorem evalMatrix_expMonomial_seqDiagExpMatrix {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (x : Matrix (Fin n) (Fin n) S) :
    evalMatrix x (expMonomial R (seqDiagExpMatrix k I I')) =
      ∏ a : Fin m, ∏ t : Fin (k a), x (I a t) (I' a t) := by
  rw [← prod_permMonomial_eq_expMonomial_seqDiagExpMatrix k I I' R, map_prod]; simp

/-- `seqDiagExpMatrix k I I'` has marginals `(multisetSeqUnion k I, multisetSeqUnion k I')`. -/
theorem hasMarginals_seqDiagExpMatrix :
    HasMarginals (multisetSeqUnion k I) (multisetSeqUnion k I') (seqDiagExpMatrix k I I') := by
  rw [hasMarginals_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [multisetMultiplicity_multisetSeqUnion, seqDiagExpMatrix_def]
    simp only [Matrix.sum_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ (hasMarginals_expMatrixOfPerm (I a) (I' a) 1 1).row_sum i
  · rw [multisetMultiplicity_multisetSeqUnion, seqDiagExpMatrix_def]
    simp only [Matrix.sum_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ (hasMarginals_expMatrixOfPerm (I a) (I' a) 1 1).col_sum j

/-- Two-sided monomial bounds on `permSeqProd k I I' x` for totally nonnegative `x`. -/
theorem permSeqProd_bounds_of_isTotallyNonneg {x : Matrix (Fin n) (Fin n) ℝ}
    (hx : x.IsTotallyNonneg) :
    evalMatrix x (expMonomial ℤ (seqDiagExpMatrix k I I')) ≤ permSeqProd k I I' x ∧
      permSeqProd k I I' x ≤ (∏ a : Fin m, ((k a).factorial : ℝ)) *
        evalMatrix x (expMonomial ℤ (seqDiagExpMatrix k I I')) := by
  rw [evalMatrix_expMonomial_seqDiagExpMatrix, permSeqProd_apply, ← Finset.prod_mul_distrib]
  exact ⟨Finset.prod_le_prod₀ (fun a _ ↦ Finset.prod_nonneg fun _ _ ↦ hx.nonneg _ _)
      (fun a _ ↦ (permanent_submatrix_bounds_of_isTotallyNonneg hx (I a) (I' a)).1),
    Finset.prod_le_prod₀ (fun a _ ↦ (Finset.prod_nonneg fun _ _ ↦ hx.nonneg _ _).trans
      (permanent_submatrix_bounds_of_isTotallyNonneg hx (I a) (I' a)).1)
      (fun a _ ↦ (permanent_submatrix_bounds_of_isTotallyNonneg hx (I a) (I' a)).2)⟩
end SeqDiagExp

section Theorem33Implicit
variable {n r q : ℕ} {kI : Fin r → ℕ} {I I' : ∀ a : Fin r, Fin (kI a) →o Fin n}
  {kJ : Fin q → ℕ} {J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n}

/-- On totally nonnegative `x` with `permSeqProd kJ J J' x ≠ 0`, `MultisetUnionEq` and
`prefixSum C ≤ prefixSum D` imply `permRatio kI I I' kJ J J' x ≤ ∏ a, (kI a)!`. -/
theorem permRatio_le_prod_factorial_of_isTotallyNonneg (hST0 : MultisetUnionEq kI I I' kJ J J')
    (hCD : ∀ i j : Fin n,
      prefixSum (seqDiagExpMatrix kI I I') i j ≤ prefixSum (seqDiagExpMatrix kJ J J') i j)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyNonneg) (hden : permSeqProd kJ J J' x ≠ 0) :
    permRatio kI I I' kJ J J' x ≤ ∏ a : Fin r, ((kI a).factorial : ℝ) := by
  have hC := hasMarginals_seqDiagExpMatrix kI I I'
  have hD0 := hasMarginals_seqDiagExpMatrix kJ J J'
  have hD : HasMarginals (multisetSeqUnion kI I) (multisetSeqUnion kI I')
      (seqDiagExpMatrix kJ J J') := by
    rw [hasMarginals_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hD0.row_sum i, multisetMultiplicity_multisetSeqUnion,
        multisetMultiplicity_multisetSeqUnion, hST0.1 i]
    · rw [hD0.col_sum j, multisetMultiplicity_multisetSeqUnion,
        multisetMultiplicity_multisetSeqUnion, hST0.2 j]
  have hpoly := (isTotallyNonnegPoly_iff _).mp
    ((isTotallyNonnegPoly_expMonomial_sub_iff_prefixSum_ge _ _ hD hC).mpr hCD) x hx
  rw [map_sub, sub_nonneg] at hpoly
  have hden_pos := lt_of_le_of_ne (permSeqProd_nonneg_of_isTotallyNonneg kJ J J' hx) hden.symm
  have hfact_nn : 0 ≤ (∏ a : Fin r, ((kI a).factorial : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [permRatio_apply, div_le_iff₀ hden_pos]
  exact (permSeqProd_bounds_of_isTotallyNonneg kI I I' hx).2.trans
    ((mul_le_mul_of_nonneg_left hpoly hfact_nn).trans
      (mul_le_mul_of_nonneg_left (permSeqProd_bounds_of_isTotallyNonneg kJ J J' hx).1 hfact_nn))

/-- Under `MultisetUnionEq` and `prefixSum C ≤ prefixSum D`, `permRatio kI I I' kJ J J' x ≤
∏ a, (kI a)!` for every real totally positive matrix `x`. -/
theorem permRatio_le_prod_factorial_of_prefixSum_le (hST0 : MultisetUnionEq kI I I' kJ J J')
    (hCD : ∀ i j : Fin n,
      prefixSum (seqDiagExpMatrix kI I I') i j ≤ prefixSum (seqDiagExpMatrix kJ J J') i j)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyPositive) :
    permRatio kI I I' kJ J J' x ≤ ∏ a : Fin r, ((kI a).factorial : ℝ) :=
  permRatio_le_prod_factorial_of_isTotallyNonneg hST0 hCD hx.isTotallyNonneg
    (permSeqProd_pos_of_isTotallyPositive kJ J J' hx).ne'

private lemma prefixSum_le_of_exists_upperBound_permRatio
    (hbdd : ∃ M : ℝ, ∀ x : Matrix (Fin n) (Fin n) ℝ,
      x.IsTotallyPositive → permRatio kI I I' kJ J J' x ≤ M) :
    ∀ i j : Fin n,
      prefixSum (seqDiagExpMatrix kI I I') i j ≤ prefixSum (seqDiagExpMatrix kJ J J') i j := by
  obtain ⟨M, hM⟩ := hbdd
  let P : MvPolynomial (Fin n × Fin n) ℤ :=
    ∏ a : Fin r, ((indeterminateMatrix ℤ n).submatrix (I a) (I' a)).permanent
  let Q : MvPolynomial (Fin n × Fin n) ℤ :=
    ∏ b : Fin q, ((indeterminateMatrix ℤ n).submatrix (J b) (J' b)).permanent
  have hevalP (B : Matrix (Fin n) (Fin n) ℝ) : evalMatrix B P = permSeqProd kI I I' B := by
    simp [P]
  have hevalQ (B : Matrix (Fin n) (Fin n) ℝ) : evalMatrix B Q = permSeqProd kJ J J' B := by
    simp [Q]
  have hQ_ne : ∀ x : Matrix (Fin n) (Fin n) ℝ, x.IsTotallyPositive → evalMatrix x Q ≠ 0 :=
    fun x hx ↦ by rw [hevalQ]; exact (permSeqProd_pos_of_isTotallyPositive kJ J J' hx).ne'
  have hTNN := (ratio_le_iff_forall_isTotallyNonneg P Q hQ_ne M).mp fun x hx ↦ by
    rw [hevalP, hevalQ]; exact hM x hx
  intro k l; by_contra hnot
  have hgt : prefixSum (seqDiagExpMatrix kJ J J') k l + 1 ≤
      prefixSum (seqDiagExpMatrix kI I I') k l := by omega
  let K : ℝ := M * ∏ b : Fin q, ((kJ b).factorial : ℝ)
  let t : ℝ := max 1 (K + 1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hB := isTotallyNonneg_stepMatrix_of_one_le k l ht1
  have hbI := permSeqProd_bounds_of_isTotallyNonneg kI I I' hB
  have hbJ := permSeqProd_bounds_of_isTotallyNonneg kJ J J' hB
  rw [evalMatrix_expMonomial_stepMatrix] at hbI hbJ
  have hpowD_pos : 0 < t ^ prefixSum (seqDiagExpMatrix kJ J J') k l := pow_pos ht_pos _
  have hden_pos : 0 < permSeqProd kJ J J' (stepMatrix k l t) := hpowD_pos.trans_le hbJ.1
  have hrat : permRatio kI I I' kJ J J' (stepMatrix k l t) ≤ M := by
    simpa [hevalP, hevalQ] using hTNN (stepMatrix k l t) hB (by rw [hevalQ]; exact hden_pos.ne')
  have hM_pos : 0 < M := (div_pos ((pow_pos ht_pos _).trans_le hbI.1) hden_pos).trans_le hrat
  have hmul1 : t ^ prefixSum (seqDiagExpMatrix kI I I') k l ≤
      K * t ^ prefixSum (seqDiagExpMatrix kJ J J') k l :=
    hbI.1.trans (((div_le_iff₀ hden_pos).mp hrat).trans
      ((mul_le_mul_of_nonneg_left hbJ.2 hM_pos.le).trans_eq (mul_assoc _ _ _).symm))
  have hmul2 : t * t ^ prefixSum (seqDiagExpMatrix kJ J J') k l ≤
      t ^ prefixSum (seqDiagExpMatrix kI I I') k l := by
    rw [← pow_succ']; exact pow_le_pow_right₀ ht1 hgt
  linarith [le_of_mul_le_mul_right (hmul2.trans hmul1) hpowD_pos, le_max_right 1 (K + 1)]

/-- Under `MultisetUnionEq`, `permRatio` has a uniform upper bound on `TP_n` iff
`prefixSum (seqDiagExpMatrix kI I I') ≤ prefixSum (seqDiagExpMatrix kJ J J')` entrywise. -/
theorem exists_upperBound_permRatio_iff_prefixSum_le (hST0 : MultisetUnionEq kI I I' kJ J J') :
    (∃ M : ℝ, ∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyPositive → permRatio kI I I' kJ J J' x ≤ M) ↔
      ∀ i j : Fin n,
        prefixSum (seqDiagExpMatrix kI I I') i j ≤ prefixSum (seqDiagExpMatrix kJ J J') i j :=
  ⟨prefixSum_le_of_exists_upperBound_permRatio, fun hCD ↦
    ⟨∏ a : Fin r, ((kI a).factorial : ℝ),
      fun _ hx ↦ permRatio_le_prod_factorial_of_prefixSum_le hST0 hCD hx⟩⟩

/-- Under `MultisetUnionEq`, the image of `TP_n` under `permRatio` is `BddAbove` iff
`prefixSum (seqDiagExpMatrix kI I I') ≤ prefixSum (seqDiagExpMatrix kJ J J')` entrywise. -/
theorem permRatio_bddAbove_iff_prefixSum_le (hST0 : MultisetUnionEq kI I I' kJ J J') :
    BddAbove (permRatio kI I I' kJ J J' ''
        {x : Matrix (Fin n) (Fin n) ℝ | x.IsTotallyPositive}) ↔
      ∀ i j : Fin n,
        prefixSum (seqDiagExpMatrix kI I I') i j ≤ prefixSum (seqDiagExpMatrix kJ J J') i j := by
  rw [← exists_upperBound_permRatio_iff_prefixSum_le hST0]
  exact ⟨fun ⟨M, hM⟩ ↦ ⟨M, fun x hx ↦ hM ⟨x, hx, rfl⟩⟩,
    fun ⟨M, hM⟩ ↦ ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hM x hx⟩⟩

/-- Equality `seqDiagExpMatrix kI I I' = seqDiagExpMatrix kJ J J'` implies `MultisetUnionEq`. -/
theorem multisetUnionEq_of_seqDiagExpMatrix_eq
    (hCD : seqDiagExpMatrix kI I I' = seqDiagExpMatrix kJ J J') :
    MultisetUnionEq kI I I' kJ J J' := by
  have hC := hasMarginals_seqDiagExpMatrix kI I I'
  have hD := hasMarginals_seqDiagExpMatrix kJ J J'
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hr : ∑ j, seqDiagExpMatrix kI I I' i j = ∑ j, seqDiagExpMatrix kJ J J' i j := by rw [hCD]
    simpa only [multisetMultiplicity_multisetSeqUnion] using
      (hC.row_sum i).symm.trans (hr.trans (hD.row_sum i))
  · have hc : ∑ i, seqDiagExpMatrix kI I I' i j = ∑ i, seqDiagExpMatrix kJ J J' i j := by rw [hCD]
    simpa only [multisetMultiplicity_multisetSeqUnion] using
      (hC.col_sum j).symm.trans (hc.trans (hD.col_sum j))
end Theorem33Implicit

section Theorem33Explicit
variable {n r q : ℕ} (kI : Fin r → ℕ) (I I' : ∀ a : Fin r, Fin (kI a) →o Fin n)
  (kJ : Fin q → ℕ) (J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n)

/-- Unconditional upper-boundedness characterization of `permRatio` on `TP_n`. -/
theorem permRatio_bddAbove_iff :
    BddAbove (permRatio kI I I' kJ J J' ''
        {x : Matrix (Fin n) (Fin n) ℝ | x.IsTotallyPositive}) ↔
      MultisetUnionEq kI I I' kJ J J' ∧ ∀ i j : Fin n,
        prefixSum (seqDiagExpMatrix kI I I') i j ≤ prefixSum (seqDiagExpMatrix kJ J J') i j := by
  refine ⟨fun hbdd ↦ ?_, fun ⟨hST0, hCD⟩ ↦ (permRatio_bddAbove_iff_prefixSum_le hST0).mpr hCD⟩
  have hST0 := multisetUnionEq_of_bddAbove_image_permRatio hbdd
  exact ⟨hST0, (permRatio_bddAbove_iff_prefixSum_le hST0).mp hbdd⟩

/-- Unconditional positive-lower-bound characterization of `permRatio` on `TP_n`. -/
theorem permRatio_pos_lowerBound_iff :
    (∃ m : ℝ, 0 < m ∧ ∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyPositive → m ≤ permRatio kI I I' kJ J J' x) ↔
      MultisetUnionEq kI I I' kJ J J' ∧ ∀ i j : Fin n,
        prefixSum (seqDiagExpMatrix kJ J J') i j ≤ prefixSum (seqDiagExpMatrix kI I I') i j := by
  refine ⟨fun hlow ↦ ?_, fun ⟨hST0, hDC⟩ ↦ ?_⟩
  · obtain ⟨m, hm, hle⟩ := hlow
    refine ⟨multisetUnionEq_of_pos_lowerBound_permRatio ⟨m, hm, hle⟩,
      prefixSum_le_of_exists_upperBound_permRatio ⟨m⁻¹, fun x hx ↦ ?_⟩⟩
    rw [← permRatio_inv]; exact inv_anti₀ hm (hle x hx)
  · let Pfact : ℝ := ∏ b : Fin q, ((kJ b).factorial : ℝ)
    have hPfact : 0 < Pfact := Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    refine ⟨Pfact⁻¹, inv_pos.mpr hPfact, fun x hx ↦ ?_⟩
    have hinv_le : (permRatio kI I I' kJ J J' x)⁻¹ ≤ Pfact := by
      rw [permRatio_inv]; exact permRatio_le_prod_factorial_of_prefixSum_le hST0.symm hDC hx
    simpa only [inv_inv] using
      inv_anti₀ (inv_pos.mpr (permRatio_pos_of_isTotallyPositive kI I I' kJ J J' hx)) hinv_le

/-- `permRatio` is both bounded above and bounded below by a positive constant on `TP_n` iff
`seqDiagExpMatrix kI I I' = seqDiagExpMatrix kJ J J'`. -/
theorem permRatio_bddAbove_and_pos_lowerBound_iff :
    (BddAbove (permRatio kI I I' kJ J J' ''
        {x : Matrix (Fin n) (Fin n) ℝ | x.IsTotallyPositive}) ∧
      (∃ m : ℝ, 0 < m ∧ ∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyPositive → m ≤ permRatio kI I I' kJ J J' x)) ↔
      seqDiagExpMatrix kI I I' = seqDiagExpMatrix kJ J J' := by
  rw [permRatio_bddAbove_iff, permRatio_pos_lowerBound_iff]
  refine ⟨fun ⟨⟨_, hCD⟩, ⟨_, hDC⟩⟩ ↦ prefixSum_injective (Matrix.ext fun i j ↦
      le_antisymm (hCD i j) (hDC i j)), fun hEq ↦ ?_⟩
  have hST0 := multisetUnionEq_of_seqDiagExpMatrix_eq hEq
  exact ⟨⟨hST0, fun _ _ ↦ by rw [hEq]⟩, ⟨hST0, fun _ _ ↦ by rw [hEq]⟩⟩
end Theorem33Explicit

/-! ### 4. Corollaries 3.4–3.5, the `4 × 4` example, and Koteljanskii permanent ratios -/

section Cor34
variable {n r q : ℕ} {kI : Fin r → ℕ} {I I' : ∀ a : Fin r, Fin (kI a) →o Fin n}
  {kJ : Fin q → ℕ} {J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n}

/-- When `seqDiagExpMatrix kI I I' = seqDiagExpMatrix kJ J J'`, any totally nonnegative matrix `x`
with `permSeqProd kJ J J' x ≠ 0` obeys `1 / ∏ b, (kJ b)! ≤ permRatio x ≤ ∏ a, (kI a)!`. -/
theorem permRatio_bounds_of_seqDiagExpMatrix_eq_of_isTotallyNonneg
    (hCD : seqDiagExpMatrix kI I I' = seqDiagExpMatrix kJ J J')
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyNonneg) (hden : permSeqProd kJ J J' x ≠ 0) :
    (1 : ℝ) / (∏ b : Fin q, ((kJ b).factorial : ℝ)) ≤ permRatio kI I I' kJ J J' x ∧
      permRatio kI I I' kJ J J' x ≤ ∏ a : Fin r, ((kI a).factorial : ℝ) := by
  have hST0 := multisetUnionEq_of_seqDiagExpMatrix_eq hCD
  refine ⟨?_, permRatio_le_prod_factorial_of_isTotallyNonneg hST0 (fun _ _ ↦ by rw [hCD]) hx hden⟩
  have hden_pos := lt_of_le_of_ne (permSeqProd_nonneg_of_isTotallyNonneg kJ J J' hx) hden.symm
  have hPfact : 0 < (∏ b : Fin q, ((kJ b).factorial : ℝ)) :=
    Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hbI := (permSeqProd_bounds_of_isTotallyNonneg kI I I' hx).1
  rw [hCD] at hbI
  rw [permRatio_apply, div_le_div_iff₀ hPfact hden_pos, one_mul, mul_comm (permSeqProd kI I I' x)]
  exact (permSeqProd_bounds_of_isTotallyNonneg kJ J J' hx).2.trans
    (mul_le_mul_of_nonneg_left hbI hPfact.le)

/-- When `seqDiagExpMatrix kI I I' = seqDiagExpMatrix kJ J J'`, every totally positive matrix `x`
satisfies `1 / ∏ b, (kJ b)! ≤ permRatio kI I I' kJ J J' x ≤ ∏ a, (kI a)!`. -/
theorem permRatio_bounds_of_seqDiagExpMatrix_eq
    (hCD : seqDiagExpMatrix kI I I' = seqDiagExpMatrix kJ J J')
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyPositive) :
    (1 : ℝ) / (∏ b : Fin q, ((kJ b).factorial : ℝ)) ≤ permRatio kI I I' kJ J J' x ∧
      permRatio kI I I' kJ J J' x ≤ ∏ a : Fin r, ((kI a).factorial : ℝ) :=
  permRatio_bounds_of_seqDiagExpMatrix_eq_of_isTotallyNonneg hCD hx.isTotallyNonneg
    (permSeqProd_pos_of_isTotallyPositive kJ J J' hx).ne'
end Cor34

/-- Realization of `fourByFourExampleRatio` as an instance of `permRatio`. -/
theorem fourByFourExampleRatio_eq_permRatio (x : Matrix (Fin 4) (Fin 4) ℝ) :
    fourByFourExampleRatio x =
      permRatio (fun _ : Fin 2 ↦ 2)
        ![⟨![0, 1], fun a b h ↦ by revert a b h; decide⟩,
          ⟨![2, 3], fun a b h ↦ by revert a b h; decide⟩]
        ![⟨![2, 3], fun a b h ↦ by revert a b h; decide⟩,
          ⟨![0, 1], fun a b h ↦ by revert a b h; decide⟩]
        (fun _ : Fin 4 ↦ 1) (fun b ↦ OrderHom.const (Fin 1) b)
        (fun b ↦ OrderHom.const (Fin 1) (![2, 3, 0, 1] b)) x := by
  have h1 (i j : Fin 4) :
      (x.submatrix (OrderHom.const (Fin 1) i) (OrderHom.const (Fin 1) j)).permanent = x i j := by
    simp [Matrix.permanent]
  rw [fourByFourExampleRatio_def, permRatio_apply, permSeqProd_apply, permSeqProd_apply,
    Fin.prod_univ_two, Fin.prod_univ_four, h1, h1, h1, h1]; rfl

/-- Both numerator and denominator exponent matrices of `fourByFourExampleRatio` equal the
`4 × 4` block-swap permutation matrix. -/
theorem seqDiagExpMatrix_fourByFourExample :
    seqDiagExpMatrix (fun _ : Fin 2 ↦ 2)
        ![⟨![0, 1], fun a b h ↦ by revert a b h; decide⟩,
          ⟨![2, 3], fun a b h ↦ by revert a b h; decide⟩]
        ![⟨![2, 3], fun a b h ↦ by revert a b h; decide⟩,
          ⟨![0, 1], fun a b h ↦ by revert a b h; decide⟩] =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]] ∧
    seqDiagExpMatrix (fun _ : Fin 4 ↦ 1) (fun b ↦ OrderHom.const (Fin 1) b)
        (fun b ↦ OrderHom.const (Fin 1) (![2, 3, 0, 1] b)) =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 0]] := by
  refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · rw [seqDiagExpMatrix_apply, Fin.sum_univ_two, Matrix.of_apply]; revert i j; decide
  · rw [seqDiagExpMatrix_apply, Fin.sum_univ_four, Matrix.of_apply]; revert i j; decide

/-- On every real totally positive `4 × 4` matrix `x`, `1 ≤ fourByFourExampleRatio x ≤ 4`. -/
theorem fourByFourExampleRatio_bounds {x : Matrix (Fin 4) (Fin 4) ℝ} (hx : x.IsTotallyPositive) :
    1 ≤ fourByFourExampleRatio x ∧ fourByFourExampleRatio x ≤ 4 := by
  rw [fourByFourExampleRatio_eq_permRatio]
  have hb := permRatio_bounds_of_seqDiagExpMatrix_eq
    (seqDiagExpMatrix_fourByFourExample.1.trans seqDiagExpMatrix_fourByFourExample.2.symm) hx
  have hlow : (1 : ℝ) / (∏ _ : Fin 4, ((1 : ℕ).factorial : ℝ)) = 1 := by norm_num [Nat.factorial]
  have hupp : (∏ _ : Fin 2, ((2 : ℕ).factorial : ℝ)) = 4 := by norm_num [Nat.factorial]
  rwa [hlow, hupp] at hb

/-- For principal submatrices `(I a, I a)`, `seqDiagExpMatrix k I I` is the diagonal matrix of
combined multiplicities `∑ a, multisetMultiplicity (I a) i`. -/
theorem seqDiagExpMatrix_principal_eq_diagonal {n m : ℕ} (k : Fin m → ℕ)
    (I : ∀ a : Fin m, Fin (k a) →o Fin n) :
    seqDiagExpMatrix k I I =
      Matrix.diagonal fun i ↦ ∑ a : Fin m, multisetMultiplicity (I a) i := by
  ext i j; rw [seqDiagExpMatrix_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [multisetMultiplicity_def]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)

section Cor35
variable {n r q : ℕ} (kI : Fin r → ℕ) (I : ∀ a : Fin r, Fin (kI a) →o Fin n)
  (kJ : Fin q → ℕ) (J : ∀ b : Fin q, Fin (kJ b) →o Fin n)

/-- For principal submatrix sequences, `seqDiagExpMatrix kI I I = seqDiagExpMatrix kJ J J` iff
`MultisetUnionEq kI I I kJ J J`. -/
theorem seqDiagExpMatrix_principal_eq_iff :
    seqDiagExpMatrix kI I I = seqDiagExpMatrix kJ J J ↔ MultisetUnionEq kI I I kJ J J := by
  refine ⟨multisetUnionEq_of_seqDiagExpMatrix_eq, fun h ↦ ?_⟩
  rw [seqDiagExpMatrix_principal_eq_diagonal, seqDiagExpMatrix_principal_eq_diagonal]
  congr 1; funext i; exact h.1 i

/-- Three-way equivalence for principal permanent ratios on `TP_n`: upper boundedness, positive
lower boundedness, and `MultisetUnionEq kI I I kJ J J` are mutually equivalent. -/
theorem permRatio_principal_tfae :
    [ BddAbove (permRatio kI I I kJ J J ''
        {x : Matrix (Fin n) (Fin n) ℝ | x.IsTotallyPositive}),
      ∃ m : ℝ, 0 < m ∧ ∀ x : Matrix (Fin n) (Fin n) ℝ,
        x.IsTotallyPositive → m ≤ permRatio kI I I kJ J J x,
      MultisetUnionEq kI I I kJ J J ].TFAE := by
  have hboth (hST0 : MultisetUnionEq kI I I kJ J J) :=
    (permRatio_bddAbove_and_pos_lowerBound_iff kI I I kJ J J).mpr
      ((seqDiagExpMatrix_principal_eq_iff kI I kJ J).mpr hST0)
  refine List.tfae_of_forall (b := MultisetUnionEq kI I I kJ J J) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨⟨multisetUnionEq_of_bddAbove_image_permRatio, fun h ↦ (hboth h).1⟩,
    ⟨multisetUnionEq_of_pos_lowerBound_permRatio, fun h ↦ (hboth h).2⟩, trivial⟩
end Cor35

section Cor35Bounds
variable {n r q : ℕ} {kI : Fin r → ℕ} {I : ∀ a : Fin r, Fin (kI a) →o Fin n}
  {kJ : Fin q → ℕ} {J : ∀ b : Fin q, Fin (kJ b) →o Fin n}

/-- On totally nonnegative `x` with `permSeqProd kJ J J x ≠ 0`, a principal permanent ratio
satisfying `MultisetUnionEq kI I I kJ J J` obeys the two-sided factorial bounds. -/
theorem permRatio_principal_bounds_of_isTotallyNonneg (hST0 : MultisetUnionEq kI I I kJ J J)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyNonneg) (hden : permSeqProd kJ J J x ≠ 0) :
    (1 : ℝ) / (∏ b : Fin q, ((kJ b).factorial : ℝ)) ≤ permRatio kI I I kJ J J x ∧
      permRatio kI I I kJ J J x ≤ ∏ a : Fin r, ((kI a).factorial : ℝ) :=
  permRatio_bounds_of_seqDiagExpMatrix_eq_of_isTotallyNonneg
    ((seqDiagExpMatrix_principal_eq_iff kI I kJ J).mpr hST0) hx hden

/-- For principal submatrix ratios satisfying `MultisetUnionEq kI I I kJ J J`, every totally
positive matrix `x` obeys `1 / ∏ b, (kJ b)! ≤ permRatio kI I I kJ J J x ≤ ∏ a, (kI a)!`. -/
theorem permRatio_principal_bounds (hST0 : MultisetUnionEq kI I I kJ J J)
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyPositive) :
    (1 : ℝ) / (∏ b : Fin q, ((kJ b).factorial : ℝ)) ≤ permRatio kI I I kJ J J x ∧
      permRatio kI I I kJ J J x ≤ ∏ a : Fin r, ((kI a).factorial : ℝ) :=
  permRatio_bounds_of_seqDiagExpMatrix_eq
    ((seqDiagExpMatrix_principal_eq_iff kI I kJ J).mpr hST0) hx
end Cor35Bounds

/-- Cardinality sequence `(A.card, B.card)` for a pair of subsets `A, B ⊆ Fin n`. -/
@[expose] def kotelPairSizes {n : ℕ} (A B : Finset (Fin n)) : Fin 2 → ℕ
  | 0 => A.card
  | 1 => B.card
theorem kotelPairSizes_def {n : ℕ} (A B : Finset (Fin n)) :
    kotelPairSizes A B = fun a : Fin 2 ↦ match a with | 0 => A.card | 1 => B.card := by rfl
@[simp, grind =] theorem kotelPairSizes_zero {n : ℕ} (A B : Finset (Fin n)) :
    kotelPairSizes A B 0 = A.card := by rfl
@[simp, grind =] theorem kotelPairSizes_one {n : ℕ} (A B : Finset (Fin n)) :
    kotelPairSizes A B 1 = B.card := by rfl

/-- Ordered-multiset pair `(ofFinset A, ofFinset B)` for `A, B ⊆ Fin n`. -/
@[expose] def kotelPairSeq {n : ℕ} (A B : Finset (Fin n)) :
    ∀ a : Fin 2, Fin (kotelPairSizes A B a) →o Fin n
  | 0 => ofFinset A
  | 1 => ofFinset B
theorem kotelPairSeq_def {n : ℕ} (A B : Finset (Fin n)) :
    kotelPairSeq A B = fun a : Fin 2 ↦ match a with | 0 => ofFinset A | 1 => ofFinset B := by rfl

private lemma multisetUnionEq_koteljanskii {n : ℕ} (I J : Finset (Fin n)) :
    MultisetUnionEq (kotelPairSizes I J) (kotelPairSeq I J) (kotelPairSeq I J)
      (kotelPairSizes (I ∪ J) (I ∩ J)) (kotelPairSeq (I ∪ J) (I ∩ J))
      (kotelPairSeq (I ∪ J) (I ∩ J)) := by
  have hrow (i : Fin n) : (∑ a : Fin 2, multisetMultiplicity (kotelPairSeq I J a) i) =
      ∑ b : Fin 2, multisetMultiplicity (kotelPairSeq (I ∪ J) (I ∩ J) b) i := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change multisetMultiplicity (ofFinset I) i + multisetMultiplicity (ofFinset J) i =
      multisetMultiplicity (ofFinset (I ∪ J)) i + multisetMultiplicity (ofFinset (I ∩ J)) i
    simp only [multisetMultiplicity_ofFinset, Finset.mem_union, Finset.mem_inter]
    by_cases hiI : i ∈ I <;> by_cases hiJ : i ∈ J <;> simp [hiI, hiJ]
  exact ⟨hrow, hrow⟩

private lemma permSeqProd_kotelPairSeq {n : ℕ} (A B : Finset (Fin n))
    (x : Matrix (Fin n) (Fin n) ℝ) :
    permSeqProd (kotelPairSizes A B) (kotelPairSeq A B) (kotelPairSeq A B) x =
      (x.submatrix (A.orderEmbOfFin rfl) (A.orderEmbOfFin rfl)).permanent *
        (x.submatrix (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl)).permanent := by
  have hcoe (S : Finset (Fin n)) : (ofFinset S : Fin S.card → Fin n) = S.orderEmbOfFin rfl :=
    funext (ofFinset_apply S)
  rw [permSeqProd_apply, Fin.prod_univ_two]
  change (x.submatrix (ofFinset A) (ofFinset A)).permanent *
    (x.submatrix (ofFinset B) (ofFinset B)).permanent = _
  rw [hcoe A, hcoe B]

/-- For any `I, J ⊆ Fin n`, both Koteljanskii diagonal exponent matrices equal the diagonal matrix
of multiplicities in `multisetUnion (ofFinset I) (ofFinset J)`. -/
theorem seqDiagExpMatrix_koteljanskii {n : ℕ} (I J : Finset (Fin n)) :
    seqDiagExpMatrix (kotelPairSizes I J) (kotelPairSeq I J) (kotelPairSeq I J) =
        Matrix.diagonal
          (fun i ↦ multisetMultiplicity (multisetUnion (ofFinset I) (ofFinset J)) i) ∧
      seqDiagExpMatrix (kotelPairSizes (I ∪ J) (I ∩ J)) (kotelPairSeq (I ∪ J) (I ∩ J))
          (kotelPairSeq (I ∪ J) (I ∩ J)) =
        Matrix.diagonal
          (fun i ↦ multisetMultiplicity (multisetUnion (ofFinset I) (ofFinset J)) i) := by
  have h1 : seqDiagExpMatrix (kotelPairSizes I J) (kotelPairSeq I J) (kotelPairSeq I J) =
      Matrix.diagonal
        (fun i ↦ multisetMultiplicity (multisetUnion (ofFinset I) (ofFinset J)) i) := by
    rw [seqDiagExpMatrix_principal_eq_diagonal]; congr 1; funext i; rw [Fin.sum_univ_two]
    change multisetMultiplicity (ofFinset I) i + multisetMultiplicity (ofFinset J) i = _; simp
  exact ⟨h1, ((seqDiagExpMatrix_principal_eq_iff _ _ _ _).mpr
    (multisetUnionEq_koteljanskii I J)).symm.trans h1⟩

/-- Two-sided factorial bounds on the permanental Koteljanskii ratio for any real totally
nonnegative matrix `x` with nonzero denominator. -/
theorem koteljanskii_permRatio_bounds_of_isTotallyNonneg {n : ℕ} (I J : Finset (Fin n))
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyNonneg)
    (hden : (x.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
        (x.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent ≠ 0) :
    (1 : ℝ) / (((I ∪ J).card.factorial : ℝ) * ((I ∩ J).card.factorial : ℝ)) ≤
        ((x.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
            (x.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent) /
          ((x.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
            (x.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent) ∧
      ((x.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
            (x.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent) /
          ((x.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
            (x.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent) ≤
        (I.card.factorial : ℝ) * (J.card.factorial : ℝ) := by
  simpa only [permRatio_apply, permSeqProd_kotelPairSeq, Fin.prod_univ_two, kotelPairSizes_zero,
    kotelPairSizes_one] using
    permRatio_principal_bounds_of_isTotallyNonneg (multisetUnionEq_koteljanskii I J) hx
      (by rwa [permSeqProd_kotelPairSeq])

/-- Two-sided factorial bounds on the permanental Koteljanskii ratio for all subsets
`I, J ⊆ Fin n` and all real totally positive `n × n` matrices `x`. -/
theorem koteljanskii_permRatio_bounds {n : ℕ} (I J : Finset (Fin n))
    {x : Matrix (Fin n) (Fin n) ℝ} (hx : x.IsTotallyPositive) :
    (1 : ℝ) / (((I ∪ J).card.factorial : ℝ) * ((I ∩ J).card.factorial : ℝ)) ≤
        ((x.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
            (x.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent) /
          ((x.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
            (x.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent) ∧
      ((x.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl)).permanent *
            (x.submatrix (J.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)).permanent) /
          ((x.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent *
            (x.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent) ≤
        (I.card.factorial : ℝ) * (J.card.factorial : ℝ) := by
  simpa only [permRatio_apply, permSeqProd_kotelPairSeq, Fin.prod_univ_two, kotelPairSizes_zero,
    kotelPairSizes_one] using permRatio_principal_bounds (multisetUnionEq_koteljanskii I J) hx

/-- For `n = 3`, `I = {0, 1}`, and `J = {1, 2}`, both Koteljanskii diagonal exponent matrices `C`
and `D` equal `diag(1, 2, 1)`. -/
theorem seqDiagExpMatrix_threeByThreeKotel :
    let I : Finset (Fin 3) := {0, 1}; let J : Finset (Fin 3) := {1, 2}
    seqDiagExpMatrix (kotelPairSizes I J) (kotelPairSeq I J) (kotelPairSeq I J) =
        Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 1]] ∧
      seqDiagExpMatrix (kotelPairSizes (I ∪ J) (I ∩ J)) (kotelPairSeq (I ∪ J) (I ∩ J))
          (kotelPairSeq (I ∪ J) (I ∩ J)) =
        Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 1]] := by
  dsimp only
  have hdiag : Matrix.diagonal (fun i : Fin 3 ↦ multisetMultiplicity
      (multisetUnion (ofFinset ({0, 1} : Finset (Fin 3)))
        (ofFinset ({1, 2} : Finset (Fin 3)))) i) =
      Matrix.of ![![1, 0, 0], ![0, 2, 0], ![0, 0, 1]] := by
    ext i j; simp only [Matrix.diagonal_apply, multisetMultiplicity_multisetUnion,
      multisetMultiplicity_ofFinset, Matrix.of_apply]; revert i j; decide
  obtain ⟨h1, h2⟩ := seqDiagExpMatrix_koteljanskii ({0, 1} : Finset (Fin 3)) {1, 2}
  exact ⟨h1.trans hdiag, h2.trans hdiag⟩

private lemma permanent_orderEmbOfFin_eq {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    {f : Fin k → Fin n} (hmem : ∀ a : Fin k, f a ∈ S) (hmono : StrictMono f)
    (x : Matrix (Fin n) (Fin n) ℝ) :
    (x.submatrix (S.orderEmbOfFin rfl) (S.orderEmbOfFin rfl)).permanent =
      (x.submatrix f f).permanent := by
  subst hS; rw [← S.orderEmbOfFin_unique rfl hmem hmono]

/-- Factorial bounds `1 / 6 ≤ threeByThreeKotelRatio x ≤ 4` on `TP_3` obtained by specializing
`koteljanskii_permRatio_bounds` to `I = {0, 1}` and `J = {1, 2}`. -/
theorem threeByThreeKotelRatio_corollary_bounds {x : Matrix (Fin 3) (Fin 3) ℝ}
    (hx : x.IsTotallyPositive) :
    (1 / 6 : ℝ) ≤ threeByThreeKotelRatio x ∧ threeByThreeKotelRatio x ≤ 4 := by
  let I : Finset (Fin 3) := {0, 1}; let J : Finset (Fin 3) := {1, 2}
  have hb := koteljanskii_permRatio_bounds I J hx
  have hI := permanent_orderEmbOfFin_eq I (by decide) (f := ![0, 1]) (by decide) (by decide) x
  have hJ := permanent_orderEmbOfFin_eq J (by decide) (f := ![1, 2]) (by decide) (by decide) x
  have hU : (x.submatrix ((I ∪ J).orderEmbOfFin rfl) ((I ∪ J).orderEmbOfFin rfl)).permanent =
      x.permanent := by
    simpa using permanent_orderEmbOfFin_eq (I ∪ J) (by decide) (f := id) (by decide) (by decide) x
  have hN : (x.submatrix ((I ∩ J).orderEmbOfFin rfl) ((I ∩ J).orderEmbOfFin rfl)).permanent =
      x 1 1 := by
    rw [permanent_orderEmbOfFin_eq (I ∩ J) (by decide) (f := fun _ : Fin 1 ↦ 1)
      (by decide) (by decide) x]; simp [Matrix.permanent]
  rw [hI, hJ, hU, hN, show (I ∪ J).card = 3 by decide, show (I ∩ J).card = 1 by decide,
    show I.card = 2 by decide, show J.card = 2 by decide, ← threeByThreeKotelRatio_def] at hb
  norm_num [Nat.factorial] at hb; exact hb

end Papers.arxiv_2406_00963
