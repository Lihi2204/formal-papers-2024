module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Bensliman, Ameur Yagoub, Kamel
   Toumache, "Product of rectangular Toeplitz (Hankel) matrices", arXiv:2403.10062 (v1),
   https://arxiv.org/abs/2403.10062. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10062.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Displacement Operator Identities for Asymmetric Toeplitz Matrices

This module establishes the displacement reconstruction identity, rank-one outer product
characterization, and product displacement formulas from Section 2 and Section 3 (Lemma 2.5) of
Bensliman, Yagoub, and Toumache (`arXiv:2403.10062v1`):

- **Telescoping displacement recovery**: `eq_sum_lowerShift_pow_displacement` and
  `displacement_eq_zero_iff`.
- **Rank-one outer product equality (`Lemma 2.2`)**: `rankOne_eq_rankOne_iff`,
  `rankOne_eq_rankOne_iff_extended`, and border/interior splitting
  `rankOne_sub_add_border_eq_zero_iff`.
- **Displacement characterization (`Lemma 2.1`)**:
  `displacement_asymToeplitz0`, `displacement_rectEye`, and `isAsymToeplitz_iff_displacement`.
- **Shift, basis, and rectangular identity relations (`Lemma 2.3`)**: all
  seven structural identities `(1)`–`(7)`.
- **Product displacement expansions (`Lemma 2.4`, `\label{Lemma 2.4}` and `Lemma 2.5`)**:
  `displacement_mul` and the displacement formulas for `I_{n × m} B₀`,
  `A₀ I_{m × l}`, and `I_{n × m} I_{m × l}`.

## Main declarations

- `Papers.arxiv_2403_10062.eq_sum_lowerShift_pow_displacement`,
  `Papers.arxiv_2403_10062.displacement_eq_zero_iff`.
- `Papers.arxiv_2403_10062.rankOne_eq_rankOne_iff`,
  `Papers.arxiv_2403_10062.rankOne_eq_rankOne_iff_extended`,
  `Papers.arxiv_2403_10062.rankOne_sub_add_border_eq_zero_iff`.
- `Papers.arxiv_2403_10062.isAsymToeplitz_iff_displacement`,
  `Papers.arxiv_2403_10062.displacement_asymToeplitz0`,
  `Papers.arxiv_2403_10062.displacement_rectEye`.
- `Papers.arxiv_2403_10062.displacement_mul`,
  `Papers.arxiv_2403_10062.displacement_rectEye_mul_asymToeplitz0_of_le`,
  `Papers.arxiv_2403_10062.displacement_rectEye_mul_asymToeplitz0_of_lt`,
  `Papers.arxiv_2403_10062.displacement_asymToeplitz0_mul_rectEye_of_le`,
  `Papers.arxiv_2403_10062.displacement_asymToeplitz0_mul_rectEye_of_lt`,
  `Papers.arxiv_2403_10062.displacement_rectEye_mul_rectEye_of_lt_min`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.10062v1`), Section 2
(`Preliminaries`, lines 155–354) and Section 3 (`Lemma 2.5`, lines 358–415).

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2403_10062

open Matrix Complex

/-! ### 1. Telescoping Displacement Reconstruction (Section 2, unnumbered Lemma) -/

private lemma sum_range_lowerShift_pow_displacement {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (k : ℕ) :
    (∑ i ∈ Finset.range k, lowerShift n ^ i * displacement A * (lowerShift m ^ i)ᴴ) =
      A - lowerShift n ^ k * A * (lowerShift m ^ k)ᴴ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [displacement_def, Matrix.mul_sub, Matrix.sub_mul, pow_succ,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
    exact sub_add_sub_cancel A _ _

/-- Every rectangular matrix `A : Matrix (Fin n) (Fin m) ℂ` is recovered from its displacement
`Δ A` by `A = ∑_{i=0}^{min(n, m) - 1} S_n^i (Δ A) (S_m^i)ᴴ` (Section 2, unnumbered Lemma). -/
theorem eq_sum_lowerShift_pow_displacement {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    A = ∑ i ∈ Finset.range (min n m),
      lowerShift n ^ i * displacement A * (lowerShift m ^ i)ᴴ := by
  rw [sum_range_lowerShift_pow_displacement]
  by_cases hnm : n ≤ m
  · simp [hnm]
  · have hmin : min n m = m := by omega
    simp [hmin]

/-- A rectangular matrix vanishes if and only if its displacement vanishes. -/
theorem displacement_eq_zero_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    displacement A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ displacement_zero n m⟩
  rw [eq_sum_lowerShift_pow_displacement A, h]
  simp

/-! ### 2. Rank-One Outer Product Algebra and Lemma 2.2 -/

/-- Left multiplication of `rankOne x y` by a matrix `M`. -/
theorem mul_rankOne {l n m : ℕ} (M : Matrix (Fin l) (Fin n) ℂ) (x : Fin n → ℂ) (y : Fin m → ℂ) :
    M * rankOne x y = rankOne (M *ᵥ x) y := by
  rw [rankOne_def, rankOne_def, Matrix.mul_vecMulVec]

/-- Right multiplication of `rankOne x y` by a matrix `M`. -/
theorem rankOne_mul {n m l : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) (M : Matrix (Fin m) (Fin l) ℂ) :
    rankOne x y * M = rankOne x (Mᴴ *ᵥ y) := by
  ext i j
  simp only [rankOne_apply, Matrix.mul_apply, mulVec, dotProduct, conjTranspose_apply,
    star_sum, star_mul', star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Product of two rank-one outer products:
`(x₁ ⊗ y₁) * (x₂ ⊗ y₂) = (∑ k, x₂ k * star (y₁ k)) • (x₁ ⊗ y₂)`. -/
theorem rankOne_mul_rankOne {n m l : ℕ} (x₁ : Fin n → ℂ) (y₁ : Fin m → ℂ)
    (x₂ : Fin m → ℂ) (y₂ : Fin l → ℂ) :
    rankOne x₁ y₁ * rankOne x₂ y₂ = (∑ k, x₂ k * star (y₁ k)) • rankOne x₁ y₂ := by
  ext i j
  simp only [rankOne_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- `rankOne x y = 0` if and only if `x = 0` or `y = 0`. -/
theorem rankOne_eq_zero_iff {n m : ℕ} (x : Fin n → ℂ) (y : Fin m → ℂ) :
    rankOne x y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      ext j
      have hij := congrFun (congrFun h i₀) j
      simp only [rankOne_apply, Matrix.zero_apply, mul_eq_zero, star_eq_zero] at hij
      exact hij.resolve_left hi₀
  · rintro (rfl | rfl) <;> ext i j <;> simp [rankOne_apply]

/-- **Lemma 2.2**: Equality of two rank-one outer products `x ⊗ y = x' ⊗ y'` holds
if and only if either both are zero (`(x = 0 ∨ y = 0) ∧ (x' = 0 ∨ y' = 0)`) or there exists a
nonzero scalar `λ ∈ ℂˣ` such that `x = λ • x'` and `star λ • y = y'`. -/
theorem rankOne_eq_rankOne_iff {n m : ℕ} (x x' : Fin n → ℂ) (y y' : Fin m → ℂ) :
    rankOne x y = rankOne x' y' ↔
      ((x = 0 ∨ y = 0) ∧ (x' = 0 ∨ y' = 0)) ∨
        ∃ lam : ℂ, lam ≠ 0 ∧ x = lam • x' ∧ star lam • y = y' := by
  constructor
  · intro h
    by_cases h0 : x = 0 ∨ y = 0
    · left
      refine ⟨h0, ?_⟩
      rw [← rankOne_eq_zero_iff, ← h, rankOne_eq_zero_iff]
      exact h0
    · push Not at h0
      obtain ⟨hx, hy⟩ := h0
      have h0' : rankOne x' y' ≠ 0 := by
        rw [← h, ne_eq, rankOne_eq_zero_iff]
        push Not; exact ⟨hx, hy⟩
      rw [ne_eq, rankOne_eq_zero_iff] at h0'
      push Not at h0'
      obtain ⟨hx', hy'⟩ := h0'
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx'
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy'
      have hsj₀ : star (y' j₀) ≠ 0 := star_ne_zero.mpr hj₀
      have h_eval0 := congrFun (congrFun h i₀) j₀
      simp only [rankOne_apply] at h_eval0
      have hxi₀ : x i₀ ≠ 0 := by
        intro hzero
        simp only [hzero, zero_mul] at h_eval0
        exact mul_ne_zero hi₀ hsj₀ h_eval0.symm
      right
      refine ⟨x i₀ / x' i₀, div_ne_zero hxi₀ hi₀, ?_, ?_⟩
      · ext i
        have h_eval := congrFun (congrFun h i) j₀
        simp only [rankOne_apply, Pi.smul_apply, smul_eq_mul] at h_eval ⊢
        have h1 : x i * star (y' j₀) = (x i₀ / x' i₀ * x' i) * star (y' j₀) := by
          calc
            x i * star (y' j₀) = (x i / x' i₀) * (x' i₀ * star (y' j₀)) := by
              field_simp [hi₀]
              rw [mul_div_cancel_right₀ _ hi₀]
            _ = (x i / x' i₀) * (x i₀ * star (y j₀)) := by rw [← h_eval0]
            _ = (x i₀ / x' i₀) * (x i * star (y j₀)) := by ring
            _ = (x i₀ / x' i₀) * (x' i * star (y' j₀)) := by rw [h_eval]
            _ = (x i₀ / x' i₀ * x' i) * star (y' j₀) := by ring
        exact mul_right_cancel₀ hsj₀ h1
      · ext j
        have h_eval := congrFun (congrFun h i₀) j
        simp only [rankOne_apply, Pi.smul_apply, smul_eq_mul] at h_eval ⊢
        have hstar : star (x i₀ / x' i₀) * y j = y' j ↔
            (x i₀ / x' i₀) * star (y j) = star (y' j) := by
          rw [← star_inj, star_mul', star_star]
        rw [hstar]
        calc
          x i₀ / x' i₀ * star (y j) = (x i₀ * star (y j)) / x' i₀ := by ring
          _ = (x' i₀ * star (y' j)) / x' i₀ := by rw [h_eval]
          _ = star (y' j) := mul_div_cancel_left₀ _ hi₀
  · rintro (⟨h1, h2⟩ | ⟨lam, _, rfl, rfl⟩)
    · rw [(rankOne_eq_zero_iff x y).mpr h1, (rankOne_eq_zero_iff x' y').mpr h2]
    · ext i j
      simp only [rankOne_apply, Pi.smul_apply, smul_eq_mul, star_mul', star_star]
      ring

/-- **Lemma 2.2 (`\label{L1}`, extended complex plane `ℂ̂ = ℂ ∪ {∞}` form)**:
using `Option ℂ` (`some c` for `c ∈ ℂ` and `none` for `∞`), `x ⊗ y = x' ⊗ y'` iff either both are
zero or `x = λ x'` and `star λ • y = y'` for some `λ ∈ ℂ̂`. -/
theorem rankOne_eq_rankOne_iff_extended {n m : ℕ} (x x' : Fin n → ℂ) (y y' : Fin m → ℂ) :
    rankOne x y = rankOne x' y' ↔
      ((x = 0 ∨ y = 0) ∧ (x' = 0 ∨ y' = 0)) ∨
        ∃ lam : Option ℂ, match lam with
          | some c => x = c • x' ∧ star c • y = y'
          | none => x' = 0 ∧ y = 0 := by
  rw [rankOne_eq_rankOne_iff]
  constructor
  · rintro (h0 | ⟨lam, _, hx, hy⟩)
    · exact Or.inl h0
    · exact Or.inr ⟨some lam, hx, hy⟩
  · rintro (h0 | ⟨_ | c, hlam⟩)
    · exact Or.inl h0
    · left
      exact ⟨Or.inr hlam.2, Or.inl hlam.1⟩
    · by_cases hc : c = 0
      · subst hc
        left
        simp only [zero_smul, star_zero] at hlam
        exact ⟨Or.inl hlam.1, Or.inr hlam.2.symm⟩
      · exact Or.inr ⟨c, hc, hlam.1, hlam.2⟩

/-- Separating interior rank-one terms from first-row and first-column border terms:
when `u 0 = u' 0 = 0`, `v 0 = v' 0 = 0`, and `w₁ 0 = 0`, the combination
`u ⊗ v - u' ⊗ v' + w₁ ⊗ ε₀ + e₀ ⊗ w₂` vanishes iff `u ⊗ v = u' ⊗ v'`, `w₁ = 0`, and `w₂ = 0`. -/
theorem rankOne_sub_add_border_eq_zero_iff {n m : ℕ} [NeZero n] [NeZero m]
    {u u' w₁ : Fin n → ℂ} {v v' w₂ : Fin m → ℂ}
    (hu : u 0 = 0) (hv : v 0 = 0) (hu' : u' 0 = 0) (hv' : v' 0 = 0) (hw₁ : w₁ 0 = 0) :
    rankOne u v - rankOne u' v' + rankOne w₁ (stdBasis m 0) + rankOne (stdBasis n 0) w₂ = 0 ↔
      rankOne u v = rankOne u' v' ∧ w₁ = 0 ∧ w₂ = 0 := by
  have hr1 : rankOne (0 : Fin n → ℂ) (stdBasis m 0) = 0 :=
    (rankOne_eq_zero_iff 0 _).mpr (Or.inl rfl)
  have hr2 : rankOne (stdBasis n 0) (0 : Fin m → ℂ) = 0 :=
    (rankOne_eq_zero_iff _ 0).mpr (Or.inr rfl)
  constructor
  · intro h
    have hw2_eq : w₂ = 0 := by
      ext j
      have h0j := congrFun (congrFun h 0) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, rankOne_apply, hu, hu',
        hw₁, zero_mul, sub_self, stdBasis_apply, ↓reduceIte, one_mul, zero_add] at h0j
      exact star_eq_zero.mp h0j
    have hw1_eq : w₁ = 0 := by
      ext i
      by_cases hi : i = 0
      · subst hi; exact hw₁
      · have hi0 := congrFun (congrFun h i) 0
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, rankOne_apply, hv, hv',
          hw2_eq, Pi.zero_apply, star_zero, mul_zero, sub_self, stdBasis_apply, ↓reduceIte,
          star_one, mul_one, zero_add, add_zero] at hi0
        exact hi0
    refine ⟨?_, hw1_eq, hw2_eq⟩
    rw [hw1_eq, hw2_eq, hr1, hr2, add_zero, add_zero, sub_eq_zero] at h
    exact h
  · rintro ⟨huv, rfl, rfl⟩
    rw [huv, sub_self, hr1, hr2, add_zero, add_zero]

/-! ### 3. Shift Action on Standard Basis Vectors and Projection Identities -/

/-- `S_n *ᵥ e_i = e_{i + 1}` when `i + 1 < n`. -/
theorem lowerShift_mulVec_stdBasis_of_lt {n : ℕ} (i : Fin n) (hi : i.1 + 1 < n) :
    lowerShift n *ᵥ stdBasis n i = stdBasis n ⟨i.1 + 1, hi⟩ := by
  ext j
  simp only [mulVec, dotProduct, lowerShift_apply, stdBasis_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp [Fin.ext_iff]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ i))

/-- `S_n *ᵥ e_{n - 1} = 0` when `n ≥ 1`. -/
theorem lowerShift_mulVec_stdBasis_last {n : ℕ} [NeZero n] :
    lowerShift n *ᵥ stdBasis n ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ = 0 := by
  ext j
  simp only [mulVec, dotProduct, lowerShift_apply, stdBasis_apply, Pi.zero_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩]
  · have hj : j.1 < n := j.2
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    simp [show j.1 ≠ n - 1 + 1 by omega]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- `S_nᴴ *ᵥ e_0 = 0` when `n ≥ 1`. -/
theorem lowerShift_conjTranspose_mulVec_stdBasis_zero {n : ℕ} [NeZero n] :
    (lowerShift n)ᴴ *ᵥ stdBasis n 0 = 0 := by
  ext j
  simp only [mulVec, dotProduct, lowerShift_conjTranspose_apply, stdBasis_apply, Pi.zero_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ 0))

/-- `S_nᴴ *ᵥ e_{i + 1} = e_i` when `i + 1 < n`. -/
theorem lowerShift_conjTranspose_mulVec_stdBasis_succ {n : ℕ} (i : Fin n) (hi : i.1 + 1 < n) :
    (lowerShift n)ᴴ *ᵥ stdBasis n ⟨i.1 + 1, hi⟩ = stdBasis n i := by
  ext j
  simp only [mulVec, dotProduct, lowerShift_conjTranspose_apply, stdBasis_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
  · simp [Fin.ext_iff, eq_comm]
  · intro k _ hk
    simp [hk]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- `S_nᴴ S_n + e_{n - 1} ⊗ e_{n - 1} = I_n` when `n ≥ 1`. -/
theorem lowerShift_conjTranspose_mul_lowerShift_add_rankOne_last (n : ℕ) [NeZero n] :
    (lowerShift n)ᴴ * lowerShift n +
      rankOne (stdBasis n ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩)
        (stdBasis n ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩) = 1 := by
  ext i j
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  simp only [Matrix.add_apply, Matrix.mul_apply, lowerShift_conjTranspose_apply, lowerShift_apply,
    rankOne_apply, stdBasis_apply, Matrix.one_apply, Fin.ext_iff]
  by_cases hilast : i.1 = n - 1
  · have hsum : (∑ k : Fin n, (if k.1 = i.1 + 1 then (1 : ℂ) else 0) *
        if k.1 = j.1 + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk : k.1 < n := k.2
        simp [show k.1 ≠ i.1 + 1 by omega]
    rw [hsum, zero_add]
    by_cases hjlast : j.1 = n - 1
    · simp [hilast, hjlast]
    · simp [hilast, hjlast, show n - 1 ≠ j.1 by omega]
  · have hlt : i.1 + 1 < n := by omega
    rw [Finset.sum_eq_single ⟨i.1 + 1, hlt⟩]
    · by_cases hij : i.1 = j.1
      · simp [hij, show j.1 ≠ n - 1 by omega]
      · simp [hij, hilast]
    · intro k _ hk
      have hk' : k.1 ≠ i.1 + 1 := fun h ↦ hk (Fin.ext h)
      simp [hk']
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- `S_n S_nᴴ + e_0 ⊗ e_0 = I_n` when `n ≥ 1`. -/
theorem lowerShift_mul_lowerShift_conjTranspose_add_rankOne_zero (n : ℕ) [NeZero n] :
    lowerShift n * (lowerShift n)ᴴ + rankOne (stdBasis n 0) (stdBasis n 0) = 1 := by
  ext i j
  have hi : i.1 < n := i.2
  have hj : j.1 < n := j.2
  simp only [Matrix.add_apply, Matrix.mul_apply, lowerShift_apply, lowerShift_conjTranspose_apply,
    rankOne_apply, stdBasis_apply, Matrix.one_apply, Fin.ext_iff]
  by_cases hi0 : i.1 = 0
  · have hsum : (∑ k : Fin n, (if i.1 = k.1 + 1 then (1 : ℂ) else 0) *
        if j.1 = k.1 + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hi0]
    rw [hsum, zero_add]
    by_cases hj0 : j.1 = 0
    · simp [hi0, hj0]
    · simp [hi0, hj0, Ne.symm hj0]
  · have hpred : i.1 - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨i.1 - 1, hpred⟩]
    · by_cases hij : i.1 = j.1
      · have hj0 : j.1 ≠ 0 := by omega
        simp [hij, hj0, show j.1 - 1 + 1 = j.1 by omega]
      · simp [hij, hi0, show j.1 ≠ i.1 - 1 + 1 by omega]
    · intro k _ hk
      have hk' : k.1 ≠ i.1 - 1 := fun h ↦ hk (Fin.ext h)
      simp [show i.1 ≠ k.1 + 1 by omega]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-! ### 4. Displacement Characterization of `T(n, m)` (Lemma 2.1 & Remark) -/

/-- Entrywise formula for `S_n * A * S_mᴴ`. -/
theorem lowerShift_mul_mul_lowerShift_conjTranspose_apply {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (i : Fin n) (j : Fin m) :
    (lowerShift n * A * (lowerShift m)ᴴ) i j =
      if hi : 0 < i.1 then
        if hj : 0 < j.1 then A ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
        else 0
      else 0 := by
  simp only [Matrix.mul_apply, lowerShift_apply, lowerShift_conjTranspose_apply]
  by_cases hi : 0 < i.1
  · simp only [hi, ↓reduceDIte]
    by_cases hj : 0 < j.1
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j.1 - 1, by omega⟩]
      · simp only [show j.1 - 1 + 1 = j.1 by omega, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
        · simp [show i.1 - 1 + 1 = i.1 by omega]
        · intro k _ hk
          have hk' : k.1 ≠ i.1 - 1 := fun h ↦ hk (Fin.ext h)
          simp [show i.1 ≠ k.1 + 1 by omega]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro l _ hl
        have hl' : l.1 ≠ j.1 - 1 := fun h ↦ hl (Fin.ext h)
        simp [show j.1 ≠ l.1 + 1 by omega]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · simp only [hj, ↓reduceDIte]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [show j.1 ≠ l.1 + 1 by omega]
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun l _ ↦ by
      have h0 : (∑ k : Fin n, (if i.1 = k.1 + 1 then (1 : ℂ) else 0) * A k l) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp [show i.1 ≠ k.1 + 1 by omega]
      rw [h0, zero_mul]

/-- **Remark (Section 2, line 184)**: `Δ(A(a, α)) = a ⊗ ε₀ + e₀ ⊗ α` when `a₀ = 0` and `α₀ = 0`. -/
theorem displacement_asymToeplitz0 {n m : ℕ} [NeZero n] [NeZero m]
    {a : Fin n → ℂ} {α : Fin m → ℂ} (ha0 : a 0 = 0) (hα0 : α 0 = 0) :
    displacement (asymToeplitz0 a α) =
      rankOne a (stdBasis m 0) + rankOne (stdBasis n 0) α := by
  ext i j
  rw [displacement_def, Matrix.sub_apply, lowerShift_mul_mul_lowerShift_conjTranspose_apply,
    Matrix.add_apply, rankOne_apply, rankOne_apply, stdBasis_apply, stdBasis_apply]
  by_cases hi0 : i.1 = 0
  · have hieq : i = 0 := Fin.ext hi0
    by_cases hj0 : j.1 = 0
    · have hjeq : j = 0 := Fin.ext hj0
      rw [asymToeplitz0_apply_diag a α (by omega), hieq, hjeq, ha0, hα0]
      simp
    · rw [asymToeplitz0_apply_upper a α (by omega)]
      simp [hieq, ha0]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    by_cases hj0 : j.1 = 0
    · have hjeq : j = 0 := Fin.ext hj0
      rw [asymToeplitz0_apply_lower a α (by omega)]
      simp [hjeq, hα0]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hine : i ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
      have hjne : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
      simp only [hipos, hjpos, ↓reduceDIte, hine, hjne, ↓reduceIte, star_zero, mul_zero]
      have heq := isAsymToeplitz_asymToeplitz0 a α i ⟨i.1 - 1, by omega⟩
        j ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
      linear_combination heq

/-- `Δ(I_{n × m}) = e₀ ⊗ ε₀` (used in Lemma 2.3(7) and Lemma 2.5(3)). -/
theorem displacement_rectEye (n m : ℕ) [NeZero n] [NeZero m] :
    displacement (rectEye n m) = rankOne (stdBasis n 0) (stdBasis m 0) := by
  ext i j
  rw [displacement_def, Matrix.sub_apply, lowerShift_mul_mul_lowerShift_conjTranspose_apply,
    rankOne_apply, stdBasis_apply, stdBasis_apply, rectEye_apply]
  by_cases hi0 : i.1 = 0
  · have hieq : i = 0 := Fin.ext hi0
    by_cases hj0 : j.1 = 0
    · have hjeq : j = 0 := Fin.ext hj0
      simp [hieq, hjeq]
    · have hjne : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
      simp [hieq, hjne, Ne.symm hj0]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    have hine : i ≠ 0 := fun h ↦ hi0 (congrArg Fin.val h)
    by_cases hj0 : j.1 = 0
    · have hjeq : j = 0 := Fin.ext hj0
      simp [hi0, hine, hjeq]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      have hjne : j ≠ 0 := fun h ↦ hj0 (congrArg Fin.val h)
      simp only [hipos, hjpos, ↓reduceDIte, hine, hjne, ↓reduceIte, star_zero, mul_zero,
        rectEye_apply, sub_eq_zero]
      have hiff : i.1 = j.1 ↔ i.1 - 1 = j.1 - 1 := by omega
      simp [hiff]

/-- **Lemma 2.1**: `A ∈ T(n, m)` if and only if
`Δ A = u ⊗ ε₀ + e₀ ⊗ v` for some `u ∈ ℂ^n` and `v ∈ ℂ^m`. -/
theorem isAsymToeplitz_iff_displacement {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℂ) :
    IsAsymToeplitz A ↔
      ∃ (u : Fin n → ℂ) (v : Fin m → ℂ),
        displacement A = rankOne u (stdBasis m 0) + rankOne (stdBasis n 0) v := by
  constructor
  · intro hA
    rw [hA.eq_asymToeplitz, asymToeplitz_def, displacement_add, displacement_smul,
      displacement_asymToeplitz0 (colVec_zero A) (rowVec_zero A), displacement_rectEye]
    refine ⟨colVec A + diagEntry A • stdBasis n 0, rowVec A, ?_⟩
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, rankOne_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · rintro ⟨u, v, hdisp⟩
    have hdiag : ∀ (k : ℕ) (i : Fin n) (j : Fin m),
        A i j = if h : min i.1 j.1 ≤ k then
          A ⟨i.1 - min i.1 j.1, by omega⟩ ⟨j.1 - min i.1 j.1, by omega⟩
        else A i j := by
      intro k
      induction k with
      | zero =>
        intro i j
        split_ifs with h
        · have hm : min i.1 j.1 = 0 := by omega
          simp [hm]
        · rfl
      | succ k ih =>
        intro i j
        split_ifs with h
        · by_cases hle : min i.1 j.1 ≤ k
          · rw [ih i j]
            simp only [hle, ↓reduceDIte]
          · have hmin : min i.1 j.1 = k + 1 := by omega
            have hipos : 0 < i.1 := by omega
            have hjpos : 0 < j.1 := by omega
            have h0 : displacement A i j = 0 := by
              rw [hdisp, Matrix.add_apply, rankOne_apply, rankOne_apply, stdBasis_apply,
                stdBasis_apply]
              simp [Fin.ext_iff, show j.1 ≠ 0 by omega, show i.1 ≠ 0 by omega]
            rw [displacement_def, Matrix.sub_apply,
              lowerShift_mul_mul_lowerShift_conjTranspose_apply] at h0
            simp only [hipos, hjpos, ↓reduceDIte, sub_eq_zero] at h0
            rw [h0, ih ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩]
            have hmin' : min (⟨i.1 - 1, by omega⟩ : Fin n).1
                (⟨j.1 - 1, by omega⟩ : Fin m).1 ≤ k := by
              dsimp; omega
            simp only [hmin', ↓reduceDIte]
            congr 1 <;> (ext; dsimp; omega)
        · rfl
    intro i i' j j' hij
    have hi_le : min i.1 j.1 ≤ max n m := by omega
    have hi'_le : min i'.1 j'.1 ≤ max n m := by omega
    rw [hdiag (max n m) i j, hdiag (max n m) i' j']
    simp only [hi_le, hi'_le, ↓reduceDIte]
    congr 1 <;> (ext; dsimp; omega)

/-! ### 5. Structural Shift-Toeplitz Identities (Lemma 2.3) -/

/-- **Lemma 2.3(1)**: `S_n A₀ ε_{m - 1} = α̂_{(m, n)}`. -/
theorem lowerShift_mul_asymToeplitz0_mulVec_last {n m : ℕ} [NeZero n] [NeZero m]
    (a : Fin n → ℂ) (α : Fin m → ℂ) :
    lowerShift n *ᵥ (asymToeplitz0 a α *ᵥ stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) =
      hatVec m n α a := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  ext i
  simp only [mulVec, dotProduct, lowerShift_apply, asymToeplitz0_def, Matrix.of_apply,
    stdBasis_apply]
  by_cases hi0 : i.1 = 0
  · rw [hatVec_def]
    simp only [hi0, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · simp only [show i.1 - 1 + 1 = i.1 by omega, ↓reduceIte, one_mul]
      rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩]
      · simp only [↓reduceIte, mul_one]
        by_cases hlt : i.1 < m
        · have hnot : ¬ m - 1 < i.1 - 1 := by omega
          have hlt' : i.1 - 1 < m - 1 := by omega
          simp only [hnot, hlt', ↓reduceDIte]
          rw [hatVec_apply_of_lt α a (by omega) hlt]
          congr 2; ext; dsimp; omega
        · by_cases heq : i.1 = m
          · have hnot1 : ¬ m - 1 < i.1 - 1 := by omega
            have hnot2 : ¬ i.1 - 1 < m - 1 := by omega
            simp only [hnot1, hnot2, ↓reduceDIte]
            rw [hatVec_apply_of_eq α a heq]
          · have hgt : m < i.1 := by omega
            have hlt' : m - 1 < i.1 - 1 := by omega
            simp only [hlt', ↓reduceDIte]
            rw [hatVec_apply_of_gt α a hgt]
            congr 1; ext; dsimp; omega
      · intro l _ hl
        simp [hl]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro k _ hk
      have hk' : k.1 ≠ i.1 - 1 := fun h ↦ hk (Fin.ext h)
      simp [show i.1 ≠ k.1 + 1 by omega]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Lemma 2.3(2)**: `S_l B₀ᴴ ε_{m - 1} = b̂_{(m, l)}`. -/
theorem lowerShift_mul_conjTranspose_asymToeplitz0_mulVec_last {m l : ℕ} [NeZero m] [NeZero l]
    (b : Fin m → ℂ) (β : Fin l → ℂ) :
    lowerShift l *ᵥ ((asymToeplitz0 b β)ᴴ *ᵥ stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) =
      hatVec m l b β := by
  rw [asymToeplitz0_conjTranspose]
  exact lowerShift_mul_asymToeplitz0_mulVec_last β b

/-- **Lemma 2.3(3)**: `A₀ ε₀ = a` when `a 0 = 0`. -/
theorem asymToeplitz0_mulVec_zero {n m : ℕ} [NeZero n] [NeZero m]
    {a : Fin n → ℂ} (α : Fin m → ℂ) (ha0 : a 0 = 0) :
    asymToeplitz0 a α *ᵥ stdBasis m 0 = a := by
  ext i
  simp only [mulVec, dotProduct, stdBasis_apply]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte, mul_one]
    by_cases hi0 : i.1 = 0
    · have hieq : i = 0 := Fin.ext hi0
      rw [asymToeplitz0_apply_diag a α hi0, hieq, ha0]
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      rw [asymToeplitz0_apply_lower a α hipos]
      simp
  · intro j _ hj
    simp [hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))

/-- **Lemma 2.3(4)**: `I_{n × m} ε₀ = e₀`. -/
theorem rectEye_mulVec_zero (n m : ℕ) [NeZero n] [NeZero m] :
    rectEye n m *ᵥ stdBasis m 0 = stdBasis n 0 := by
  ext i
  simp only [mulVec, dotProduct, rectEye_apply, stdBasis_apply, Fin.val_zero, Fin.ext_iff]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))

/-- **Lemma 2.3(5)**: `I_{m × n} a = a_{(n, m)}^♯` when `a 0 = 0`. -/
theorem rectEye_mulVec_colVec {n m : ℕ} {a : Fin n → ℂ} (ha0 : ∀ h : 0 < n, a ⟨0, h⟩ = 0) :
    rectEye m n *ᵥ a = sharpVec n m a := by
  ext j
  simp only [mulVec, dotProduct, rectEye_apply]
  by_cases hj0 : j.1 = 0
  · rw [sharpVec_def]
    simp only [hj0, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hi0 : i.1 = 0
      · have hn : 0 < n := Nat.pos_of_ne_zero (by omega)
        have hieq : i = ⟨0, hn⟩ := Fin.ext hi0
        rw [hieq, ha0 hn, mul_zero]
      · simp [Ne.symm hi0]
  · by_cases hlt : j.1 < n
    · rw [sharpVec_apply_of_lt a (by omega) hlt]
      rw [Finset.sum_eq_single ⟨j.1, hlt⟩]
      · simp
      · intro i _ hi
        have hi' : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
        simp [Ne.symm hi']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [sharpVec_apply_of_ge a (by omega)]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hi : i.1 < n := i.2
        simp [show j.1 ≠ i.1 by omega]

/-- **Lemma 2.3(6a)**: If `n ≤ m`, then `S_n I_{n × m} ε_{m - 1} = 0`. -/
theorem lowerShift_mul_rectEye_mulVec_last_of_le {n m : ℕ} [NeZero m] (hnm : n ≤ m) :
    lowerShift n *ᵥ (rectEye n m *ᵥ stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) = 0 := by
  ext i
  simp only [mulVec, dotProduct, lowerShift_apply, rectEye_apply, stdBasis_apply, Pi.zero_apply]
  have hi : i.1 < n := i.2
  have hmne : m ≠ 0 := NeZero.ne m
  exact Finset.sum_eq_zero fun k _ ↦ by
    by_cases hkm : k.1 = m - 1
    · have hne : i.1 ≠ k.1 + 1 := by omega
      simp [hne]
    · have h0 : (∑ j : Fin m, (if k.1 = j.1 then (1 : ℂ) else 0) *
          if j = ⟨m - 1, Nat.sub_one_lt hmne⟩ then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j.1 = m - 1
          · have hne : k.1 ≠ j.1 := by omega
            simp [hne]
          · have hjne : j ≠ ⟨m - 1, Nat.sub_one_lt hmne⟩ := fun h ↦ hj (congrArg Fin.val h)
            simp [hjne]
      rw [h0, mul_zero]

/-- **Lemma 2.3(6b)**: If `m < n`, then `S_n I_{n × m} ε_{m - 1} = e_m`. -/
theorem lowerShift_mul_rectEye_mulVec_last_of_lt {n m : ℕ} [NeZero m] (hmn : m < n) :
    lowerShift n *ᵥ (rectEye n m *ᵥ stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) =
      stdBasis n ⟨m, hmn⟩ := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  ext i
  simp only [mulVec, dotProduct, lowerShift_apply, rectEye_apply, stdBasis_apply]
  rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
  · rw [Finset.sum_eq_single ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩]
    · simp only [↓reduceIte, mul_one, show m - 1 + 1 = m by omega, Fin.ext_iff]
    · intro j _ hj
      simp [hj]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro k _ hk
    have h0 : (∑ j : Fin m, (if k.1 = j.1 then (1 : ℂ) else 0) *
        if j = ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩ then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j = ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩
        · subst hj
          have hk' : k.1 ≠ m - 1 := fun h ↦ hk (Fin.ext h)
          simp [hk']
        · simp [hj]
    rw [h0, mul_zero]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Lemma 2.3(7a)**: If `n ≤ m`, then `S_n I_{n × m} = I_{n × m} S_m`. -/
theorem lowerShift_mul_rectEye_of_le {n m : ℕ} (hnm : n ≤ m) :
    lowerShift n * rectEye n m = rectEye n m * lowerShift m := by
  ext i j
  have hi : i.1 < n := i.2
  have hj : j.1 < m := j.2
  simp only [Matrix.mul_apply, lowerShift_apply, rectEye_apply]
  by_cases hi0 : i.1 = 0
  · have hl : (∑ k : Fin n, (if i.1 = k.1 + 1 then (1 : ℂ) else 0) *
        if k.1 = j.1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hi0]
    have hr : (∑ k : Fin m, (if i.1 = k.1 then (1 : ℂ) else 0) *
        if k.1 = j.1 + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hik : i.1 = k.1
        · simp [hi0, ← hik]
        · simp [hik]
    rw [hl, hr]
  · have hpred : i.1 - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨i.1 - 1, hpred⟩, Finset.sum_eq_single ⟨i.1, by omega⟩]
    · simp only [show i.1 - 1 + 1 = i.1 by omega, ↓reduceIte, one_mul]
      have hiff : i.1 - 1 = j.1 ↔ i.1 = j.1 + 1 := by omega
      simp [hiff]
    · intro k _ hk
      have hk' : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
      simp [Ne.symm hk']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · intro k _ hk
      have hk' : k.1 ≠ i.1 - 1 := fun h ↦ hk (Fin.ext h)
      simp [show i.1 ≠ k.1 + 1 by omega]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- **Lemma 2.3(7b)**: If `m < n`, then
`S_n I_{n × m} = I_{n × m} S_m + e_m ⊗ ε_{m - 1}`. -/
theorem lowerShift_mul_rectEye_of_lt {n m : ℕ} [NeZero m] (hmn : m < n) :
    lowerShift n * rectEye n m =
      rectEye n m * lowerShift m +
        rankOne (stdBasis n ⟨m, hmn⟩) (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  ext i j
  have hi : i.1 < n := i.2
  have hj : j.1 < m := j.2
  simp only [Matrix.mul_apply, Matrix.add_apply, lowerShift_apply, rectEye_apply, rankOne_apply,
    stdBasis_apply, Fin.ext_iff]
  by_cases hi0 : i.1 = 0
  · have hl : (∑ k : Fin n, (if i.1 = k.1 + 1 then (1 : ℂ) else 0) *
        if k.1 = j.1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hi0]
    have hr : (∑ k : Fin m, (if i.1 = k.1 then (1 : ℂ) else 0) *
        if k.1 = j.1 + 1 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hik : i.1 = k.1
        · simp [hi0, ← hik]
        · simp [hik]
    rw [hl, hr, zero_add]
    simp [hi0, Ne.symm (Nat.ne_of_gt hm)]
  · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
    · simp only [show i.1 - 1 + 1 = i.1 by omega, ↓reduceIte, one_mul]
      by_cases him : i.1 = m
      · have hr : (∑ k : Fin m, (if i.1 = k.1 then (1 : ℂ) else 0) *
            if k.1 = j.1 + 1 then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hk : k.1 < m := k.2
            simp [him, show m ≠ k.1 by omega]
        rw [hr, zero_add]
        simp [him, eq_comm]
      · simp only [him, ↓reduceIte, zero_mul, add_zero]
        by_cases hilt : i.1 < m
        · rw [Finset.sum_eq_single ⟨i.1, hilt⟩]
          · simp only [↓reduceIte, one_mul]
            have hiff : i.1 - 1 = j.1 ↔ i.1 = j.1 + 1 := by omega
            simp [hiff]
          · intro k _ hk
            have hk' : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
            simp [Ne.symm hk']
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · have hr : (∑ k : Fin m, (if i.1 = k.1 then (1 : ℂ) else 0) *
              if k.1 = j.1 + 1 then 1 else 0) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have hk : k.1 < m := k.2
              simp [show i.1 ≠ k.1 by omega]
          rw [hr]
          simp [show i.1 - 1 ≠ j.1 by omega]
    · intro k _ hk
      have hk' : k.1 ≠ i.1 - 1 := fun h ↦ hk (Fin.ext h)
      simp [show i.1 ≠ k.1 + 1 by omega]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-! ### 6. Product Displacement Formulas (Lemma 2.4 & Lemma 2.5) -/

/-- **Lemma 2.4**: Displacement of the product of two rectangular
asymmetric Toeplitz matrices `A = A₀ + a₀ I_{n × m}` and `B = B₀ + b₀ I_{m × l}`:
`Δ(A B) = a ⊗ β - α̂_{(m, n)} ⊗ b̂_{(m, l)} + A₀ b ⊗ ζ₀ + e₀ ⊗ S_l B₀ᴴ S_mᴴ α +
  a₀ b₀ Δ(I_{n × m} I_{m × l}) + b₀ Δ(A₀ I_{m × l}) + a₀ Δ(I_{n × m} B₀)`. -/
theorem displacement_mul {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (a₀ b₀ : ℂ) {a : Fin n → ℂ} {α b : Fin m → ℂ} {β : Fin l → ℂ}
    (ha0 : a 0 = 0) (hα0 : α 0 = 0) (hb0 : b 0 = 0) (hβ0 : β 0 = 0) :
    displacement (asymToeplitz a₀ a α * asymToeplitz b₀ b β) =
      rankOne a β - rankOne (hatVec m n α a) (hatVec m l b β) +
        rankOne (asymToeplitz0 a α *ᵥ b) (stdBasis l 0) +
        rankOne (stdBasis n 0) (lowerShift l *ᵥ ((asymToeplitz0 b β)ᴴ *ᵥ ((lowerShift m)ᴴ *ᵥ α))) +
        (a₀ * b₀) • displacement (rectEye n m * rectEye m l) +
        b₀ • displacement (asymToeplitz0 a α * rectEye m l) +
        a₀ • displacement (rectEye n m * asymToeplitz0 b β) := by
  set A₀ := asymToeplitz0 a α
  set B₀ := asymToeplitz0 b β
  have hdisp_prod : displacement (A₀ * B₀) =
      rankOne a β - rankOne (hatVec m n α a) (hatVec m l b β) +
        rankOne (A₀ *ᵥ b) (stdBasis l 0) +
        rankOne (stdBasis n 0) (lowerShift l *ᵥ (B₀ᴴ *ᵥ ((lowerShift m)ᴴ *ᵥ α))) := by
    have h1 : displacement (A₀ * B₀) =
        A₀ * displacement B₀ + displacement A₀ * (lowerShift m * B₀ * (lowerShift l)ᴴ) -
          lowerShift n * A₀ *
            rankOne (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩)
              (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) *
            B₀ * (lowerShift l)ᴴ := by
      have hid := lowerShift_conjTranspose_mul_lowerShift_add_rankOne_last m
      calc
        displacement (A₀ * B₀) = A₀ * B₀ - lowerShift n * A₀ *
            (1 : Matrix (Fin m) (Fin m) ℂ) * B₀ * (lowerShift l)ᴴ := by
          simp only [displacement_def, Matrix.mul_one, Matrix.mul_assoc]
        _ = A₀ * B₀ - lowerShift n * A₀ * ((lowerShift m)ᴴ * lowerShift m +
              rankOne (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩)
                (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩)) * B₀ * (lowerShift l)ᴴ := by
          rw [hid]
        _ = A₀ * (B₀ - lowerShift m * B₀ * (lowerShift l)ᴴ) +
              (A₀ - lowerShift n * A₀ * (lowerShift m)ᴴ) * (lowerShift m * B₀ * (lowerShift l)ᴴ) -
              lowerShift n * A₀ *
                rankOne (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩)
                  (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) *
                B₀ * (lowerShift l)ᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_assoc]
          abel
        _ = A₀ * displacement B₀ + displacement A₀ * (lowerShift m * B₀ * (lowerShift l)ᴴ) -
              lowerShift n * A₀ *
                rankOne (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩)
                  (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) *
                B₀ * (lowerShift l)ᴴ := rfl
    rw [h1, displacement_asymToeplitz0 ha0 hα0, displacement_asymToeplitz0 hb0 hβ0]
    have ht1 : A₀ * (rankOne b (stdBasis l 0) + rankOne (stdBasis m 0) β) =
        rankOne (A₀ *ᵥ b) (stdBasis l 0) + rankOne a β := by
      rw [Matrix.mul_add, mul_rankOne, mul_rankOne, asymToeplitz0_mulVec_zero α ha0]
    have ht2 : (rankOne a (stdBasis m 0) + rankOne (stdBasis n 0) α) *
        (lowerShift m * B₀ * (lowerShift l)ᴴ) =
        rankOne (stdBasis n 0) (lowerShift l *ᵥ (B₀ᴴ *ᵥ ((lowerShift m)ᴴ *ᵥ α))) := by
      rw [Matrix.add_mul, rankOne_mul, rankOne_mul]
      have hzero : (lowerShift m * B₀ * (lowerShift l)ᴴ)ᴴ *ᵥ stdBasis m 0 = 0 := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          ← Matrix.mulVec_mulVec, lowerShift_conjTranspose_mulVec_stdBasis_zero,
          Matrix.mulVec_zero]
      have hr0 : rankOne a (0 : Fin l → ℂ) = 0 := (rankOne_eq_zero_iff a 0).mpr (Or.inr rfl)
      rw [hzero, hr0, zero_add]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mulVec_mulVec]
    have ht3 : lowerShift n * A₀ *
        rankOne (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩)
          (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) *
        B₀ * (lowerShift l)ᴴ =
        rankOne (hatVec m n α a) (hatVec m l b β) := by
      rw [Matrix.mul_assoc (lowerShift n) A₀, mul_rankOne, mul_rankOne,
        lowerShift_mul_asymToeplitz0_mulVec_last a α,
        Matrix.mul_assoc _ B₀ _, rankOne_mul]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mulVec_mulVec]
      rw [lowerShift_mul_conjTranspose_asymToeplitz0_mulVec_last b β]
    rw [ht1, ht2, ht3]
    abel
  have hexp : asymToeplitz a₀ a α * asymToeplitz b₀ b β =
      A₀ * B₀ + a₀ • (rectEye n m * B₀) + b₀ • (A₀ * rectEye m l) +
        (a₀ * b₀) • (rectEye n m * rectEye m l) := by
    simp only [asymToeplitz_def, A₀, B₀, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_smul, mul_comm b₀ a₀]
    abel
  rw [hexp, displacement_add, displacement_add, displacement_add, displacement_smul,
    displacement_smul, displacement_smul, hdisp_prod]
  abel

/-- **Lemma 2.5(1a)**: If `n ≤ m`, then `Δ(I_{n × m} B₀) = b_{(m, n)}^♯ ⊗ ζ₀ + e₀ ⊗ β`. -/
theorem displacement_rectEye_mul_asymToeplitz0_of_le {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hnm : n ≤ m) {b : Fin m → ℂ} {β : Fin l → ℂ} (hb0 : b 0 = 0) (hβ0 : β 0 = 0) :
    displacement (rectEye n m * asymToeplitz0 b β) =
      rankOne (sharpVec m n b) (stdBasis l 0) + rankOne (stdBasis n 0) β := by
  set B₀ := asymToeplitz0 b β
  calc
    displacement (rectEye n m * B₀) =
        rectEye n m * (B₀ - lowerShift m * B₀ * (lowerShift l)ᴴ) +
          (rectEye n m * lowerShift m - lowerShift n * rectEye n m) * B₀ * (lowerShift l)ᴴ := by
      simp only [displacement_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    _ = rectEye n m * displacement B₀ := by
      rw [lowerShift_mul_rectEye_of_le hnm, sub_self, Matrix.zero_mul, Matrix.zero_mul, add_zero]
      rfl
    _ = rectEye n m * (rankOne b (stdBasis l 0) + rankOne (stdBasis m 0) β) := by
      rw [displacement_asymToeplitz0 hb0 hβ0]
    _ = rankOne (sharpVec m n b) (stdBasis l 0) + rankOne (stdBasis n 0) β := by
      rw [Matrix.mul_add, mul_rankOne, mul_rankOne, rectEye_mulVec_colVec (fun _ ↦ hb0),
        rectEye_mulVec_zero]

/-- Corollary of Lemma 2.5(1a): If `n ≤ m`, then `I_{n × m} B₀ ∈ T(n, l)`. -/
theorem isAsymToeplitz_rectEye_mul_asymToeplitz0_of_le {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hnm : n ≤ m) {b : Fin m → ℂ} {β : Fin l → ℂ} (hb0 : b 0 = 0) (hβ0 : β 0 = 0) :
    IsAsymToeplitz (rectEye n m * asymToeplitz0 b β) :=
  (isAsymToeplitz_iff_displacement _).mpr
    ⟨sharpVec m n b, β, displacement_rectEye_mul_asymToeplitz0_of_le hnm hb0 hβ0⟩

/-- **Lemma 2.5(1b)**: If `m < n`, then
`Δ(I_{n × m} B₀) = b_{(m, n)}^♯ ⊗ ζ₀ + e₀ ⊗ β - e_m ⊗ b̂_{(m, l)}`. -/
theorem displacement_rectEye_mul_asymToeplitz0_of_lt {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hmn : m < n) {b : Fin m → ℂ} {β : Fin l → ℂ} (hb0 : b 0 = 0) (hβ0 : β 0 = 0) :
    displacement (rectEye n m * asymToeplitz0 b β) =
      rankOne (sharpVec m n b) (stdBasis l 0) + rankOne (stdBasis n 0) β -
        rankOne (stdBasis n ⟨m, hmn⟩) (hatVec m l b β) := by
  set B₀ := asymToeplitz0 b β
  calc
    displacement (rectEye n m * B₀) =
        rectEye n m * displacement B₀ -
          (lowerShift n * rectEye n m - rectEye n m * lowerShift m) * B₀ * (lowerShift l)ᴴ := by
      simp only [displacement_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    _ = rectEye n m * (rankOne b (stdBasis l 0) + rankOne (stdBasis m 0) β) -
          rankOne (stdBasis n ⟨m, hmn⟩) (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) *
            B₀ * (lowerShift l)ᴴ := by
      rw [displacement_asymToeplitz0 hb0 hβ0, lowerShift_mul_rectEye_of_lt hmn, add_sub_cancel_left]
    _ = rankOne (sharpVec m n b) (stdBasis l 0) + rankOne (stdBasis n 0) β -
          rankOne (stdBasis n ⟨m, hmn⟩) (hatVec m l b β) := by
      rw [Matrix.mul_add, mul_rankOne, mul_rankOne, rectEye_mulVec_colVec (fun _ ↦ hb0),
        rectEye_mulVec_zero, rankOne_mul, rankOne_mul]
      have hl : (lowerShift l)ᴴᴴ *ᵥ (B₀ᴴ *ᵥ stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) =
          hatVec m l b β := by
        rw [Matrix.conjTranspose_conjTranspose]
        exact lowerShift_mul_conjTranspose_asymToeplitz0_mulVec_last b β
      rw [hl]

/-- **Lemma 2.5(2a)**: If `l ≤ m`, then `Δ(A₀ I_{m × l}) = a ⊗ ζ₀ + e₀ ⊗ α_{(m, l)}^♯`. -/
theorem displacement_asymToeplitz0_mul_rectEye_of_le {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hlm : l ≤ m) {a : Fin n → ℂ} {α : Fin m → ℂ} (ha0 : a 0 = 0) (hα0 : α 0 = 0) :
    displacement (asymToeplitz0 a α * rectEye m l) =
      rankOne a (stdBasis l 0) + rankOne (stdBasis n 0) (sharpVec m l α) := by
  set A₀ := asymToeplitz0 a α
  have hshift : (lowerShift m)ᴴ * rectEye m l - rectEye m l * (lowerShift l)ᴴ = 0 := by
    have h0 := congrArg Matrix.conjTranspose (lowerShift_mul_rectEye_of_le (n := l) (m := m) hlm)
    simpa [Matrix.conjTranspose_mul, sub_eq_zero] using h0.symm
  calc
    displacement (A₀ * rectEye m l) =
        displacement A₀ * rectEye m l +
          lowerShift n * A₀ * ((lowerShift m)ᴴ * rectEye m l - rectEye m l * (lowerShift l)ᴴ) := by
      simp only [displacement_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    _ = (rankOne a (stdBasis m 0) + rankOne (stdBasis n 0) α) * rectEye m l := by
      rw [hshift, Matrix.mul_zero, add_zero, displacement_asymToeplitz0 ha0 hα0]
    _ = rankOne a (stdBasis l 0) + rankOne (stdBasis n 0) (sharpVec m l α) := by
      rw [Matrix.add_mul, rankOne_mul, rankOne_mul, rectEye_conjTranspose,
        rectEye_mulVec_zero, rectEye_mulVec_colVec (fun _ ↦ hα0)]

/-- Corollary of Lemma 2.5(2a): If `l ≤ m`, then `A₀ I_{m × l} ∈ T(n, l)`. -/
theorem isAsymToeplitz_asymToeplitz0_mul_rectEye_of_le {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hlm : l ≤ m) {a : Fin n → ℂ} {α : Fin m → ℂ} (ha0 : a 0 = 0) (hα0 : α 0 = 0) :
    IsAsymToeplitz (asymToeplitz0 a α * rectEye m l) :=
  (isAsymToeplitz_iff_displacement _).mpr
    ⟨a, sharpVec m l α, displacement_asymToeplitz0_mul_rectEye_of_le hlm ha0 hα0⟩

/-- **Lemma 2.5(2b)**: If `m < l`, then
`Δ(A₀ I_{m × l}) = a ⊗ ζ₀ + e₀ ⊗ α_{(m, l)}^♯ - α̂_{(m, n)} ⊗ ζ_m`. -/
theorem displacement_asymToeplitz0_mul_rectEye_of_lt {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hml : m < l) {a : Fin n → ℂ} {α : Fin m → ℂ} (ha0 : a 0 = 0) (hα0 : α 0 = 0) :
    displacement (asymToeplitz0 a α * rectEye m l) =
      rankOne a (stdBasis l 0) + rankOne (stdBasis n 0) (sharpVec m l α) -
        rankOne (hatVec m n α a) (stdBasis l ⟨m, hml⟩) := by
  set A₀ := asymToeplitz0 a α
  have hshift : (lowerShift m)ᴴ * rectEye m l - rectEye m l * (lowerShift l)ᴴ =
      -rankOne (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) (stdBasis l ⟨m, hml⟩) := by
    have h0 := congrArg Matrix.conjTranspose (lowerShift_mul_rectEye_of_lt (n := l) (m := m) hml)
    simp only [Matrix.conjTranspose_mul, rectEye_conjTranspose, Matrix.conjTranspose_add,
      rankOne_conjTranspose] at h0
    rw [h0]
    abel
  calc
    displacement (A₀ * rectEye m l) =
        displacement A₀ * rectEye m l +
          lowerShift n * A₀ * ((lowerShift m)ᴴ * rectEye m l - rectEye m l * (lowerShift l)ᴴ) := by
      simp only [displacement_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    _ = (rankOne a (stdBasis m 0) + rankOne (stdBasis n 0) α) * rectEye m l -
          lowerShift n * A₀ *
            rankOne (stdBasis m ⟨m - 1, Nat.sub_one_lt (NeZero.ne m)⟩) (stdBasis l ⟨m, hml⟩) := by
      rw [hshift, displacement_asymToeplitz0 ha0 hα0, Matrix.mul_neg]
      abel
    _ = rankOne a (stdBasis l 0) + rankOne (stdBasis n 0) (sharpVec m l α) -
          rankOne (hatVec m n α a) (stdBasis l ⟨m, hml⟩) := by
      rw [Matrix.add_mul, rankOne_mul, rankOne_mul, rectEye_conjTranspose,
        rectEye_mulVec_zero, rectEye_mulVec_colVec (fun _ ↦ hα0),
        Matrix.mul_assoc (lowerShift n) A₀, mul_rankOne, mul_rankOne,
        lowerShift_mul_asymToeplitz0_mulVec_last a α]

/-- **Lemma 2.5(3a)**: If `n ≤ m` or `l ≤ m`, then `I_{n × m} I_{m × l} = I_{n × l} ∈ T(n, l)`. -/
theorem rectEye_mul_rectEye_of_le_or_le {n m l : ℕ} (h : n ≤ m ∨ l ≤ m) :
    rectEye n m * rectEye m l = rectEye n l := by
  ext i j
  have hi : i.1 < n := i.2
  have hj : j.1 < l := j.2
  simp only [Matrix.mul_apply, rectEye_apply]
  by_cases hik : i.1 < m
  · rw [Finset.sum_eq_single ⟨i.1, hik⟩]
    · simp
    · intro k _ hk
      have hk' : k.1 ≠ i.1 := fun h0 ↦ hk (Fin.ext h0)
      simp [Ne.symm hk']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have hlm : l ≤ m := by omega
    have hjm : j.1 < m := by omega
    have hne : i.1 ≠ j.1 := by omega
    simp only [hne, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have hk : k.1 < m := k.2
      simp [show i.1 ≠ k.1 by omega]

/-- **Lemma 2.5(3b)**: If `m < min(n, l)`, then
`Δ(I_{n × m} I_{m × l}) = e₀ ⊗ ζ₀ - e_m ⊗ ζ_m`. -/
theorem displacement_rectEye_mul_rectEye_of_lt_min {n m l : ℕ} [NeZero n] [NeZero m] [NeZero l]
    (hmn : m < n) (hml : m < l) :
    displacement (rectEye n m * rectEye m l) =
      rankOne (stdBasis n 0) (stdBasis l 0) -
        rankOne (stdBasis n ⟨m, hmn⟩) (stdBasis l ⟨m, hml⟩) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hprod : rectEye n m * rectEye m l =
      Matrix.of fun (i : Fin n) (j : Fin l) ↦ if i.1 = j.1 ∧ i.1 < m then (1 : ℂ) else 0 := by
    ext i j
    simp only [Matrix.mul_apply, rectEye_apply, Matrix.of_apply]
    by_cases him : i.1 < m
    · rw [Finset.sum_eq_single ⟨i.1, him⟩]
      · simp [him]
      · intro k _ hk
        have hk' : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
        simp [Ne.symm hk']
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · have h0 : (∑ k : Fin m, (if i.1 = k.1 then (1 : ℂ) else 0) *
          if k.1 = j.1 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          have hk : k.1 < m := k.2
          simp [show i.1 ≠ k.1 by omega]
      rw [h0]
      simp [him]
  ext i j
  simp only [Matrix.sub_apply, rankOne_apply, displacement_def,
    lowerShift_mul_mul_lowerShift_conjTranspose_apply,
    hprod, Matrix.of_apply, stdBasis_apply, Fin.ext_iff, Fin.val_zero]
  have h0m : 0 ≠ m := by omega
  by_cases hi0 : i.1 = 0
  · by_cases hj0 : j.1 = 0
    · simp [hi0, hj0, hm, h0m]
    · simp [hi0, hj0, h0m, Ne.symm hj0]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    by_cases hj0 : j.1 = 0
    · simp [hi0, hj0, h0m]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      simp only [hipos, hjpos, ↓reduceDIte, hi0, hj0, ↓reduceIte, star_zero, mul_zero]
      by_cases him : i.1 = m
      · by_cases hjm : j.1 = m
        · simp [him, hjm, show m - 1 < m by omega]
        · simp [him, hjm, show m - 1 ≠ j.1 - 1 by omega]
      · simp only [him, ↓reduceIte, zero_mul, sub_zero]
        have hiff : (i.1 = j.1 ∧ i.1 < m) ↔ (i.1 - 1 = j.1 - 1 ∧ i.1 - 1 < m) := by omega
        simp [hiff]

end Papers.arxiv_2403_10062
