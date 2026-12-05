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

public import Papers.arxiv_2403_10062.Product

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Isometric Rectangular Asymmetric Toeplitz and Hankel Matrices

This module formalizes Section 4 (`isometry of asymmetric Toeplitz (Hankel) matrix`,
lines 697–833) of Bensliman, Yagoub, and Toumache (`arXiv:2403.10062v1`):

- **Lemma 4.1**: Displacement formulas for `Aᴴ A - I_m` when `A ∈ T(n, m)`
  in both regimes `m ≤ n` (`displacement_conjTranspose_mul_sub_one_of_le`) and `n < m`
  (`displacement_conjTranspose_mul_sub_one_of_lt`).
- **Theorem 4.2**: Necessary and sufficient conditions for `A ∈ T(n, m)` (`A ≠ 0`) with `m ≤ n`
  to be an isometric matrix (`isAsymToeplitz_isIsometricMatrix_iff_of_le`).
- **Theorem 4.3**: Necessary and sufficient conditions for `A ∈ T(n, m)` (`A ≠ 0`) with `n < m`
  to be an isometric matrix (`isAsymToeplitz_isIsometricMatrix_iff_of_lt`).
- **Remark 4.4**: First-column unit Euclidean norm identity `∑_{i=0}^{n-1} |a_i|² = 1` for every
  isometric `A ∈ T(n, m)` (`isIsometricMatrix_normSq_eq_one`).
- **Example 4.5**: Explicit `3 × 2` isometric asymmetric Toeplitz matrix over `ℂ`
  (`example_4_5_A` and `example_4_5_isAsymToeplitz_and_isometric`).
- **Corollary 4.6**: Equivalence of isometry for `H ∈ H(n, m)` and `P_n H ∈ T(n, m)`
  (`isIsometricMatrix_hankel_iff`).

## Main declarations

- `Papers.arxiv_2403_10062.isometryBorderVec`,
  `Papers.arxiv_2403_10062.displacement_conjTranspose_mul_sub_one_of_le`,
  `Papers.arxiv_2403_10062.displacement_conjTranspose_mul_sub_one_of_lt` (Lemma 4.1).
- `Papers.arxiv_2403_10062.isAsymToeplitz_isIsometricMatrix_iff_of_le` (Theorem 4.2).
- `Papers.arxiv_2403_10062.isAsymToeplitz_isIsometricMatrix_iff_of_lt` (Theorem 4.3).
- `Papers.arxiv_2403_10062.isIsometricMatrix_normSq_eq_one` (Remark 4.4).
- `Papers.arxiv_2403_10062.example_4_5_A`,
  `Papers.arxiv_2403_10062.example_4_5_isAsymToeplitz_and_isometric` (Example 4.5).
- `Papers.arxiv_2403_10062.isIsometricMatrix_hankel_iff` (Corollary 4.6).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.10062v1`), Section 4
(lines 697–833).

## Formalization Notes

None in the results formalized in this module. (In the proof of Theorem 4.2, line 769 of
`main.tex`, the text writes `a = \hat{\alpha}_{(m, n)} = 0` as a typographical slip for
`\alpha = \hat{a}_{(n, m)} = 0`; the theorem statement itself is unaffected.)
-/

@[expose] public section

namespace Papers.arxiv_2403_10062

open Matrix Complex

/-! ### 1. Helper Identities for `Aᴴ`, `vecNormSq`, and Border-Symmetric Rank-One Splitting -/

/-- Conjugate transpose of `asymToeplitz a₀ a α` is `asymToeplitz (star a₀) α a`. -/
theorem asymToeplitz_conjTranspose {n m : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (α : Fin m → ℂ) :
    (asymToeplitz a₀ a α)ᴴ = asymToeplitz (star a₀) α a := by
  rw [asymToeplitz_def, asymToeplitz_def, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    asymToeplitz0_conjTranspose, rectEye_conjTranspose]

/-- `∑ k : Fin n, a k * star (a k) = (vecNormSq a : ℂ)` when `a 0 = 0`. -/
private lemma sum_mul_star_eq_vecNormSq {n : ℕ} [NeZero n] {a : Fin n → ℂ} (ha0 : a 0 = 0) :
    (∑ k : Fin n, a k * star (a k)) = (vecNormSq a : ℂ) := by
  rw [vecNormSq_def, Complex.ofReal_sum,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ 0 < k.1)]
  have h0 : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ 0 < k.1), a k * star (a k)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hk
      have hkeq : k = 0 := Fin.ext hk
      simp [hkeq, ha0]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact Complex.mul_conj (a k)

/-- `∑ k : Fin n, star (a k) * a k = (vecNormSq a : ℂ)` when `a 0 = 0`. -/
private lemma sum_star_mul_eq_vecNormSq {n : ℕ} [NeZero n] {a : Fin n → ℂ} (ha0 : a 0 = 0) :
    (∑ k : Fin n, star (a k) * a k) = (vecNormSq a : ℂ) := by
  have h := sum_mul_star_eq_vecNormSq ha0
  simpa [mul_comm] using h

/-- Identity `S_m A₀ᴴ S_nᴴ a = A₀ᴴ a - ‖a‖² ε₀` from the proof of Lemma 4.1 (line 728). -/
private lemma lowerShift_mul_conjTranspose_asymToeplitz0_mulVec_colVec {n m : ℕ}
    [NeZero n] [NeZero m] {a : Fin n → ℂ} {α : Fin m → ℂ} (ha0 : a 0 = 0) (hα0 : α 0 = 0) :
    lowerShift m *ᵥ ((asymToeplitz0 a α)ᴴ *ᵥ ((lowerShift n)ᴴ *ᵥ a)) =
      (asymToeplitz0 a α)ᴴ *ᵥ a - (vecNormSq a : ℂ) • stdBasis m 0 := by
  set A₀ := asymToeplitz0 a α
  have hdisp : displacement A₀ᴴ = rankOne α (stdBasis n 0) + rankOne (stdBasis m 0) a := by
    rw [asymToeplitz0_conjTranspose]
    exact displacement_asymToeplitz0 hα0 ha0
  have hshift : lowerShift m * A₀ᴴ * (lowerShift n)ᴴ =
      A₀ᴴ - rankOne α (stdBasis n 0) - rankOne (stdBasis m 0) a := by
    have hd : A₀ᴴ - lowerShift m * A₀ᴴ * (lowerShift n)ᴴ =
        rankOne α (stdBasis n 0) + rankOne (stdBasis m 0) a := hdisp
    calc
      lowerShift m * A₀ᴴ * (lowerShift n)ᴴ =
          A₀ᴴ - (A₀ᴴ - lowerShift m * A₀ᴴ * (lowerShift n)ᴴ) := by
        exact (sub_sub_self A₀ᴴ _).symm
      _ = A₀ᴴ - (rankOne α (stdBasis n 0) + rankOne (stdBasis m 0) a) := by rw [hd]
      _ = A₀ᴴ - rankOne α (stdBasis n 0) - rankOne (stdBasis m 0) a := sub_add_eq_sub_sub _ _ _
  have hvec : (lowerShift m * A₀ᴴ * (lowerShift n)ᴴ) *ᵥ a =
      A₀ᴴ *ᵥ a - (vecNormSq a : ℂ) • stdBasis m 0 := by
    rw [hshift, Matrix.sub_mulVec, Matrix.sub_mulVec]
    have ht1 : rankOne α (stdBasis n 0) *ᵥ a = 0 := by
      ext i
      simp only [mulVec, dotProduct, rankOne_apply, stdBasis_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single 0]
      · simp [ha0]
      · intro k _ hk
        simp [hk]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
    have ht2 : rankOne (stdBasis m 0) a *ᵥ a = (vecNormSq a : ℂ) • stdBasis m 0 := by
      ext i
      simp only [mulVec, dotProduct, rankOne_apply, Pi.smul_apply, smul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul, sum_mul_star_eq_vecNormSq ha0, mul_comm]
    rw [ht1, ht2, sub_zero]
  simpa only [← Matrix.mulVec_mulVec] using hvec

/-- The border vector
`w = A₀ᴴ a + star a₀ • a_{(n, m)}^♯ + a₀ • α + ((|a₀|² - ‖a‖² - 1) / 2) ε₀ ∈ ℂ^m`
appearing in Lemma 4.1. -/
noncomputable def isometryBorderVec {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℂ) : Fin m → ℂ :=
  let a₀ := diagEntry A
  let a := colVec A
  let α := rowVec A
  let A₀ := asymToeplitz0 a α
  A₀ᴴ *ᵥ a + star a₀ • sharpVec n m a + a₀ • α +
    (((Complex.normSq a₀ : ℂ) - (vecNormSq a : ℂ) - 1) / 2) • stdBasis m 0

/-- The `0`-th coordinate of `isometryBorderVec A` is the real scalar
`(|a₀|² + ‖a‖² - 1) / 2`. -/
lemma isometryBorderVec_apply_zero {n m : ℕ} [NeZero n] [NeZero m]
    (A : Matrix (Fin n) (Fin m) ℂ) :
    isometryBorderVec A 0 =
      ((Complex.normSq (diagEntry A) : ℂ) + (vecNormSq (colVec A) : ℂ) - 1) / 2 := by
  have ha0 : colVec A 0 = 0 := colVec_zero A
  have h0_prod : ((asymToeplitz0 (colVec A) (rowVec A))ᴴ *ᵥ colVec A) 0 =
      (vecNormSq (colVec A) : ℂ) := by
    simp only [mulVec, dotProduct, conjTranspose_apply]
    have hsum : (∑ k : Fin n, star (asymToeplitz0 (colVec A) (rowVec A) k 0) * colVec A k) =
        ∑ k : Fin n, star (colVec A k) * colVec A k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hk0 : k.1 = 0
      · have hkeq : k = 0 := Fin.ext hk0
        rw [asymToeplitz0_apply_diag _ _ hk0, hkeq, ha0, star_zero]
      · rw [asymToeplitz0_apply_lower _ _ (Nat.pos_of_ne_zero hk0)]
        simp
    rw [hsum, sum_star_mul_eq_vecNormSq ha0]
  simp only [isometryBorderVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0_prod,
    sharpVec_apply_zero, rowVec_zero, mul_zero, add_zero, stdBasis_apply, ↓reduceIte, mul_one]
  ring

/-- Splitting `u ⊗ u - v ⊗ v + w ⊗ ε₀ + ε₀ ⊗ w = 0` when `u 0 = 0`, `v 0 = 0`, and `w 0` is
real (`star (w 0) = w 0`): this holds iff `u ⊗ u = v ⊗ v` and `w = 0`. -/
private lemma rankOne_self_sub_add_symm_border_eq_zero_iff {m : ℕ} [NeZero m]
    {u v w : Fin m → ℂ} (hu : u 0 = 0) (hv : v 0 = 0) (hw0_real : star (w 0) = w 0) :
    rankOne u u - rankOne v v + rankOne w (stdBasis m 0) + rankOne (stdBasis m 0) w = 0 ↔
      rankOne u u = rankOne v v ∧ w = 0 := by
  have hr1 : rankOne (0 : Fin m → ℂ) (stdBasis m 0) = 0 :=
    (rankOne_eq_zero_iff 0 _).mpr (Or.inl rfl)
  have hr2 : rankOne (stdBasis m 0) (0 : Fin m → ℂ) = 0 :=
    (rankOne_eq_zero_iff _ 0).mpr (Or.inr rfl)
  constructor
  · intro h
    let w' : Fin m → ℂ := fun i ↦ if i.1 = 0 then 0 else w i
    let w'' : Fin m → ℂ := fun j ↦ if j.1 = 0 then w 0 + star (w 0) else w j
    have hborder : rankOne w (stdBasis m 0) + rankOne (stdBasis m 0) w =
        rankOne w' (stdBasis m 0) + rankOne (stdBasis m 0) w'' := by
      ext i j
      simp only [Matrix.add_apply, rankOne_apply, stdBasis_apply, Fin.ext_iff, w', w'']
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · have hieq : i = 0 := Fin.ext hi
        have hjeq : j = 0 := Fin.ext hj
        simp [hieq, hjeq, star_add, add_comm]
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
    have h' : rankOne u u - rankOne v v +
        rankOne w' (stdBasis m 0) + rankOne (stdBasis m 0) w'' = 0 := by
      rw [add_assoc (rankOne u u - rankOne v v), ← hborder, ← add_assoc]
      exact h
    obtain ⟨huv, _, hw''⟩ :=
      (rankOne_sub_add_border_eq_zero_iff hu hu hv hv (by dsimp [w'])).mp h'
    have hw_eq : w = 0 := by
      ext j
      have hj0 := congrFun hw'' j
      dsimp only [Pi.zero_apply, w''] at hj0
      by_cases hj : j.1 = 0
      · have hjeq : j = 0 := Fin.ext hj
        simp only [hj, ↓reduceIte, hw0_real] at hj0
        have hw0 : w 0 = 0 := by linear_combination (1 / 2 : ℂ) * hj0
        rw [hjeq, hw0]
        rfl
      · simpa [hj] using hj0
    exact ⟨huv, hw_eq⟩
  · rintro ⟨huv, rfl⟩
    rw [huv, sub_self, hr1, hr2, add_zero, add_zero]

/-- Characterization of `rankOne α α = rankOne u u`: either `α = 0 ∧ u = 0`, or `α = λ • u` for
some `λ : ℂ` with `‖λ‖ = 1`. -/
private lemma rankOne_self_eq_rankOne_self_iff {m : ℕ} (α u : Fin m → ℂ) :
    rankOne α α = rankOne u u ↔
      (α = 0 ∧ u = 0) ∨ ∃ lam : ℂ, ‖lam‖ = 1 ∧ α = lam • u := by
  rw [rankOne_eq_rankOne_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨lam, hlam_ne, hα, hu⟩)
    · exact Or.inl ⟨h1.elim id id, h2.elim id id⟩
    · by_cases hu0 : u = 0
      · left
        refine ⟨?_, hu0⟩
        rw [hα, hu0, smul_zero]
      · right
        refine ⟨lam, ?_, hα⟩
        have h1 : (star lam * lam) • u = (1 : ℂ) • u := by
          rw [mul_smul, ← hα, hu, one_smul]
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu0
        have heval := congrFun h1 i₀
        simp only [Pi.smul_apply, smul_eq_mul, one_mul] at heval
        have heval' : (star lam * lam) * u i₀ = 1 * u i₀ := by simpa using heval
        have hnsq_c : (Complex.normSq lam : ℂ) = 1 := by
          calc
            (Complex.normSq lam : ℂ) = lam * star lam := (Complex.mul_conj lam).symm
            _ = star lam * lam := mul_comm _ _
            _ = 1 := mul_right_cancel₀ hi₀ heval'
        have hsq : ‖lam‖ ^ 2 = 1 := by
          rw [← Complex.normSq_eq_norm_sq]
          exact Complex.ofReal_inj.mp hnsq_c
        nlinarith [norm_nonneg lam]
  · rintro (⟨rfl, rfl⟩ | ⟨lam, hnorm, rfl⟩)
    · exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
    · have hne : lam ≠ 0 := by
        intro h0
        simp [h0] at hnorm
      refine Or.inr ⟨lam, hne, rfl, ?_⟩
      have hnsq : Complex.normSq lam = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      have hmul : star lam * lam = 1 := by
        calc
          star lam * lam = lam * star lam := mul_comm _ _
          _ = (Complex.normSq lam : ℂ) := Complex.mul_conj lam
          _ = 1 := by exact_mod_cast hnsq
      rw [smul_smul, hmul, one_smul]

/-! ### 2. Lemma 4.1 -/

/-- **Lemma 4.1(1)**: For `A ∈ T(n, m)` with `m ≤ n`,
`Δ(Aᴴ A - I_m) = α ⊗ α - â_{(n, m)} ⊗ â_{(n, m)} + w ⊗ ε₀ + ε₀ ⊗ w`,
where `w = isometryBorderVec A`. -/
theorem displacement_conjTranspose_mul_sub_one_of_le {n m : ℕ} [NeZero n] [NeZero m]
    (hmn : m ≤ n) {A : Matrix (Fin n) (Fin m) ℂ} (hA : IsAsymToeplitz A) :
    displacement (Aᴴ * A - 1) =
      rankOne (rowVec A) (rowVec A) -
        rankOne (hatVec n m (colVec A) (rowVec A)) (hatVec n m (colVec A) (rowVec A)) +
        rankOne (isometryBorderVec A) (stdBasis m 0) +
        rankOne (stdBasis m 0) (isometryBorderVec A) := by
  set a₀ := diagEntry A
  set a := colVec A
  set α := rowVec A
  set A₀ := asymToeplitz0 a α
  have ha0 : a 0 = 0 := colVec_zero A
  have hα0 : α 0 = 0 := rowVec_zero A
  have h1 : displacement (1 : Matrix (Fin m) (Fin m) ℂ) =
      rankOne (stdBasis m 0) (stdBasis m 0) := by
    have hrect : (1 : Matrix (Fin m) (Fin m) ℂ) = rectEye m m := by
      ext i j; simp [Matrix.one_apply, rectEye_apply, Fin.ext_iff]
    rw [hrect]
    exact displacement_rectEye m m
  rw [displacement_sub, h1]
  conv_lhs => rw [hA.eq_asymToeplitz]
  rw [asymToeplitz_conjTranspose, displacement_mul (star a₀) a₀ hα0 ha0 ha0 hα0,
    rectEye_mul_rectEye_of_le_or_le (Or.inl hmn), displacement_rectEye,
    displacement_asymToeplitz0_mul_rectEye_of_le hmn hα0 ha0,
    displacement_rectEye_mul_asymToeplitz0_of_le hmn ha0 hα0]
  have hconj : asymToeplitz0 α a = A₀ᴴ := (asymToeplitz0_conjTranspose a α).symm
  rw [hconj, lowerShift_mul_conjTranspose_asymToeplitz0_mulVec_colVec ha0 hα0]
  have hnorm_a₀ :
      starRingEnd ℂ (diagEntry A) * diagEntry A = (Complex.normSq (diagEntry A) : ℂ) := by
    rw [← Complex.star_def, mul_comm]; exact Complex.mul_conj _
  ext i j
  simp only [isometryBorderVec, A₀, a₀, a, α, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, rankOne_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    star_add, star_sub, star_div₀, star_ofNat, star_mul', Complex.star_def,
    starRingEnd_self_apply, map_one, Complex.conj_ofReal]
  rw [hnorm_a₀]
  ring

/-- **Lemma 4.1(2)**: For `A ∈ T(n, m)` with `n < m`,
`Δ(Aᴴ A - I_m) = α ⊗ α - (â_{(n, m)} + star a₀ • ε_n) ⊗ (â_{(n, m)} + star a₀ • ε_n) +
  w ⊗ ε₀ + ε₀ ⊗ w`, where `w = isometryBorderVec A`. -/
theorem displacement_conjTranspose_mul_sub_one_of_lt {n m : ℕ} [NeZero n] [NeZero m]
    (hnm : n < m) {A : Matrix (Fin n) (Fin m) ℂ} (hA : IsAsymToeplitz A) :
    displacement (Aᴴ * A - 1) =
      rankOne (rowVec A) (rowVec A) -
        rankOne (hatVec n m (colVec A) (rowVec A) + star (diagEntry A) • stdBasis m ⟨n, hnm⟩)
          (hatVec n m (colVec A) (rowVec A) + star (diagEntry A) • stdBasis m ⟨n, hnm⟩) +
        rankOne (isometryBorderVec A) (stdBasis m 0) +
        rankOne (stdBasis m 0) (isometryBorderVec A) := by
  set a₀ := diagEntry A
  set a := colVec A
  set α := rowVec A
  set A₀ := asymToeplitz0 a α
  have ha0 : a 0 = 0 := colVec_zero A
  have hα0 : α 0 = 0 := rowVec_zero A
  have h1 : displacement (1 : Matrix (Fin m) (Fin m) ℂ) =
      rankOne (stdBasis m 0) (stdBasis m 0) := by
    have hrect : (1 : Matrix (Fin m) (Fin m) ℂ) = rectEye m m := by
      ext i j; simp [Matrix.one_apply, rectEye_apply, Fin.ext_iff]
    rw [hrect]
    exact displacement_rectEye m m
  rw [displacement_sub, h1]
  conv_lhs => rw [hA.eq_asymToeplitz]
  rw [asymToeplitz_conjTranspose, displacement_mul (star a₀) a₀ hα0 ha0 ha0 hα0,
    displacement_rectEye_mul_rectEye_of_lt_min hnm hnm,
    displacement_asymToeplitz0_mul_rectEye_of_lt hnm hα0 ha0,
    displacement_rectEye_mul_asymToeplitz0_of_lt hnm ha0 hα0]
  have hconj : asymToeplitz0 α a = A₀ᴴ := (asymToeplitz0_conjTranspose a α).symm
  rw [hconj, lowerShift_mul_conjTranspose_asymToeplitz0_mulVec_colVec ha0 hα0]
  have hnorm_a₀ :
      starRingEnd ℂ (diagEntry A) * diagEntry A = (Complex.normSq (diagEntry A) : ℂ) := by
    rw [← Complex.star_def, mul_comm]; exact Complex.mul_conj _
  ext i j
  simp only [isometryBorderVec, A₀, a₀, a, α, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, rankOne_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    star_add, star_sub, star_div₀, star_ofNat, star_mul', Complex.star_def,
    starRingEnd_self_apply, map_one, Complex.conj_ofReal]
  linear_combination
    (stdBasis m 0 i * starRingEnd ℂ (stdBasis m 0 j)) * hnorm_a₀

/-! ### 3. Theorems 4.2 & 4.3, Remark 4.4, Example 4.5, and Corollary 4.6 -/

/-- **Theorem 4.2**: Let `A ∈ T(n, m)` (`A ≠ 0`) with `m ≤ n`. Then `A` is an isometric matrix
(`Aᴴ A = I_m`) if and only if `isometryBorderVec A = 0` and either:
1. `α = 0 ∧ â_{(n, m)} = 0` (matrix form (3.2)); or
2. `α = λ â_{(n, m)}` for some `λ ∈ ℂ` with `‖λ‖ = 1`. -/
theorem isAsymToeplitz_isIsometricMatrix_iff_of_le {n m : ℕ} [NeZero n] [NeZero m]
    (hmn : m ≤ n) {A : Matrix (Fin n) (Fin m) ℂ} (hA : IsAsymToeplitz A) :
    IsIsometricMatrix A ↔
      isometryBorderVec A = 0 ∧
        ((rowVec A = 0 ∧ hatVec n m (colVec A) (rowVec A) = 0) ∨
          ∃ lam : ℂ, ‖lam‖ = 1 ∧ rowVec A = lam • hatVec n m (colVec A) (rowVec A)) := by
  rw [isIsometricMatrix_def, ← sub_eq_zero, ← displacement_eq_zero_iff,
    displacement_conjTranspose_mul_sub_one_of_le hmn hA]
  have hw0_real : star (isometryBorderVec A 0) = isometryBorderVec A 0 := by
    rw [isometryBorderVec_apply_zero]
    simp only [star_div₀, star_ofNat, star_sub, star_add, Complex.star_def,
      Complex.conj_ofReal, star_one]
  rw [rankOne_self_sub_add_symm_border_eq_zero_iff (rowVec_zero A)
    (hatVec_apply_zero n m (colVec A) (rowVec A)) hw0_real,
    rankOne_self_eq_rankOne_self_iff, and_comm]

/-- **Theorem 4.3**: Let `A ∈ T(n, m)` (`A ≠ 0`) with `n < m`. Then `A` is an isometric matrix
(`Aᴴ A = I_m`) if and only if `isometryBorderVec A = 0` and there exists `λ ∈ ℂ` with `‖λ‖ = 1`
such that `α = λ (â_{(n, m)} + star a₀ • ε_n)` (matrix form (3.7) with `‖λ‖ = 1`). -/
theorem isAsymToeplitz_isIsometricMatrix_iff_of_lt {n m : ℕ} [NeZero n] [NeZero m]
    (hnm : n < m) {A : Matrix (Fin n) (Fin m) ℂ} (hA : IsAsymToeplitz A) (hA_ne : A ≠ 0) :
    IsIsometricMatrix A ↔
      isometryBorderVec A = 0 ∧
        ∃ lam : ℂ, ‖lam‖ = 1 ∧
          rowVec A = lam •
            (hatVec n m (colVec A) (rowVec A) + star (diagEntry A) • stdBasis m ⟨n, hnm⟩) := by
  rw [isIsometricMatrix_def, ← sub_eq_zero, ← displacement_eq_zero_iff,
    displacement_conjTranspose_mul_sub_one_of_lt hnm hA]
  have hn_ne0 : n ≠ 0 := NeZero.ne n
  have h0n : (0 : ℕ) ≠ n := Ne.symm hn_ne0
  set u := hatVec n m (colVec A) (rowVec A) + star (diagEntry A) • stdBasis m ⟨n, hnm⟩
  have hu0 : u 0 = 0 := by
    simp [u, hatVec_apply_zero, stdBasis_apply, Fin.ext_iff, h0n]
  have hw0_real : star (isometryBorderVec A 0) = isometryBorderVec A 0 := by
    rw [isometryBorderVec_apply_zero]
    simp only [star_div₀, star_ofNat, star_sub, star_add, Complex.star_def,
      Complex.conj_ofReal, star_one]
  rw [rankOne_self_sub_add_symm_border_eq_zero_iff (rowVec_zero A) hu0 hw0_real,
    rankOne_self_eq_rankOne_self_iff, and_comm]
  constructor
  · rintro ⟨hw, ⟨hα, hu⟩ | hlam⟩
    · apply False.elim
      apply hA_ne
      rw [hA.eq_asymToeplitz]
      have ha0 : colVec A 0 = 0 := colVec_zero A
      have hα0 : rowVec A 0 = 0 := rowVec_zero A
      rw [asymToeplitz_eq_zero_iff ha0 hα0]
      refine ⟨?_, ?_, hα⟩
      · have hn_eval := congrFun hu ⟨n, hnm⟩
        simp only [u, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
          hatVec_apply_of_eq (colVec A) (rowVec A) (i := ⟨n, hnm⟩) rfl,
          stdBasis_apply, ↓reduceIte, smul_eq_mul, mul_one, zero_add, star_eq_zero] at hn_eval
        exact hn_eval
      · ext i
        have hin : i.1 < n := i.2
        by_cases hi0 : i.1 = 0
        · have hieq : i = 0 := Fin.ext hi0
          simp [hieq, ha0]
        · have heval := congrFun hu ⟨n - i.1, by omega⟩
          simp only [u, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
            hatVec_apply_of_lt (colVec A) (rowVec A)
              (i := ⟨n - i.1, by omega⟩) (by dsimp; omega) (by dsimp; omega),
            stdBasis_apply, Fin.ext_iff, show n - i.1 ≠ n by omega, ↓reduceIte,
            smul_eq_mul, mul_zero, add_zero] at heval
          have hidx : (⟨n - (n - i.1), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          simp only [hidx, star_eq_zero] at heval
          exact heval
    · exact ⟨hw, hlam⟩
  · rintro ⟨hw, hlam⟩
    exact ⟨hw, Or.inr hlam⟩

/-- **Remark 4.4**: If `A ∈ T(n, m)` (`n, m ≥ 1`) is an isometric matrix, then its first column
has unit Euclidean norm: `|a₀|² + ∑_{i=1}^{n-1} |a_i|² = 1`. -/
theorem isIsometricMatrix_normSq_eq_one {n m : ℕ} [NeZero n] [NeZero m]
    {A : Matrix (Fin n) (Fin m) ℂ} (hA : IsAsymToeplitz A) (hiso : IsIsometricMatrix A) :
    Complex.normSq (diagEntry A) + vecNormSq (colVec A) = 1 := by
  have hdisp0 : displacement (Aᴴ * A - 1) = 0 := by
    rw [isIsometricMatrix_def] at hiso
    rw [hiso, sub_self, displacement_zero]
  have hw0_real : star (isometryBorderVec A 0) = isometryBorderVec A 0 := by
    rw [isometryBorderVec_apply_zero]
    simp only [star_div₀, star_ofNat, star_sub, star_add, Complex.star_def,
      Complex.conj_ofReal, star_one]
  have hw : isometryBorderVec A = 0 := by
    by_cases hmn : m ≤ n
    · rw [displacement_conjTranspose_mul_sub_one_of_le hmn hA,
        rankOne_self_sub_add_symm_border_eq_zero_iff (rowVec_zero A)
          (hatVec_apply_zero n m (colVec A) (rowVec A)) hw0_real] at hdisp0
      exact hdisp0.2
    · have hlt : n < m := by omega
      have hn_ne0 : n ≠ 0 := NeZero.ne n
      have h0n : (0 : ℕ) ≠ n := Ne.symm hn_ne0
      set u := hatVec n m (colVec A) (rowVec A) + star (diagEntry A) • stdBasis m ⟨n, hlt⟩
      have hu0 : u 0 = 0 := by
        simp [u, hatVec_apply_zero, stdBasis_apply, Fin.ext_iff, h0n]
      rw [displacement_conjTranspose_mul_sub_one_of_lt hlt hA,
        rankOne_self_sub_add_symm_border_eq_zero_iff (rowVec_zero A) hu0 hw0_real] at hdisp0
      exact hdisp0.2
  have hw0 := congrFun hw 0
  rw [isometryBorderVec_apply_zero, Pi.zero_apply] at hw0
  have hc : (Complex.normSq (diagEntry A) : ℂ) + (vecNormSq (colVec A) : ℂ) = 1 := by
    linear_combination (2 : ℂ) * hw0
  exact_mod_cast hc

/-- **Example 4.5**: The `3 × 2` asymmetric Toeplitz matrix
`A = [[i/2, 1/4 - (√7/4) i], [1/2, i/2], [√7/4 + i/4, 1/2]] ∈ T(3, 2)`. -/
noncomputable def example_4_5_A : Matrix (Fin 3) (Fin 2) ℂ :=
  asymToeplitz (I / 2) ![0, 1 / 2, (Real.sqrt 7 + I) / 4] ![0, (1 + Real.sqrt 7 * I) / 4]

/-- **Example 4.5**: `example_4_5_A` belongs to `T(3, 2)` and is an isometric matrix. -/
theorem example_4_5_isAsymToeplitz_and_isometric :
    IsAsymToeplitz example_4_5_A ∧ IsIsometricMatrix example_4_5_A := by
  refine ⟨isAsymToeplitz_asymToeplitz _ _ _, ?_⟩
  rw [isIsometricMatrix_def]
  have hsq : ((Real.sqrt 7 : ℂ)) ^ 2 = 7 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [example_4_5_A, Matrix.mul_apply, Fin.sum_univ_three, asymToeplitz_apply_diag,
      asymToeplitz_apply_lower, asymToeplitz_apply_upper, Complex.conj_ofReal, map_ofNat] <;>
    ring_nf <;>
    simp [hsq, Complex.I_sq] <;>
    norm_num

/-- **Corollary 4.6**: Let `H ∈ H(n, m)`. Then `H` is an isometric matrix if and only if the
asymmetric Toeplitz matrix `P_n H ∈ T(n, m)` is isometric. -/
theorem isIsometricMatrix_hankel_iff {n m : ℕ}
    {H : Matrix (Fin n) (Fin m) ℂ} (hH : IsAsymHankel H) :
    IsAsymToeplitz (exchangeMat n * H) ∧
      (IsIsometricMatrix H ↔ IsIsometricMatrix (exchangeMat n * H)) := by
  have hT : IsAsymToeplitz (exchangeMat n * H) := by
    rw [← isAsymHankel_exchangeMat_mul_iff, ← Matrix.mul_assoc, exchangeMat_mul_self,
      Matrix.one_mul]
    exact hH
  refine ⟨hT, ?_⟩
  rw [isIsometricMatrix_def, isIsometricMatrix_def]
  have hprod : (exchangeMat n * H)ᴴ * (exchangeMat n * H) = Hᴴ * H := by
    calc
      (exchangeMat n * H)ᴴ * (exchangeMat n * H) =
          Hᴴ * ((exchangeMat n)ᴴ * exchangeMat n) * H := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Hᴴ * H := by
        rw [exchangeMat_conjTranspose, exchangeMat_mul_self, Matrix.mul_one]
  rw [hprod]

end Papers.arxiv_2403_10062
