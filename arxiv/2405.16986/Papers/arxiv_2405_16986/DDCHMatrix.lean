module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Baysazan, Tolga Birkandan, Ismail
   Eyuphan Unver, "Analysis of scalar fields with series convolution", arXiv:2405.16986 (v1),
   https://arxiv.org/abs/2405.16986, DOI: https://doi.org/10.1140/epjc/s10052-024-13312-5.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16986.DCHSeries
public import Papers.arxiv_2405_16986.DDCHSeries

import Mathlib.Tactic.FinCases

/-!
# Deformed Double-Confluent Heun Equation: Arbitrary-Order and 13x13 Matrix Systems

Formalization of the matrix formulation in Section 4 (`matrixeq`, `L328–340`) and the repaired
Appendix A matrix/vector system (`L472–522`) of Baysazan, Birkandan, and Ünver
(`arXiv:2405.16986v1`) under standard Lean axioms:

1. **Exact zero-order series coefficients `coeff 3..12 (ddchSeriesP0 ...)`**:
   `coeff_three_ddchSeriesP0` through `coeff_twelve_ddchSeriesP0`, showing the true `artanh^3`
   contributions `1, 1, 14/15, 818/945, 141/175`.
2. **Arbitrary-dimension `N × N` DDCH matrix system (`L339–340`, `L522`)**: `ddchMatrix` (with
   `ddchMatrix_def`, `ddchMatrix_apply`, `coeff_ddchDiffOp_X_pow_add_two`), `ddchRhs` (with
   `ddchRhs_def`, `ddchRhs_apply`), lower-triangularity `ddchMatrix_isLowerTriangular`, determinant
   `ddchMatrix_det`, nonvanishing `ddchMatrix_det_ne_zero`, linear system verification
   `ddchMatrix_mulVec_eq_rhs`, unique solvability `eq_ddchCoeff_of_ddchMatrix_mulVec`, and
   `(b₀, b₁) = (1, 0)` specialization `ddchRhs_eq_of_b0_one_b1_zero`.
3. **Repaired `13 × 13` DDCH matrix and vector**: `ddchMatrix13` (with `ddchMatrix13_def`,
   `ddchMatrix13_apply`), `ddchRhs13` (with `ddchRhs13_def`), identifications
   `ddchMatrix13_eq_ddchMatrix` and `ddchRhs13_eq_ddchRhs`, and `c₂ = 0` (`A₄ = A₅ = A₆ = 0`)
   reductions `ddchMatrix13_zero_eq_dchMatrix13` and `ddchRhs13_zero_eq_dchRhs13`.
-/

public section

namespace Papers.arxiv_2405_16986

open PowerSeries
open scoped BigOperators Matrix PowerSeries

/-! ### 1. Exact Coefficients `3..12` of `ddchSeriesP0` -/

section SeriesP0Coeffs

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Degree-3 coefficient of `ddchSeriesP0`. -/
theorem coeff_three_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 3 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = A₅ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 0), coeff_two_mul_artanh_pow_three 1,
    coeff_two_artanh_pow_two, coeff_two_mul_artanh 1]
  simp

/-- Degree-4 coefficient of `ddchSeriesP0`. -/
theorem coeff_four_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 4 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = A₄ + algebraMap ℚ R (1 / 3 : ℚ) * A₆ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 1), coeff_three_artanh_pow_three,
    coeff_two_mul_add_one_artanh_pow_two 1, coeff_two_mul_add_one_artanh 1]
  norm_num; ring

/-- Degree-5 coefficient of `ddchSeriesP0`. -/
theorem coeff_five_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 5 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = algebraMap ℚ R (2 / 3 : ℚ) * A₅ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 2), coeff_two_mul_artanh_pow_three 2,
    coeff_four_artanh_pow_two, coeff_two_mul_artanh 2]
  simp [mul_comm]

/-- Degree-6 coefficient of `ddchSeriesP0`. -/
theorem coeff_six_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 6 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = A₄ + algebraMap ℚ R (1 / 5 : ℚ) * A₆ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 3), coeff_five_artanh_pow_three,
    coeff_two_mul_add_one_artanh_pow_two 2, coeff_two_mul_add_one_artanh 2]
  norm_num; ring

/-- Degree-7 coefficient of `ddchSeriesP0`. -/
theorem coeff_seven_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 7 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = algebraMap ℚ R (23 / 45 : ℚ) * A₅ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 4), coeff_two_mul_artanh_pow_three 3,
    coeff_six_artanh_pow_two, coeff_two_mul_artanh 3]
  simp [mul_comm]

/-- Degree-8 coefficient of `ddchSeriesP0`. -/
theorem coeff_eight_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 8 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) =
      algebraMap ℚ R (14 / 15 : ℚ) * A₄ + algebraMap ℚ R (1 / 7 : ℚ) * A₆ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 5), coeff_seven_artanh_pow_three,
    coeff_two_mul_add_one_artanh_pow_two 3, coeff_two_mul_add_one_artanh 3]
  norm_num; ring

/-- Degree-9 coefficient of `ddchSeriesP0`. -/
theorem coeff_nine_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 9 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = algebraMap ℚ R (44 / 105 : ℚ) * A₅ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 6), coeff_two_mul_artanh_pow_three 4,
    coeff_eight_artanh_pow_two, coeff_two_mul_artanh 4]
  simp [mul_comm]

/-- Degree-10 coefficient of `ddchSeriesP0`. -/
theorem coeff_ten_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 10 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) =
      algebraMap ℚ R (818 / 945 : ℚ) * A₄ + algebraMap ℚ R (1 / 9 : ℚ) * A₆ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 7), coeff_nine_artanh_pow_three,
    coeff_two_mul_add_one_artanh_pow_two 4, coeff_two_mul_add_one_artanh 4]
  norm_num; ring

/-- Degree-11 coefficient of `ddchSeriesP0`. -/
theorem coeff_eleven_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 11 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) = algebraMap ℚ R (563 / 1575 : ℚ) * A₅ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 8), coeff_two_mul_artanh_pow_three 5,
    coeff_ten_artanh_pow_two, coeff_two_mul_artanh 5]
  simp [mul_comm]

/-- Degree-12 coefficient of `ddchSeriesP0`. -/
theorem coeff_twelve_ddchSeriesP0 (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    coeff 12 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) =
      algebraMap ℚ R (141 / 175 : ℚ) * A₄ + algebraMap ℚ R (1 / 11 : ℚ) * A₆ := by
  rw [coeff_add_three_ddchSeriesP0 (n := 9), coeff_eleven_artanh_pow_three,
    coeff_two_mul_add_one_artanh_pow_two 5, coeff_two_mul_add_one_artanh 5]
  norm_num; ring

end SeriesP0Coeffs

/-! ### 2. General `N × N` DDCH Matrix System -/

section GeneralMatrix

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The `N × N` lower-triangular matrix of the DDCH series equations in degrees `0..N-1` for
unknown coefficients `(b₂, ..., b_{N+1})`. -/
noncomputable def ddchMatrix (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ : R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦ coeff i.1 (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (X ^ (j.1 + 2)))

/-- Definitional unfolding of `ddchMatrix`. -/
theorem ddchMatrix_def (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆ =
      Matrix.of fun i j ↦ coeff i.1 (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (X ^ (j.1 + 2))) := by
  rfl

/-- Entrywise characterization of `ddchMatrix`. -/
@[simp]
theorem ddchMatrix_apply (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ : R) (i j : Fin N) :
    ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆ i j =
      coeff i.1 (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (X ^ (j.1 + 2))) := by
  rfl

/-- Right-hand side vector of length `N` for initial conditions `(b₀, b₁)` in the DDCH matrix
system. -/
noncomputable def ddchRhs (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : R) : Fin N → R :=
  fun i ↦ -coeff i.1 (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (C b₀ + C b₁ * X))

/-- Definitional unfolding of `ddchRhs`. -/
theorem ddchRhs_def (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : R) :
    ddchRhs N A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ =
      fun i ↦ -coeff i.1 (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (C b₀ + C b₁ * X)) := by
  rfl

/-- Entrywise characterization of `ddchRhs`. -/
@[simp]
theorem ddchRhs_apply (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : R) (i : Fin N) :
    ddchRhs N A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ i =
      -coeff i.1 (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (C b₀ + C b₁ * X)) := by
  rfl

/-- Closed formula for `coeff i (ddchDiffOp A₁..A₆ (X ^ (j + 2)))`, giving all entries of
`ddchMatrix N`. -/
theorem coeff_ddchDiffOp_X_pow_add_two (A₁ A₂ A₃ A₄ A₅ A₆ : R) (i j : ℕ) :
    coeff i (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (X ^ (j + 2))) =
      if i < j then 0
      else if i = j then -(((i + 1 : ℕ) : R) * ((i + 2 : ℕ) : R))
      else if j + 2 = i then A₃ + (i : R) * (3 * (i : R) - 1)
      else if j + 4 = i then A₁ + A₆ - ((i : R) - 2) * (3 * (i : R) - 5)
      else if j + 6 = i then
        coeff 4 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) + ((i : R) - 4) * ((i : R) - 3)
      else if j + 2 ≤ i then coeff (i - (j + 2)) (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆)
      else 0 := by
  have hsum : ∀ m : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        coeff p.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) * coeff p.2 (X ^ (j + 2) : R⟦X⟧)) =
      if j + 2 ≤ m then coeff (m - (j + 2)) (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) else 0 := by
    intro m
    by_cases hm : j + 2 ≤ m
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single (m - (j + 2), j + 2)]
      · simp
      · rintro ⟨p₁, p₂⟩ hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp2 : p₂ ≠ j + 2 := fun h ↦ hne (Prod.ext (by omega) h)
        simp [coeff_X_pow, hp2]
      · intro hmem
        exfalso
        apply hmem
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        omega
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp2 : p.2 ≠ j + 2 := by omega
      simp [coeff_X_pow, hp2]
  rw [coeff_ddchDiffOp_eq]
  have hlead : coeff (i + 2) (X ^ (j + 2) : R⟦X⟧) = if i = j then 1 else 0 := by
    simp [coeff_X_pow]
  match i with
  | 0 =>
    rw [ddchLowerCoeff_zero, hsum 0, hlead]
    rcases eq_or_ne 0 j with rfl | hj
    · simp
    · have h0j : 0 < j := Nat.pos_of_ne_zero hj.symm
      have hnle : ¬ j + 2 ≤ 0 := by omega
      simp [h0j, hj, hnle]
  | 1 =>
    rw [ddchLowerCoeff_one, hsum 1, hlead]
    have hc1 : coeff 1 (X ^ (j + 2) : R⟦X⟧) = 0 := by simp [coeff_X_pow]
    rw [hc1, mul_zero, zero_add]
    rcases Nat.lt_trichotomy 1 j with hlt | rfl | hgt
    · have hnle : ¬ j + 2 ≤ 1 := by omega
      simp [hlt, hlt.ne, hnle]
    · simp
    · have hj0 : j = 0 := by omega
      subst hj0; simp
  | 2 =>
    rw [ddchLowerCoeff_two, hsum 2, hlead]
    have hc2 : coeff 2 (X ^ (j + 2) : R⟦X⟧) = if j = 0 then 1 else 0 := by
      simp [coeff_X_pow]
    rw [hc2]
    rcases Nat.lt_trichotomy 2 j with hlt | rfl | hgt
    · have hj0 : j ≠ 0 := by omega
      have hnle : ¬ j + 2 ≤ 2 := by omega
      simp [hlt, hlt.ne, hj0, hnle]
    · simp
    · have hj01 : j = 0 ∨ j = 1 := by omega
      rcases hj01 with rfl | rfl
      · simp [coeff_zero_ddchSeriesP0]; norm_num; ring
      · simp
  | 3 =>
    rw [ddchLowerCoeff_three, hsum 3, hlead]
    have hc1 : coeff 1 (X ^ (j + 2) : R⟦X⟧) = 0 := by simp [coeff_X_pow]
    have hc3 : coeff 3 (X ^ (j + 2) : R⟦X⟧) = if j = 1 then 1 else 0 := by
      rw [coeff_X_pow]
      congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [hc1, hc3, mul_zero, zero_add]
    rcases Nat.lt_trichotomy 3 j with hlt | rfl | hgt
    · have hj1 : j ≠ 1 := by omega
      have hnle : ¬ j + 2 ≤ 3 := by omega
      simp [hlt, hlt.ne, hj1, hnle]
    · simp
    · have hj012 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj012 with rfl | rfl | rfl
      · simp [coeff_one_ddchSeriesP0]
      · simp [coeff_zero_ddchSeriesP0]; norm_num; ring
      · simp
  | n + 4 =>
    rw [ddchLowerCoeff_add_four, hsum (n + 4), hlead]
    have hcn : coeff n (X ^ (j + 2) : R⟦X⟧) = if j + 2 = n then 1 else 0 := by
      rw [coeff_X_pow]; congr 1; exact propext ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    have hcn2 : coeff (n + 2) (X ^ (j + 2) : R⟦X⟧) = if j = n then 1 else 0 := by
      rw [coeff_X_pow]
      congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    have hcn4 : coeff (n + 4) (X ^ (j + 2) : R⟦X⟧) = if j = n + 2 then 1 else 0 := by
      rw [coeff_X_pow]
      congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    rw [hcn, hcn2, hcn4]
    split_ifs <;> try omega
    all_goals try rw [show n + 4 - (j + 2) = 0 by omega, coeff_zero_ddchSeriesP0]
    all_goals try rw [show n + 4 - (j + 2) = 2 by omega, coeff_two_ddchSeriesP0]
    all_goals try rw [show n + 4 - (j + 2) = 4 by omega]
    all_goals push_cast; ring

/-- `ddchMatrix N` is lower triangular for every `N : ℕ`. -/
theorem ddchMatrix_isLowerTriangular (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    (ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆).IsLowerTriangular := by
  intro i j hij
  have hlt : i.1 < j.1 := OrderDual.ofDual_lt_ofDual.mpr hij
  rw [ddchMatrix_apply, coeff_ddchDiffOp_X_pow_add_two]
  simp [hlt]

/-- Diagonal entries of `ddchMatrix N`: `-(i + 1)(i + 2)`. -/
theorem ddchMatrix_diag (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ : R) (i : Fin N) :
    ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆ i i = -(((i.1 + 1 : ℕ) : R) * ((i.1 + 2 : ℕ) : R)) := by
  rw [ddchMatrix_apply, coeff_ddchDiffOp_X_pow_add_two]
  simp

/-- Determinant of `ddchMatrix N` is `∏ i : Fin N, -((i + 1)(i + 2))`. -/
theorem ddchMatrix_det (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    (ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆).det =
      ∏ i : Fin N, -(((i.1 + 1 : ℕ) : R) * ((i.1 + 2 : ℕ) : R)) := by
  rw [Matrix.det_of_isLowerTriangular _ (ddchMatrix_isLowerTriangular N A₁ A₂ A₃ A₄ A₅ A₆)]
  exact Finset.prod_congr rfl fun i _ ↦ ddchMatrix_diag N A₁ A₂ A₃ A₄ A₅ A₆ i

/-- In characteristic zero, `ddchMatrix N` has nonzero determinant for every `N : ℕ`. -/
theorem ddchMatrix_det_ne_zero [NoZeroDivisors R] [CharZero R]
    (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ : R) :
    (ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆).det ≠ 0 := by
  rw [ddchMatrix_det, Finset.prod_ne_zero_iff]
  intro i _
  exact neg_ne_zero.mpr (mul_ne_zero
    (by exact_mod_cast (show i.1 + 1 ≠ 0 by omega))
    (by exact_mod_cast (show i.1 + 2 ≠ 0 by omega)))

/-- For `(b₀, b₁) = (1, 0)`, `ddchRhs N` equals `-coeff i (ddchSeriesP0 ...)`. -/
theorem ddchRhs_eq_of_b0_one_b1_zero (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ : R) (i : Fin N) :
    ddchRhs N A₁ A₂ A₃ A₄ A₅ A₆ 1 0 i = -coeff i.1 (ddchSeriesP0 A₁ A₂ A₃ A₄ A₅ A₆) := by
  rw [ddchRhs_apply, map_one, map_zero, zero_mul, add_zero, ddchDiffOp_apply,
    PowerSeries.derivative_one, map_zero, mul_zero, mul_zero, zero_add, zero_add, mul_one]

/-- When `A₄ = A₅ = A₆ = 0`, `ddchMatrix 13` agrees with `dchMatrix13` over any field `𝕜` of
characteristic zero. -/
theorem ddchMatrix_thirteen_zero_eq_dchMatrix13 {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    (β γ δ : 𝕜) :
    ddchMatrix 13 β γ δ 0 0 0 = dchMatrix13 β γ δ := by
  ext i j
  rw [ddchMatrix_apply, coeff_ddchDiffOp_X_pow_add_two, dchMatrix13_apply]
  have hp4 : coeff 4 (ddchSeriesP0 β γ δ (0 : 𝕜) 0 0) = 0 := by
    rw [coeff_four_ddchSeriesP0]; ring
  have hpk : ∀ k : ℕ, coeff k (ddchSeriesP0 β γ δ (0 : 𝕜) 0 0) =
      if k = 2 then β else if k = 1 then γ else if k = 0 then δ else 0 := fun k ↦ by
    rw [ddchSeriesP0_of_A4_A5_A6_eq_zero, dchPolyP0_def]
    simp only [mul_zero, add_zero, map_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    split_ifs <;> first | omega | ring
  rw [hp4, hpk, zero_add]
  split_ifs <;> first | omega | ring

/-- When `A₄ = A₅ = A₆ = 0` and `(b₀, b₁) = (1, 0)`, `ddchRhs 13` agrees with `dchRhs13`. -/
theorem ddchRhs_thirteen_zero_eq_dchRhs13 {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (β γ δ : 𝕜) :
    ddchRhs 13 β γ δ 0 0 0 1 0 = dchRhs13 β γ δ := by
  ext i
  rw [ddchRhs_eq_of_b0_one_b1_zero, ddchSeriesP0_of_A4_A5_A6_eq_zero, dchPolyP0_def]
  fin_cases i <;> simp [dchRhs13_def]

section FieldSolvability

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]

/-- **Arbitrary-order matrix equation (`L339–340`, `L522`)**: for every `N : ℕ` and arbitrary
initial values `(b₀, b₁)`, the first `N` recursive coefficients `(b₂, ..., b_{N+1})` of
`ddchSeries` solve the `N × N` lower-triangular system `ddchMatrix N *ᵥ x = ddchRhs N`. -/
theorem ddchMatrix_mulVec_eq_rhs (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜) :
    ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆ *ᵥ
        (fun i : Fin N ↦ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (i.1 + 2)) =
      ddchRhs N A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ := by
  let trunc : 𝕜⟦X⟧ := C b₀ + C b₁ * X +
    ∑ j : Fin N, C (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (j.1 + 2)) * X ^ (j.1 + 2)
  have htrunc_coeff : ∀ m ≤ N + 1, coeff m trunc = ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ m := by
    intro m hm
    dsimp only [trunc]
    rw [map_add, map_add, map_sum]
    have hsum : (∑ j : Fin N,
        coeff m (C (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (j.1 + 2)) * X ^ (j.1 + 2))) =
        if 2 ≤ m then ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ m else 0 := by
      by_cases hm2 : 2 ≤ m
      · simp only [hm2, ↓reduceIte]
        let j₀ : Fin N := ⟨m - 2, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · simp [j₀, show m - 2 + 2 = m by omega]
        · intro j _ hj
          have hne : m ≠ j.1 + 2 := fun h ↦ hj (Fin.ext (by dsimp [j₀]; omega))
          simp [coeff_X_pow, hne]
        · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
      · simp only [hm2, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : m ≠ j.1 + 2 := by omega
        simp [coeff_X_pow, hne]
    rw [hsum]
    match m with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp
  have hop_zero : ∀ i : Fin N, coeff i.1 (ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ trunc) = 0 := by
    intro i
    have hcongr : ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ (fun j ↦ coeff j trunc) i.1 =
        ddchLowerCoeff A₁ A₂ A₃ A₄ A₅ A₆ (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁) i.1 :=
      ddchLowerCoeff_congr A₁ A₂ A₃ A₄ A₅ A₆ fun j hj ↦ htrunc_coeff j (by omega)
    rw [coeff_ddchDiffOp_eq, htrunc_coeff (i.1 + 2) (by omega), hcongr]
    have h0 := congrArg (coeff i.1) (ddchDiffOp_ddchSeries_eq_zero A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁)
    rw [map_zero, coeff_ddchDiffOp_eq] at h0
    simpa [coeff_ddchSeries] using h0
  ext i
  have hlin : ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ trunc =
      ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (C b₀ + C b₁ * X) +
        ∑ j : Fin N,
          ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (j.1 + 2) •
            ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (X ^ (j.1 + 2)) := by
    dsimp only [trunc]
    rw [map_add, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← PowerSeries.smul_eq_C_mul, map_smul]
  have hi := hop_zero i
  rw [hlin, map_add, map_sum] at hi
  rw [Matrix.mulVec, dotProduct, ddchRhs_apply]
  have hsum_eq : (∑ j : Fin N,
      ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆ i j * ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (j.1 + 2)) =
      ∑ j : Fin N, coeff i.1 (ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (j.1 + 2) •
        ddchDiffOp A₁ A₂ A₃ A₄ A₅ A₆ (X ^ (j.1 + 2))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ddchMatrix_apply, map_smul, smul_eq_mul, mul_comm]
  rw [hsum_eq]
  linear_combination hi

/-- **Unique solvability of the `N × N` DDCH matrix system (`L339–340`)**: any vector
`x : Fin N → 𝕜` satisfying `ddchMatrix N *ᵥ x = ddchRhs N` equals `(b₂, ..., b_{N+1})`
componentwise. -/
theorem eq_ddchCoeff_of_ddchMatrix_mulVec (N : ℕ) (A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ : 𝕜)
    {x : Fin N → 𝕜} (hx : ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆ *ᵥ x = ddchRhs N A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁)
    (i : Fin N) :
    x i = ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (i.1 + 2) := by
  have hunit : IsUnit (ddchMatrix N A₁ A₂ A₃ A₄ A₅ A₆) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (ddchMatrix_det_ne_zero N A₁ A₂ A₃ A₄ A₅ A₆))
  have hinj := Matrix.mulVec_injective_of_isUnit hunit
  have heq : x = fun j : Fin N ↦ ddchCoeff A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁ (j.1 + 2) :=
    hinj (hx.trans (ddchMatrix_mulVec_eq_rhs N A₁ A₂ A₃ A₄ A₅ A₆ b₀ b₁).symm)
  exact congrFun heq i

end FieldSolvability

end GeneralMatrix

/-! ### 3. Repaired `13 × 13` DDCH Matrix and Right-Hand Vector -/

section RepairedMatrix13

variable {𝕜 : Type*} [Field 𝕜]

/-- Repaired explicit `13 × 13` DDCH coefficient matrix (`M_DDCH` with exact `artanh^3` Taylor
coefficients `1, 1, 14/15, 818/945`). -/
def ddchMatrix13 (β γ δ A₄ A₅ A₆ : 𝕜) : Matrix (Fin 13) (Fin 13) 𝕜 :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
    else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
    else if j.1 + 3 = i.1 then γ
    else if j.1 + 4 = i.1 then A₆ + β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
    else if j.1 + 5 = i.1 then A₅
    else if j.1 + 6 = i.1 then A₄ + (1 / 3 : 𝕜) * A₆ + ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
    else if j.1 + 7 = i.1 then (2 / 3 : 𝕜) * A₅
    else if j.1 + 8 = i.1 then A₄ + (1 / 5 : 𝕜) * A₆
    else if j.1 + 9 = i.1 then (23 / 45 : 𝕜) * A₅
    else if j.1 + 10 = i.1 then (14 / 15 : 𝕜) * A₄ + (1 / 7 : 𝕜) * A₆
    else if j.1 + 11 = i.1 then (44 / 105 : 𝕜) * A₅
    else if j.1 + 12 = i.1 then (818 / 945 : 𝕜) * A₄ + (1 / 9 : 𝕜) * A₆
    else 0

/-- Definitional unfolding of `ddchMatrix13`. -/
theorem ddchMatrix13_def (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchMatrix13 β γ δ A₄ A₅ A₆ =
      Matrix.of fun i j ↦
        if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
        else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
        else if j.1 + 3 = i.1 then γ
        else if j.1 + 4 = i.1 then A₆ + β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
        else if j.1 + 5 = i.1 then A₅
        else if j.1 + 6 = i.1 then A₄ + (1 / 3 : 𝕜) * A₆ + ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
        else if j.1 + 7 = i.1 then (2 / 3 : 𝕜) * A₅
        else if j.1 + 8 = i.1 then A₄ + (1 / 5 : 𝕜) * A₆
        else if j.1 + 9 = i.1 then (23 / 45 : 𝕜) * A₅
        else if j.1 + 10 = i.1 then (14 / 15 : 𝕜) * A₄ + (1 / 7 : 𝕜) * A₆
        else if j.1 + 11 = i.1 then (44 / 105 : 𝕜) * A₅
        else if j.1 + 12 = i.1 then (818 / 945 : 𝕜) * A₄ + (1 / 9 : 𝕜) * A₆
        else 0 := by
  rfl

/-- Entrywise characterization of `ddchMatrix13`. -/
@[simp]
theorem ddchMatrix13_apply (β γ δ A₄ A₅ A₆ : 𝕜) (i j : Fin 13) :
    ddchMatrix13 β γ δ A₄ A₅ A₆ i j =
      if i.1 = j.1 then -(((i.1 + 1 : ℕ) : 𝕜) * ((i.1 + 2 : ℕ) : 𝕜))
      else if j.1 + 2 = i.1 then δ + (i.1 : 𝕜) * (3 * (i.1 : 𝕜) - 1)
      else if j.1 + 3 = i.1 then γ
      else if j.1 + 4 = i.1 then A₆ + β - ((i.1 : 𝕜) - 2) * (3 * (i.1 : 𝕜) - 5)
      else if j.1 + 5 = i.1 then A₅
      else if j.1 + 6 = i.1 then A₄ + (1 / 3 : 𝕜) * A₆ + ((i.1 : 𝕜) - 4) * ((i.1 : 𝕜) - 3)
      else if j.1 + 7 = i.1 then (2 / 3 : 𝕜) * A₅
      else if j.1 + 8 = i.1 then A₄ + (1 / 5 : 𝕜) * A₆
      else if j.1 + 9 = i.1 then (23 / 45 : 𝕜) * A₅
      else if j.1 + 10 = i.1 then (14 / 15 : 𝕜) * A₄ + (1 / 7 : 𝕜) * A₆
      else if j.1 + 11 = i.1 then (44 / 105 : 𝕜) * A₅
      else if j.1 + 12 = i.1 then (818 / 945 : 𝕜) * A₄ + (1 / 9 : 𝕜) * A₆
      else 0 := by
  rfl

/-- Repaired explicit right-hand side vector `v_DDCH` for `(b₀, b₁) = (1, 0)`. -/
def ddchRhs13 (β γ δ A₄ A₅ A₆ : 𝕜) : Fin 13 → 𝕜 :=
  ![-δ, -γ, -A₆ - β, -A₅, -A₄ - (1 / 3 : 𝕜) * A₆, -(2 / 3 : 𝕜) * A₅,
    -A₄ - (1 / 5 : 𝕜) * A₆, -(23 / 45 : 𝕜) * A₅, -(14 / 15 : 𝕜) * A₄ - (1 / 7 : 𝕜) * A₆,
    -(44 / 105 : 𝕜) * A₅, -(818 / 945 : 𝕜) * A₄ - (1 / 9 : 𝕜) * A₆,
    -(563 / 1575 : 𝕜) * A₅, -(141 / 175 : 𝕜) * A₄ - (1 / 11 : 𝕜) * A₆]

/-- Definitional unfolding of `ddchRhs13`. -/
theorem ddchRhs13_def (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchRhs13 β γ δ A₄ A₅ A₆ =
      ![-δ, -γ, -A₆ - β, -A₅, -A₄ - (1 / 3 : 𝕜) * A₆, -(2 / 3 : 𝕜) * A₅,
        -A₄ - (1 / 5 : 𝕜) * A₆, -(23 / 45 : 𝕜) * A₅, -(14 / 15 : 𝕜) * A₄ - (1 / 7 : 𝕜) * A₆,
        -(44 / 105 : 𝕜) * A₅, -(818 / 945 : 𝕜) * A₄ - (1 / 9 : 𝕜) * A₆,
        -(563 / 1575 : 𝕜) * A₅, -(141 / 175 : 𝕜) * A₄ - (1 / 11 : 𝕜) * A₆] := by
  rfl

section CharZeroMatrix13

variable [CharZero 𝕜]

/-- `ddchMatrix13` equals the general truncation `ddchMatrix 13`. -/
theorem ddchMatrix13_eq_ddchMatrix (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchMatrix13 β γ δ A₄ A₅ A₆ = ddchMatrix 13 β γ δ A₄ A₅ A₆ := by
  ext i j
  rw [ddchMatrix13_apply, ddchMatrix_apply, coeff_ddchDiffOp_X_pow_add_two]
  have hi : i.1 < 13 := i.2
  have hj : j.1 < 13 := j.2
  rcases Nat.lt_or_ge i.1 j.1 with hlt | hle
  · have hneq : ¬ i.1 = j.1 := hlt.ne
    have hgt : ∀ k : ℕ, 1 ≤ k → ¬ j.1 + k = i.1 := fun k hk h ↦ by omega
    simp [hlt, hneq, hgt 2 (by omega), hgt 3 (by omega), hgt 4 (by omega), hgt 5 (by omega),
      hgt 6 (by omega), hgt 7 (by omega), hgt 8 (by omega), hgt 9 (by omega),
      hgt 10 (by omega), hgt 11 (by omega), hgt 12 (by omega)]
  · obtain ⟨d, hd13, hd_eq⟩ : ∃ d : ℕ, d < 13 ∧ i.1 = j.1 + d :=
      ⟨i.1 - j.1, by omega, by omega⟩
    rw [hd_eq]
    have hlt_false : ∀ a b : ℕ, (a + b < a) = False := fun a b ↦ eq_false (by omega)
    simp only [Nat.add_eq_left, Nat.add_left_cancel_iff, Nat.add_le_add_iff_left,
      Nat.add_sub_add_left, hlt_false]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨
        d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · rw [coeff_one_ddchSeriesP0]; simp
    · simp [add_comm]
    · rw [coeff_three_ddchSeriesP0]; simp
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, one_div, Nat.cast_add,
        Nat.cast_ofNat, add_left_inj]
      rw [coeff_four_ddchSeriesP0]; norm_num
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        Nat.reduceSub]
      rw [coeff_five_ddchSeriesP0]; norm_num
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, one_div, Nat.reduceLeDiff,
        Nat.reduceSub]
      rw [coeff_six_ddchSeriesP0]; norm_num
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        Nat.reduceSub]
      rw [coeff_seven_ddchSeriesP0]; norm_num
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, one_div, Nat.reduceLeDiff,
        Nat.reduceSub]
      rw [coeff_eight_ddchSeriesP0]; norm_num
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceLeDiff,
        Nat.reduceSub]
      rw [coeff_nine_ddchSeriesP0]; norm_num
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff, one_div, Nat.reduceLeDiff,
        Nat.reduceSub]
      rw [coeff_ten_ddchSeriesP0]; norm_num

/-- `ddchRhs13` equals the general truncation `ddchRhs 13 ... 1 0`. -/
theorem ddchRhs13_eq_ddchRhs (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchRhs13 β γ δ A₄ A₅ A₆ = ddchRhs 13 β γ δ A₄ A₅ A₆ 1 0 := by
  ext i
  rw [ddchRhs_eq_of_b0_one_b1_zero]
  fin_cases i <;>
    simp [ddchRhs13_def, coeff_zero_ddchSeriesP0, coeff_one_ddchSeriesP0, coeff_two_ddchSeriesP0,
      coeff_three_ddchSeriesP0, coeff_four_ddchSeriesP0, coeff_five_ddchSeriesP0,
      coeff_six_ddchSeriesP0, coeff_seven_ddchSeriesP0, coeff_eight_ddchSeriesP0,
      coeff_nine_ddchSeriesP0, coeff_ten_ddchSeriesP0, coeff_eleven_ddchSeriesP0,
      coeff_twelve_ddchSeriesP0] <;>
    norm_num <;> ring

/-- Repaired `13 × 13` matrix equation for `(b₂, ..., b₁₄)` (`matrixeq`, `L330–337`). -/
theorem ddchMatrix13_mulVec_eq_rhs (β γ δ A₄ A₅ A₆ : 𝕜) :
    ddchMatrix13 β γ δ A₄ A₅ A₆ *ᵥ
        (fun i : Fin 13 ↦ ddchCoeff β γ δ A₄ A₅ A₆ 1 0 (i.1 + 2)) =
      ddchRhs13 β γ δ A₄ A₅ A₆ := by
  rw [ddchMatrix13_eq_ddchMatrix, ddchRhs13_eq_ddchRhs]
  exact ddchMatrix_mulVec_eq_rhs 13 β γ δ A₄ A₅ A₆ 1 0

/-- Unique solvability of the repaired `13 × 13` DDCH matrix equation. -/
theorem eq_ddchCoeff_of_ddchMatrix13_mulVec (β γ δ A₄ A₅ A₆ : 𝕜) {x : Fin 13 → 𝕜}
    (hx : ddchMatrix13 β γ δ A₄ A₅ A₆ *ᵥ x = ddchRhs13 β γ δ A₄ A₅ A₆) (i : Fin 13) :
    x i = ddchCoeff β γ δ A₄ A₅ A₆ 1 0 (i.1 + 2) := by
  rw [ddchMatrix13_eq_ddchMatrix, ddchRhs13_eq_ddchRhs] at hx
  exact eq_ddchCoeff_of_ddchMatrix_mulVec 13 β γ δ A₄ A₅ A₆ 1 0 hx i

/-- Reduction of `ddchMatrix13` to `dchMatrix13` when `A₄ = A₅ = A₆ = 0`. -/
theorem ddchMatrix13_zero_eq_dchMatrix13 (β γ δ : 𝕜) :
    ddchMatrix13 β γ δ 0 0 0 = dchMatrix13 β γ δ := by
  rw [ddchMatrix13_eq_ddchMatrix]
  exact ddchMatrix_thirteen_zero_eq_dchMatrix13 β γ δ

/-- Reduction of `ddchRhs13` to `dchRhs13` when `A₄ = A₅ = A₆ = 0`. -/
theorem ddchRhs13_zero_eq_dchRhs13 (β γ δ : 𝕜) :
    ddchRhs13 β γ δ 0 0 0 = dchRhs13 β γ δ := by
  rw [ddchRhs13_eq_ddchRhs]
  exact ddchRhs_thirteen_zero_eq_dchRhs13 β γ δ

end CharZeroMatrix13

end RepairedMatrix13

end Papers.arxiv_2405_16986
