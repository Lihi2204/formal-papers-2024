module

/- Source paper attribution (adapted work):
   Adapted from: Luis Chiner Carrillo, "Generalized Loci on Real Inner Product Vector Spaces",
   arXiv:2402.17884v1, https://arxiv.org/abs/2402.17884v1.
   Copyright (c) 2024 Luis Chiner Carrillo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import Papers.arxiv_2402_17884.Defs
public import Papers.arxiv_2402_17884.TriangleGeometry

/-!
# Generalized Loci Bounds Under Translation and Linear Combinations

Formalizes the Section 3 projection-based and triangle-inequality bounds for generalized loci
`generalizedLocus α x c` on arbitrary real inner product spaces (without finite-dimensionality
assumptions), together with zero-weight-sum specializations, simultaneous-bound intervals, delta
identities, concrete non-vacuity witnesses, and counterexamples for source statement discrepancies.
The conditional
projection inequalities hold for arbitrary `c : ℝ` without requiring locus membership (while the
delta identities and nonnegative-weight triangle bounds use locus membership), with explicit
nonvanishing hypotheses (`∀ i, z ≠ x i`, `∀ i, v ≠ x i`, `0 < γ`, `∀ r, β r ≠ 0`) guarding all
norm denominators.

## Main declarations

- **Signed-weight projection helpers**:
  - `Papers.arxiv_2402_17884.posWeightSum_normAddLower_add_negWeightSum_normAddUpper_le`,
    `linearWeight_le_posWeightSum_normAddUpper_add_negWeightSum_normAddLower`,
    `Papers.arxiv_2402_17884.posWeightSum_iteratedNormLower_add_negWeightSum_iteratedNormUpper_le`,
    `Papers.arxiv_2402_17884.linearWeight_sum_le_posWeightSum_iteratedNormUpper_add_negWeightSum`.
- **Translation bounds, simultaneous intervals, and zero-weight-sum specialization**:
  - `Papers.arxiv_2402_17884.focalNormSum_add_delta_eq`,
    `Papers.arxiv_2402_17884.focalNormSum_add_sub_delta_eq`,
    `Papers.arxiv_2402_17884.focalNormSum_add_le_of_nonneg`,
    `Papers.arxiv_2402_17884.sub_le_focalNormSum_add_of_nonneg`.
  - `Papers.arxiv_2402_17884.focalNormSum_add_ge_add_of_lt`,
    `Papers.arxiv_2402_17884.focalNormSum_add_le_add_of_gt`,
    `Papers.arxiv_2402_17884.focalNormSum_add_ge_sub_of_gt`,
    `Papers.arxiv_2402_17884.focalNormSum_add_le_sub_of_lt`.
  - `Papers.arxiv_2402_17884.focalNormSum_add_mem_Icc_of_cond1_cond4`,
    `Papers.arxiv_2402_17884.focalNormSum_add_mem_Icc_of_cond2_cond3`.
  - `Papers.arxiv_2402_17884.focalNormSum_add_ge_of_sum_eq_zero`,
    `Papers.arxiv_2402_17884.focalNormSum_add_le_of_sum_eq_zero`,
    `Papers.arxiv_2402_17884.focalNormSum_add_ge_of_sum_eq_zero_sub`,
    `Papers.arxiv_2402_17884.focalNormSum_add_le_of_sum_eq_zero_sub`,
    `Papers.arxiv_2402_17884.focalNormSum_add_smul_ge_of_sum_eq_zero`,
    `Papers.arxiv_2402_17884.focalNormSum_add_smul_le_of_sum_eq_zero`.
- **Two-vector addition and linear-combination bounds**:
  - `Papers.arxiv_2402_17884.focalNormSum_add_two_delta_eq`,
    `Papers.arxiv_2402_17884.focalNormSum_add_two_sub_delta_eq`,
    `Papers.arxiv_2402_17884.focalNormSum_add_two_le_of_nonneg`,
    `Papers.arxiv_2402_17884.focalNormSum_add_two_ge_two_mul_of_lt`,
    `Papers.arxiv_2402_17884.focalNormSum_add_two_le_two_mul_of_gt`,
    `Papers.arxiv_2402_17884.focalNormSum_add_two_ge_zero_of_gt`,
    `Papers.arxiv_2402_17884.focalNormSum_add_two_le_zero_of_lt`.
  - `Papers.arxiv_2402_17884.focalNormSum_linearComb_delta_eq`,
    `Papers.arxiv_2402_17884.focalNormSum_linearComb_sub_delta_eq`,
    `Papers.arxiv_2402_17884.focalNormSum_linearComb_le_of_nonneg`,
    `Papers.arxiv_2402_17884.sub_le_focalNormSum_linearComb_of_nonneg`,
    `Papers.arxiv_2402_17884.focalNormSum_linearComb_ge_add_of_lt`,
    `Papers.arxiv_2402_17884.focalNormSum_linearComb_le_add_of_gt`,
    `Papers.arxiv_2402_17884.focalNormSum_linearComb_ge_sub_of_gt`,
    `Papers.arxiv_2402_17884.focalNormSum_linearComb_le_sub_of_lt`,
    `Papers.arxiv_2402_17884.focalNormSum_linearComb_symm`.
- **Multi-vector linear-combination bounds and signed-coefficient remark**:
  - `Papers.arxiv_2402_17884.focalNormSum_sum_smul_abs_delta_eq`,
    `Papers.arxiv_2402_17884.focalNormSum_sum_smul_delta_eq`,
    `Papers.arxiv_2402_17884.focalNormSum_sum_smul_le_abs_of_nonneg`,
    `Papers.arxiv_2402_17884.focalNormSum_sum_smul_le_of_nonneg`,
    `Papers.arxiv_2402_17884.focalNormSum_sum_smul_ge_of_lt`,
    `Papers.arxiv_2402_17884.focalNormSum_sum_smul_le_of_gt`,
    `Papers.arxiv_2402_17884.focalNormSum_sum_smul_ge_abs_of_lt`,
    `Papers.arxiv_2402_17884.focalNormSum_sum_smul_le_abs_of_gt`.
- **Counterexamples and joint intended-domain witnesses**:
  - `Papers.arxiv_2402_17884.counterexample_theorem8_part4`,
    `Papers.arxiv_2402_17884.counterexample_upsilon_missing_square`,
    `Papers.arxiv_2402_17884.counterexample_multivector_part2_printed`,
    `Papers.arxiv_2402_17884.exists_theorem7_nonvacuous_witness`,
    `Papers.arxiv_2402_17884.exists_theorem8_nonvacuous_witness`,
    `Papers.arxiv_2402_17884.exists_theorem10_nonvacuous_witness`,
    `Papers.arxiv_2402_17884.exists_theorem16_nonvacuous_witness`.

## Source correspondence

Formalizes material from Luis Chiner Carrillo, *Generalized Loci on Real Inner Product Vector
Spaces* (`arXiv:2402.17884v1`, `main.tex`):

- Section 1 & Section 3.1, Theorems 2 & 9 (lines 101–168, 628–927) and simultaneous-bound
  remarks (lines 945–971): `focalNormSum_add_delta_eq`, `focalNormSum_add_sub_delta_eq`,
  `focalNormSum_add_le_of_nonneg`, `sub_le_focalNormSum_add_of_nonneg`,
  `focalNormSum_add_ge_add_of_lt`, `focalNormSum_add_le_add_of_gt`,
  `focalNormSum_add_ge_sub_of_gt`, `focalNormSum_add_le_sub_of_lt`,
  `focalNormSum_add_mem_Icc_of_cond1_cond4`, `focalNormSum_add_mem_Icc_of_cond2_cond3`.
- Section 3.1.1 (lines 1043–1095, case `∑ i, α i = 0`):
  `focalNormSum_add_ge_of_sum_eq_zero`, `focalNormSum_add_le_of_sum_eq_zero`,
  `focalNormSum_add_ge_of_sum_eq_zero_sub`, `focalNormSum_add_le_of_sum_eq_zero_sub`,
  `focalNormSum_add_smul_ge_of_sum_eq_zero`, `focalNormSum_add_smul_le_of_sum_eq_zero`.
- Section 1 & Section 3.2, Theorems 3 & 13 (lines 176–247, 1164–1256):
  `focalNormSum_add_two_delta_eq`, `focalNormSum_add_two_sub_delta_eq`,
  `focalNormSum_add_two_le_of_nonneg`, `focalNormSum_add_two_ge_two_mul_of_lt`,
  `focalNormSum_add_two_le_two_mul_of_gt`, `focalNormSum_add_two_ge_zero_of_gt`,
  `focalNormSum_add_two_le_zero_of_lt`, `counterexample_theorem8_part4`.
- Section 1 & Section 3.2, Theorems 4 & 15 (lines 252–313, 1341–1437):
  `focalNormSum_linearComb_delta_eq`, `focalNormSum_linearComb_sub_delta_eq`,
  `focalNormSum_linearComb_le_of_nonneg`, `sub_le_focalNormSum_linearComb_of_nonneg`,
  `focalNormSum_linearComb_ge_add_of_lt`, `focalNormSum_linearComb_le_add_of_gt`,
  `focalNormSum_linearComb_ge_sub_of_gt`, `focalNormSum_linearComb_le_sub_of_lt`,
  `focalNormSum_linearComb_symm`.
- Section 3.2, unlabelled multi-vector Theorem 17 and signed-coefficient Remark 18
  (lines 1500–1714):
  `focalNormSum_sum_smul_abs_delta_eq`, `focalNormSum_sum_smul_delta_eq`,
  `focalNormSum_sum_smul_le_abs_of_nonneg`, `focalNormSum_sum_smul_le_of_nonneg`,
  `focalNormSum_sum_smul_ge_of_lt`, `focalNormSum_sum_smul_le_of_gt`,
  `focalNormSum_sum_smul_ge_abs_of_lt`, `focalNormSum_sum_smul_le_abs_of_gt`,
  `counterexample_upsilon_missing_square`, `counterexample_multivector_part2_printed`.
-/

open scoped InnerProductSpace

namespace Papers.arxiv_2402_17884

public section

/-! ### Signed-weight projection helpers -/

section PointwiseBounds

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Lower bound on `linearWeight α (fun i ↦ ‖u i + w i‖)` obtained by applying `normAddLower`
at positively weighted indices and `normAddUpper` at negatively weighted indices. -/
theorem posWeightSum_normAddLower_add_negWeightSum_normAddUpper_le {n : ℕ}
    (α : Fin n → ℝ) {u w : Fin n → V} (hu : ∀ i, u i ≠ 0) :
    posWeightSum α (fun j ↦ normAddLower (u j) (w j)) +
      negWeightSum α (fun k ↦ normAddUpper (u k) (w k)) ≤
      linearWeight α (fun i ↦ ‖u i + w i‖) :=
  posWeightSum_add_negWeightSum_le_linearWeight
    (fun i ↦ normAddLower_le_norm_add (hu i) (w i))
    (fun i ↦ norm_add_le_normAddUpper (hu i) (w i))

/-- Upper bound on `linearWeight α (fun i ↦ ‖u i + w i‖)` obtained by applying `normAddUpper`
at positively weighted indices and `normAddLower` at negatively weighted indices. -/
theorem linearWeight_le_posWeightSum_normAddUpper_add_negWeightSum_normAddLower {n : ℕ}
    (α : Fin n → ℝ) {u w : Fin n → V} (hu : ∀ i, u i ≠ 0) :
    linearWeight α (fun i ↦ ‖u i + w i‖) ≤
      posWeightSum α (fun j ↦ normAddUpper (u j) (w j)) +
        negWeightSum α (fun k ↦ normAddLower (u k) (w k)) :=
  linearWeight_le_posWeightSum_add_negWeightSum
    (fun i ↦ normAddLower_le_norm_add (hu i) (w i))
    (fun i ↦ norm_add_le_normAddUpper (hu i) (w i))

/-- Lower bound on `linearWeight α (fun i ↦ ‖∑ r, u i r‖)` via `iteratedNormLower` at
positively weighted indices and `iteratedNormUpper` at negatively weighted indices. -/
theorem posWeightSum_iteratedNormLower_add_negWeightSum_iteratedNormUpper_le {n m : ℕ}
    (α : Fin n → ℝ) {u : Fin n → Fin (m + 1) → V}
    (hu0 : ∀ i, u i 0 ≠ 0) (hu : ∀ i (j : Fin m), u i j.castSucc ≠ 0) :
    posWeightSum α (fun i ↦ iteratedNormLower (u i)) +
      negWeightSum α (fun i ↦ iteratedNormUpper (u i)) ≤
      linearWeight α (fun i ↦ ‖∑ r, u i r‖) :=
  posWeightSum_add_negWeightSum_le_linearWeight
    (fun i ↦ iteratedNormLower_le_norm_sum (hu0 i))
    (fun i ↦ norm_sum_le_iteratedNormUpper (hu i))

/-- Upper bound on `linearWeight α (fun i ↦ ‖∑ r, u i r‖)` via `iteratedNormUpper` at
positively weighted indices and `iteratedNormLower` at negatively weighted indices. -/
theorem linearWeight_sum_le_posWeightSum_iteratedNormUpper_add_negWeightSum {n m : ℕ}
    (α : Fin n → ℝ) {u : Fin n → Fin (m + 1) → V}
    (hu0 : ∀ i, u i 0 ≠ 0) (hu : ∀ i (j : Fin m), u i j.castSucc ≠ 0) :
    linearWeight α (fun i ↦ ‖∑ r, u i r‖) ≤
      posWeightSum α (fun i ↦ iteratedNormUpper (u i)) +
        negWeightSum α (fun i ↦ iteratedNormLower (u i)) :=
  linearWeight_le_posWeightSum_add_negWeightSum
    (fun i ↦ iteratedNormLower_le_norm_sum (hu0 i))
    (fun i ↦ norm_sum_le_iteratedNormUpper (hu i))

end PointwiseBounds

/-! ### Vector Translation Bounds and Zero-Weight-Sum Specialization -/

section Theorem7Normed

variable {V : Type*} [NormedAddCommGroup V]

/-- Delta identity for translating a locus point `z ∈ generalizedLocus α x c` by `y`:
`∑ i, α i * (‖z - x i‖ + ‖y‖ - ‖z + y - x i‖) = c + linearWeight α (fun _ ↦ ‖y‖) -
focalNormSum α x (z + y)`. -/
theorem focalNormSum_add_delta_eq {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {z : V} (hz : z ∈ generalizedLocus α x c) (y : V) :
    ∑ i, α i * (‖z - x i‖ + ‖y‖ - ‖z + y - x i‖) =
      c + linearWeight α (fun _ ↦ ‖y‖) - focalNormSum α x (z + y) := by
  have hsum :
      (∑ i, α i * (‖z - x i‖ + ‖y‖ - ‖z + y - x i‖)) =
        (∑ i, α i * ‖z - x i‖) + (∑ i, α i * ‖y‖) - ∑ i, α i * ‖z + y - x i‖ := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum, ← focalNormSum_eq_sum, ← focalNormSum_eq_sum, ← linearWeight_def,
    mem_generalizedLocus_iff.mp hz]

/-- Dual delta identity for translating `z ∈ generalizedLocus α x c` by `y`:
`∑ i, α i * (‖z + y - x i‖ - (‖z - x i‖ - ‖y‖)) = focalNormSum α x (z + y) +
linearWeight α (fun _ ↦ ‖y‖) - c`. -/
theorem focalNormSum_add_sub_delta_eq {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {z : V} (hz : z ∈ generalizedLocus α x c) (y : V) :
    ∑ i, α i * (‖z + y - x i‖ - (‖z - x i‖ - ‖y‖)) =
      focalNormSum α x (z + y) + linearWeight α (fun _ ↦ ‖y‖) - c := by
  have hsum :
      (∑ i, α i * (‖z + y - x i‖ - (‖z - x i‖ - ‖y‖))) =
        (∑ i, α i * ‖z + y - x i‖) - ((∑ i, α i * ‖z - x i‖) - ∑ i, α i * ‖y‖) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsum, ← focalNormSum_eq_sum, ← focalNormSum_eq_sum, ← linearWeight_def,
    mem_generalizedLocus_iff.mp hz]
  ring

/-- When all weights `α i` are nonnegative and `z ∈ generalizedLocus α x c`, translation by `y`
satisfies the triangle upper bound `focalNormSum α x (z + y) ≤ c + linearWeight α (fun _ ↦ ‖y‖)`. -/
theorem focalNormSum_add_le_of_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {x : Fin n → V} {c : ℝ} {z : V} (hz : z ∈ generalizedLocus α x c) (y : V) :
    focalNormSum α x (z + y) ≤ c + linearWeight α (fun _ ↦ ‖y‖) := by
  rw [focalNormSum_eq_sum, linearWeight_def, ← mem_generalizedLocus_iff.mp hz,
    focalNormSum_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖z + y - x i‖ ≤ ‖z - x i‖ + ‖y‖ := by
    rw [add_sub_right_comm]
    exact norm_add_le (z - x i) y
  calc
    α i * ‖z + y - x i‖ ≤ α i * (‖z - x i‖ + ‖y‖) := mul_le_mul_of_nonneg_left htri (hα i)
    _ = α i * ‖z - x i‖ + α i * ‖y‖ := mul_add _ _ _

/-- When all weights `α i` are nonnegative and `z ∈ generalizedLocus α x c`, translation by `y`
satisfies the reverse-triangle lower bound
`c - linearWeight α (fun _ ↦ ‖y‖) ≤ focalNormSum α x (z + y)`. -/
theorem sub_le_focalNormSum_add_of_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {x : Fin n → V} {c : ℝ} {z : V} (hz : z ∈ generalizedLocus α x c) (y : V) :
    c - linearWeight α (fun _ ↦ ‖y‖) ≤ focalNormSum α x (z + y) := by
  rw [focalNormSum_eq_sum, linearWeight_def, ← mem_generalizedLocus_iff.mp hz,
    focalNormSum_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖z - x i‖ - ‖y‖ ≤ ‖z + y - x i‖ := by
    have hle : ‖z - x i‖ ≤ ‖z + y - x i‖ + ‖y‖ := by
      have heq : z - x i = (z + y - x i) + (-y) := by abel
      rw [heq]
      simpa only [norm_neg] using norm_add_le (z + y - x i) (-y)
    linarith
  calc
    α i * ‖z - x i‖ - α i * ‖y‖ = α i * (‖z - x i‖ - ‖y‖) := (mul_sub _ _ _).symm
    _ ≤ α i * ‖z + y - x i‖ := mul_le_mul_of_nonneg_left htri (hα i)

end Theorem7Normed

section Theorem7Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma focalNormSum_add_lower_bound {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    {z : V} (hz : ∀ i, z ≠ x i) (y : V) :
    posWeightSum α (fun j ↦ normAddLower (z - x j) y) +
      negWeightSum α (fun k ↦ normAddUpper (z - x k) y) ≤
      focalNormSum α x (z + y) := by
  rw [focalNormSum_def]
  have hrew : (fun i ↦ ‖z + y - x i‖) = (fun i ↦ ‖(z - x i) + y‖) :=
    funext fun i ↦ by rw [sub_add_eq_add_sub]
  rw [hrew]
  exact posWeightSum_normAddLower_add_negWeightSum_normAddUpper_le α
    (fun i ↦ sub_ne_zero.mpr (hz i))

private lemma focalNormSum_add_upper_bound {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    {z : V} (hz : ∀ i, z ≠ x i) (y : V) :
    focalNormSum α x (z + y) ≤
      posWeightSum α (fun j ↦ normAddUpper (z - x j) y) +
        negWeightSum α (fun k ↦ normAddLower (z - x k) y) := by
  rw [focalNormSum_def]
  have hrew : (fun i ↦ ‖z + y - x i‖) = (fun i ↦ ‖(z - x i) + y‖) :=
    funext fun i ↦ by rw [sub_add_eq_add_sub]
  rw [hrew]
  exact linearWeight_le_posWeightSum_normAddUpper_add_negWeightSum_normAddLower α
    (fun i ↦ sub_ne_zero.mpr (hz i))

/-- Part (1) of the vector-translation bound: when
`c + (∑ i, α i) * ‖y‖ - posWeightSum α (fun j ↦ normAddLower (z - x j) y) -
negWeightSum α (fun k ↦ normAddUpper (z - x k) y) < 0` with `∀ i, z ≠ x i`, we have
`c + linearWeight α (fun _ ↦ ‖y‖) ≤ focalNormSum α x (z + y)`. Holds for all `c : ℝ` without
requiring `z ∈ generalizedLocus α x c`. -/
theorem focalNormSum_add_ge_add_of_lt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h : c + (∑ i, α i) * ‖y‖ -
      posWeightSum α (fun j ↦ normAddLower (z - x j) y) -
      negWeightSum α (fun k ↦ normAddUpper (z - x k) y) < 0) :
    c + linearWeight α (fun _ ↦ ‖y‖) ≤ focalNormSum α x (z + y) := by
  have hbd := focalNormSum_add_lower_bound α x hz y
  rw [linearWeight_const]
  linarith

/-- Part (2) of the vector-translation bound: when
`0 < c + (∑ i, α i) * ‖y‖ - posWeightSum α (fun j ↦ normAddUpper (z - x j) y) -
negWeightSum α (fun k ↦ normAddLower (z - x k) y)` with `∀ i, z ≠ x i`, we have
`focalNormSum α x (z + y) ≤ c + linearWeight α (fun _ ↦ ‖y‖)`. Holds for all `c : ℝ` without
requiring `z ∈ generalizedLocus α x c`. -/
theorem focalNormSum_add_le_add_of_gt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h : 0 < c + (∑ i, α i) * ‖y‖ -
      posWeightSum α (fun j ↦ normAddUpper (z - x j) y) -
      negWeightSum α (fun k ↦ normAddLower (z - x k) y)) :
    focalNormSum α x (z + y) ≤ c + linearWeight α (fun _ ↦ ‖y‖) := by
  have hbd := focalNormSum_add_upper_bound α x hz y
  rw [linearWeight_const]
  linarith

/-- Part (3) of the vector-translation bound: when
`0 < (∑ i, α i) * ‖y‖ - c + posWeightSum α (fun j ↦ normAddLower (z - x j) y) +
negWeightSum α (fun k ↦ normAddUpper (z - x k) y)` with `∀ i, z ≠ x i`, we have
`c - linearWeight α (fun _ ↦ ‖y‖) ≤ focalNormSum α x (z + y)`. Holds for all `c : ℝ` without
requiring `z ∈ generalizedLocus α x c`. -/
theorem focalNormSum_add_ge_sub_of_gt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h : 0 < (∑ i, α i) * ‖y‖ - c +
      posWeightSum α (fun j ↦ normAddLower (z - x j) y) +
      negWeightSum α (fun k ↦ normAddUpper (z - x k) y)) :
    c - linearWeight α (fun _ ↦ ‖y‖) ≤ focalNormSum α x (z + y) := by
  have hbd := focalNormSum_add_lower_bound α x hz y
  rw [linearWeight_const]
  linarith

/-- Part (4) of the vector-translation bound: when
`(∑ i, α i) * ‖y‖ - c + posWeightSum α (fun j ↦ normAddUpper (z - x j) y) +
negWeightSum α (fun k ↦ normAddLower (z - x k) y) < 0` with `∀ i, z ≠ x i`, we have
`focalNormSum α x (z + y) ≤ c - linearWeight α (fun _ ↦ ‖y‖)`. Holds for all `c : ℝ` without
requiring `z ∈ generalizedLocus α x c`. -/
theorem focalNormSum_add_le_sub_of_lt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h : (∑ i, α i) * ‖y‖ - c +
      posWeightSum α (fun j ↦ normAddUpper (z - x j) y) +
      negWeightSum α (fun k ↦ normAddLower (z - x k) y) < 0) :
    focalNormSum α x (z + y) ≤ c - linearWeight α (fun _ ↦ ‖y‖) := by
  have hbd := focalNormSum_add_upper_bound α x hz y
  rw [linearWeight_const]
  linarith

/-- Simultaneous satisfaction of parts (1) and (4) traps `focalNormSum α x (z + y)` inside the
closed interval `[c + linearWeight α (fun _ ↦ ‖y‖), c - linearWeight α (fun _ ↦ ‖y‖)]`. -/
theorem focalNormSum_add_mem_Icc_of_cond1_cond4 {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h1 : c + (∑ i, α i) * ‖y‖ -
      posWeightSum α (fun j ↦ normAddLower (z - x j) y) -
      negWeightSum α (fun k ↦ normAddUpper (z - x k) y) < 0)
    (h4 : (∑ i, α i) * ‖y‖ - c +
      posWeightSum α (fun j ↦ normAddUpper (z - x j) y) +
      negWeightSum α (fun k ↦ normAddLower (z - x k) y) < 0) :
    focalNormSum α x (z + y) ∈
      Set.Icc (c + linearWeight α (fun _ ↦ ‖y‖)) (c - linearWeight α (fun _ ↦ ‖y‖)) :=
  ⟨focalNormSum_add_ge_add_of_lt hz y h1, focalNormSum_add_le_sub_of_lt hz y h4⟩

/-- Simultaneous satisfaction of parts (2) and (3) traps `focalNormSum α x (z + y)` inside the
closed interval `[c - linearWeight α (fun _ ↦ ‖y‖), c + linearWeight α (fun _ ↦ ‖y‖)]`. -/
theorem focalNormSum_add_mem_Icc_of_cond2_cond3 {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h2 : 0 < c + (∑ i, α i) * ‖y‖ -
      posWeightSum α (fun j ↦ normAddUpper (z - x j) y) -
      negWeightSum α (fun k ↦ normAddLower (z - x k) y))
    (h3 : 0 < (∑ i, α i) * ‖y‖ - c +
      posWeightSum α (fun j ↦ normAddLower (z - x j) y) +
      negWeightSum α (fun k ↦ normAddUpper (z - x k) y)) :
    focalNormSum α x (z + y) ∈
      Set.Icc (c - linearWeight α (fun _ ↦ ‖y‖)) (c + linearWeight α (fun _ ↦ ‖y‖)) :=
  ⟨focalNormSum_add_ge_sub_of_gt hz y h3, focalNormSum_add_le_add_of_gt hz y h2⟩

/-- Zero-weight-sum specialization of part (1): when `∑ i, α i = 0`, the lower bound collapses to
`c ≤ focalNormSum α x (z + y)` for every `y : V`. -/
theorem focalNormSum_add_ge_of_sum_eq_zero {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i = 0)
    {x : Fin n → V} {c : ℝ} {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h : c + (∑ i, α i) * ‖y‖ -
      posWeightSum α (fun j ↦ normAddLower (z - x j) y) -
      negWeightSum α (fun k ↦ normAddUpper (z - x k) y) < 0) :
    c ≤ focalNormSum α x (z + y) := by
  have hge := focalNormSum_add_ge_add_of_lt hz y h
  rw [linearWeight_const, hα, zero_mul, add_zero] at hge
  exact hge

/-- Zero-weight-sum specialization of part (2): when `∑ i, α i = 0`, the upper bound collapses to
`focalNormSum α x (z + y) ≤ c` for every `y : V`. -/
theorem focalNormSum_add_le_of_sum_eq_zero {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i = 0)
    {x : Fin n → V} {c : ℝ} {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h : 0 < c + (∑ i, α i) * ‖y‖ -
      posWeightSum α (fun j ↦ normAddUpper (z - x j) y) -
      negWeightSum α (fun k ↦ normAddLower (z - x k) y)) :
    focalNormSum α x (z + y) ≤ c := by
  have hle := focalNormSum_add_le_add_of_gt hz y h
  rw [linearWeight_const, hα, zero_mul, add_zero] at hle
  exact hle

/-- Zero-weight-sum specialization of part (3): when `∑ i, α i = 0`, the lower bound collapses to
`c ≤ focalNormSum α x (z + y)` for every `y : V`. -/
theorem focalNormSum_add_ge_of_sum_eq_zero_sub {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i = 0)
    {x : Fin n → V} {c : ℝ} {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h : 0 < (∑ i, α i) * ‖y‖ - c +
      posWeightSum α (fun j ↦ normAddLower (z - x j) y) +
      negWeightSum α (fun k ↦ normAddUpper (z - x k) y)) :
    c ≤ focalNormSum α x (z + y) := by
  have hge := focalNormSum_add_ge_sub_of_gt hz y h
  rw [linearWeight_const, hα, zero_mul, sub_zero] at hge
  exact hge

/-- Zero-weight-sum specialization of part (4): when `∑ i, α i = 0`, the upper bound collapses to
`focalNormSum α x (z + y) ≤ c` for every `y : V`. -/
theorem focalNormSum_add_le_of_sum_eq_zero_sub {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i = 0)
    {x : Fin n → V} {c : ℝ} {z : V} (hz : ∀ i, z ≠ x i) (y : V)
    (h : (∑ i, α i) * ‖y‖ - c +
      posWeightSum α (fun j ↦ normAddUpper (z - x j) y) +
      negWeightSum α (fun k ↦ normAddLower (z - x k) y) < 0) :
    focalNormSum α x (z + y) ≤ c := by
  have hle := focalNormSum_add_le_sub_of_lt hz y h
  rw [linearWeight_const, hα, zero_mul, sub_zero] at hle
  exact hle

/-- Scalar-multiple form of the zero-weight-sum lower bound: when `∑ i, α i = 0`, adding `k • y`
for any `k : ℝ` collapses the threshold to `c ≤ focalNormSum α x (z + k • y)`. -/
theorem focalNormSum_add_smul_ge_of_sum_eq_zero {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i = 0)
    {x : Fin n → V} {c : ℝ} {z : V} (hz : ∀ i, z ≠ x i) (y : V) (k : ℝ)
    (h : c + (∑ i, α i) * ‖k • y‖ -
      posWeightSum α (fun j ↦ normAddLower (z - x j) (k • y)) -
      negWeightSum α (fun i ↦ normAddUpper (z - x i) (k • y)) < 0) :
    c ≤ focalNormSum α x (z + k • y) := by
  have hge := focalNormSum_add_ge_add_of_lt hz (k • y) h
  rwa [linearWeight_const_smul_norm_eq_zero hα y k, add_zero] at hge

/-- Scalar-multiple form of the zero-weight-sum upper bound: when `∑ i, α i = 0`, adding `k • y`
for any `k : ℝ` collapses the threshold to `focalNormSum α x (z + k • y) ≤ c`. -/
theorem focalNormSum_add_smul_le_of_sum_eq_zero {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i = 0)
    {x : Fin n → V} {c : ℝ} {z : V} (hz : ∀ i, z ≠ x i) (y : V) (k : ℝ)
    (h : 0 < c + (∑ i, α i) * ‖k • y‖ -
      posWeightSum α (fun j ↦ normAddUpper (z - x j) (k • y)) -
      negWeightSum α (fun i ↦ normAddLower (z - x i) (k • y))) :
    focalNormSum α x (z + k • y) ≤ c := by
  have hle := focalNormSum_add_le_add_of_gt hz (k • y) h
  rwa [linearWeight_const_smul_norm_eq_zero hα y k, add_zero] at hle

end Theorem7Inner

/-! ### Addition of Two Locus Vectors -/

section Theorem8Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Delta identity for the sum `v + w` of two vectors `v, w ∈ generalizedLocus α x c` relative to
the doubled foci `(2 : ℝ) • x i`. -/
theorem focalNormSum_add_two_delta_eq {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v w : V} (hvL : v ∈ generalizedLocus α x c) (hwL : w ∈ generalizedLocus α x c) :
    ∑ i, α i * (‖v - x i‖ + ‖w - x i‖ - ‖v + w - (2 : ℝ) • x i‖) =
      2 * c - focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) := by
  have hsum :
      (∑ i, α i * (‖v - x i‖ + ‖w - x i‖ - ‖v + w - (2 : ℝ) • x i‖)) =
        (∑ i, α i * ‖v - x i‖) + (∑ i, α i * ‖w - x i‖) -
          ∑ i, α i * ‖v + w - (2 : ℝ) • x i‖ := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hsum, ← focalNormSum_eq_sum, ← focalNormSum_eq_sum, ← focalNormSum_eq_sum,
    mem_generalizedLocus_iff.mp hvL, mem_generalizedLocus_iff.mp hwL, two_mul]

/-- Difference delta identity for the sum `v + w` of two vectors `v, w ∈ generalizedLocus α x c`
relative to the doubled foci `(2 : ℝ) • x i`. -/
theorem focalNormSum_add_two_sub_delta_eq {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v w : V} (hvL : v ∈ generalizedLocus α x c) (hwL : w ∈ generalizedLocus α x c) :
    ∑ i, α i * (‖v + w - (2 : ℝ) • x i‖ - (‖v - x i‖ - ‖w - x i‖)) =
      focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) := by
  have hsum :
      (∑ i, α i * (‖v + w - (2 : ℝ) • x i‖ - (‖v - x i‖ - ‖w - x i‖))) =
        (∑ i, α i * ‖v + w - (2 : ℝ) • x i‖) -
          ((∑ i, α i * ‖v - x i‖) - ∑ i, α i * ‖w - x i‖) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsum, ← focalNormSum_eq_sum, ← focalNormSum_eq_sum, ← focalNormSum_eq_sum,
    mem_generalizedLocus_iff.mp hvL, mem_generalizedLocus_iff.mp hwL, sub_self, sub_zero]

/-- When all weights `α i` are nonnegative and `v, w ∈ generalizedLocus α x c`, the sum `v + w`
unconditionally satisfies `focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) ≤ 2 * c`. -/
theorem focalNormSum_add_two_le_of_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {x : Fin n → V} {c : ℝ} {v w : V}
    (hvL : v ∈ generalizedLocus α x c) (hwL : w ∈ generalizedLocus α x c) :
    focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) ≤ 2 * c := by
  rw [focalNormSum_eq_sum, two_mul]
  nth_rw 1 [← mem_generalizedLocus_iff.mp hvL]
  rw [← mem_generalizedLocus_iff.mp hwL, focalNormSum_eq_sum, focalNormSum_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have htri : ‖v + w - (2 : ℝ) • x i‖ ≤ ‖v - x i‖ + ‖w - x i‖ := by
    have heq : v + w - (2 : ℝ) • x i = (v - x i) + (w - x i) := by
      rw [two_smul]
      abel
    rw [heq]
    exact norm_add_le (v - x i) (w - x i)
  calc
    α i * ‖v + w - (2 : ℝ) • x i‖ ≤ α i * (‖v - x i‖ + ‖w - x i‖) :=
      mul_le_mul_of_nonneg_left htri (hα i)
    _ = α i * ‖v - x i‖ + α i * ‖w - x i‖ := mul_add _ _ _

end Theorem8Normed

section Theorem8Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma focalNormSum_add_two_lower_bound {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    {v : V} (hv : ∀ i, v ≠ x i) (w : V) :
    posWeightSum α (fun j ↦ normAddLower (v - x j) (w - x j)) +
      negWeightSum α (fun k ↦ normAddUpper (v - x k) (w - x k)) ≤
      focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) := by
  rw [focalNormSum_def]
  have hrew : (fun i ↦ ‖v + w - (2 : ℝ) • x i‖) = (fun i ↦ ‖(v - x i) + (w - x i)‖) :=
    funext fun i ↦ congrArg norm (by rw [two_smul]; abel)
  rw [hrew]
  exact posWeightSum_normAddLower_add_negWeightSum_normAddUpper_le α
    (fun i ↦ sub_ne_zero.mpr (hv i))

private lemma focalNormSum_add_two_upper_bound {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    {v : V} (hv : ∀ i, v ≠ x i) (w : V) :
    focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) ≤
      posWeightSum α (fun j ↦ normAddUpper (v - x j) (w - x j)) +
        negWeightSum α (fun k ↦ normAddLower (v - x k) (w - x k)) := by
  rw [focalNormSum_def]
  have hrew : (fun i ↦ ‖v + w - (2 : ℝ) • x i‖) = (fun i ↦ ‖(v - x i) + (w - x i)‖) :=
    funext fun i ↦ congrArg norm (by rw [two_smul]; abel)
  rw [hrew]
  exact linearWeight_le_posWeightSum_normAddUpper_add_negWeightSum_normAddLower α
    (fun i ↦ sub_ne_zero.mpr (hv i))

/-- Part (1) of the two-vector addition bound: when
`2 * c - posWeightSum α (fun j ↦ normAddLower (v - x j) (w - x j)) -
negWeightSum α (fun k ↦ normAddUpper (v - x k) (w - x k)) < 0` with `∀ i, v ≠ x i`, we have
`2 * c ≤ focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w)`. Holds for all `c : ℝ` without
requiring `v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_add_two_ge_two_mul_of_lt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {v : V} (hv : ∀ i, v ≠ x i) (w : V)
    (h : 2 * c -
      posWeightSum α (fun j ↦ normAddLower (v - x j) (w - x j)) -
      negWeightSum α (fun k ↦ normAddUpper (v - x k) (w - x k)) < 0) :
    2 * c ≤ focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) := by
  have hbd := focalNormSum_add_two_lower_bound α x hv w
  linarith

/-- Part (2) of the two-vector addition bound: when
`0 < 2 * c - posWeightSum α (fun j ↦ normAddUpper (v - x j) (w - x j)) -
negWeightSum α (fun k ↦ normAddLower (v - x k) (w - x k))` with `∀ i, v ≠ x i`, we have
`focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) ≤ 2 * c`. Holds for all `c : ℝ` without
requiring `v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_add_two_le_two_mul_of_gt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {v : V} (hv : ∀ i, v ≠ x i) (w : V)
    (h : 0 < 2 * c -
      posWeightSum α (fun j ↦ normAddUpper (v - x j) (w - x j)) -
      negWeightSum α (fun k ↦ normAddLower (v - x k) (w - x k))) :
    focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) ≤ 2 * c := by
  have hbd := focalNormSum_add_two_upper_bound α x hv w
  linarith

/-- Part (3) of the two-vector addition bound: when
`0 < posWeightSum α (fun j ↦ normAddLower (v - x j) (w - x j)) +
negWeightSum α (fun k ↦ normAddUpper (v - x k) (w - x k))` with `∀ i, v ≠ x i`, we have
`0 ≤ focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w)`. Holds without requiring
`v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_add_two_ge_zero_of_gt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {v : V} (hv : ∀ i, v ≠ x i) (w : V)
    (h : 0 < posWeightSum α (fun j ↦ normAddLower (v - x j) (w - x j)) +
      negWeightSum α (fun k ↦ normAddUpper (v - x k) (w - x k))) :
    0 ≤ focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) := by
  have hbd := focalNormSum_add_two_lower_bound α x hv w
  linarith

/-- Corrected part (4) of the two-vector addition bound: when
`posWeightSum α (fun j ↦ normAddUpper (v - x j) (w - x j)) +
negWeightSum α (fun k ↦ normAddLower (v - x k) (w - x k)) < 0` with `∀ i, v ≠ x i`, we have
`focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) ≤ 0`. Holds without requiring
`v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_add_two_le_zero_of_lt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {v : V} (hv : ∀ i, v ≠ x i) (w : V)
    (h : posWeightSum α (fun j ↦ normAddUpper (v - x j) (w - x j)) +
      negWeightSum α (fun k ↦ normAddLower (v - x k) (w - x k)) < 0) :
    focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) ≤ 0 := by
  have hbd := focalNormSum_add_two_upper_bound α x hv w
  linarith

end Theorem8Inner

/-! ### Linear Combinations of Two Locus Vectors -/

section Theorem10Normed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Delta identity for a nonnegative linear combination `γ • v + β • w` of two vectors
`v, w ∈ generalizedLocus α x c` relative to scaled foci `(γ + β) • x i`. -/
theorem focalNormSum_linearComb_delta_eq {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v w : V} (hvL : v ∈ generalizedLocus α x c) (hwL : w ∈ generalizedLocus α x c)
    {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    ∑ i, α i * (‖γ • (v - x i)‖ + ‖β • (w - x i)‖ -
      ‖γ • v + β • w - (γ + β) • x i‖) =
      (γ + β) * c - focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) := by
  have hsum :
      (∑ i, α i * (‖γ • (v - x i)‖ + ‖β • (w - x i)‖ -
        ‖γ • v + β • w - (γ + β) • x i‖)) =
        (∑ i, α i * ‖γ • (v - x i)‖) + (∑ i, α i * ‖β • (w - x i)‖) -
          ∑ i, α i * ‖γ • v + β • w - (γ + β) • x i‖ := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hγsum : (∑ i, α i * ‖γ • (v - x i)‖) = γ * c := by
    have hsmul : (∑ i, α i * ‖γ • (v - x i)‖) = focalNormSum α (fun i ↦ γ • x i) (γ • v) := by
      rw [focalNormSum_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_sub]
    rw [hsmul, focalNormSum_smul_of_nonneg α x v hγ, mem_generalizedLocus_iff.mp hvL]
  have hβsum : (∑ i, α i * ‖β • (w - x i)‖) = β * c := by
    have hsmul : (∑ i, α i * ‖β • (w - x i)‖) = focalNormSum α (fun i ↦ β • x i) (β • w) := by
      rw [focalNormSum_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_sub]
    rw [hsmul, focalNormSum_smul_of_nonneg α x w hβ, mem_generalizedLocus_iff.mp hwL]
  rw [hsum, hγsum, hβsum, ← focalNormSum_eq_sum, add_mul]

/-- Difference delta identity for a nonnegative linear combination `γ • v + β • w` of two
vectors `v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_linearComb_sub_delta_eq {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v w : V} (hvL : v ∈ generalizedLocus α x c) (hwL : w ∈ generalizedLocus α x c)
    {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    ∑ i, α i * (‖γ • v + β • w - (γ + β) • x i‖ -
      (‖γ • (v - x i)‖ - ‖β • (w - x i)‖)) =
      focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) - (γ - β) * c := by
  have hsum :
      (∑ i, α i * (‖γ • v + β • w - (γ + β) • x i‖ -
        (‖γ • (v - x i)‖ - ‖β • (w - x i)‖))) =
        (∑ i, α i * ‖γ • v + β • w - (γ + β) • x i‖) -
          ((∑ i, α i * ‖γ • (v - x i)‖) - ∑ i, α i * ‖β • (w - x i)‖) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hγsum : (∑ i, α i * ‖γ • (v - x i)‖) = γ * c := by
    have hsmul : (∑ i, α i * ‖γ • (v - x i)‖) = focalNormSum α (fun i ↦ γ • x i) (γ • v) := by
      rw [focalNormSum_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_sub]
    rw [hsmul, focalNormSum_smul_of_nonneg α x v hγ, mem_generalizedLocus_iff.mp hvL]
  have hβsum : (∑ i, α i * ‖β • (w - x i)‖) = β * c := by
    have hsmul : (∑ i, α i * ‖β • (w - x i)‖) = focalNormSum α (fun i ↦ β • x i) (β • w) := by
      rw [focalNormSum_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_sub]
    rw [hsmul, focalNormSum_smul_of_nonneg α x w hβ, mem_generalizedLocus_iff.mp hwL]
  rw [hsum, hγsum, hβsum, ← focalNormSum_eq_sum, sub_mul]

/-- When all weights `α i` are nonnegative, `0 ≤ γ`, `0 ≤ β`, and
`v, w ∈ generalizedLocus α x c`, the combination `γ • v + β • w` unconditionally satisfies
`focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) ≤ (γ + β) * c`. -/
theorem focalNormSum_linearComb_le_of_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {x : Fin n → V} {c : ℝ} {v w : V}
    (hvL : v ∈ generalizedLocus α x c) (hwL : w ∈ generalizedLocus α x c)
    {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) ≤ (γ + β) * c := by
  have hδ := focalNormSum_linearComb_delta_eq hvL hwL hγ hβ
  have hnonneg :
      0 ≤ ∑ i, α i * (‖γ • (v - x i)‖ + ‖β • (w - x i)‖ -
        ‖γ • v + β • w - (γ + β) • x i‖) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) ?_
    have htri : ‖γ • v + β • w - (γ + β) • x i‖ ≤ ‖γ • (v - x i)‖ + ‖β • (w - x i)‖ := by
      have heq : γ • v + β • w - (γ + β) • x i = γ • (v - x i) + β • (w - x i) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
      rw [heq]
      exact norm_add_le _ _
    linarith
  linarith

/-- When all weights `α i` are nonnegative, `0 ≤ γ`, `0 ≤ β`, and
`v, w ∈ generalizedLocus α x c`, the combination `γ • v + β • w` unconditionally satisfies
`max ((γ - β) * c) ((β - γ) * c) ≤ focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w)`. -/
theorem sub_le_focalNormSum_linearComb_of_nonneg {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {x : Fin n → V} {c : ℝ} {v w : V}
    (hvL : v ∈ generalizedLocus α x c) (hwL : w ∈ generalizedLocus α x c)
    {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) :
    max ((γ - β) * c) ((β - γ) * c) ≤
      focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) := by
  have hstep :
      ∀ {a b : ℝ} {p q : V},
        0 ≤ a → 0 ≤ b → p ∈ generalizedLocus α x c → q ∈ generalizedLocus α x c →
        (a - b) * c ≤ focalNormSum α (fun i ↦ (a + b) • x i) (a • p + b • q) := by
    intro a b p q ha hb hpL hqL
    have hδ := focalNormSum_linearComb_sub_delta_eq hpL hqL ha hb
    have hnonneg :
        0 ≤ ∑ i, α i * (‖a • p + b • q - (a + b) • x i‖ -
          (‖a • (p - x i)‖ - ‖b • (q - x i)‖)) := by
      refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) ?_
      have htri : ‖a • (p - x i)‖ - ‖b • (q - x i)‖ ≤ ‖a • p + b • q - (a + b) • x i‖ := by
        have hle : ‖a • (p - x i)‖ ≤
            ‖a • p + b • q - (a + b) • x i‖ + ‖b • (q - x i)‖ := by
          have heq :
              a • (p - x i) = (a • p + b • q - (a + b) • x i) + (-(b • (q - x i))) := by
            rw [add_smul, smul_sub, smul_sub]
            abel
          rw [heq]
          simpa only [norm_neg] using
            norm_add_le (a • p + b • q - (a + b) • x i) (-(b • (q - x i)))
        linarith
      linarith
    linarith
  refine max_le (hstep hγ hβ hvL hwL) ?_
  simpa only [add_comm β γ, add_comm (β • w) (γ • v)] using hstep hβ hγ hwL hvL

/-- Symmetry of `focalNormSum` for a linear combination `γ • v + β • w` with respect to
reordering the two terms `(γ, v)` and `(β, w)`. -/
theorem focalNormSum_linearComb_symm {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    (γ β : ℝ) (v w : V) :
    focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) =
      focalNormSum α (fun i ↦ (β + γ) • x i) (β • w + γ • v) := by
  rw [add_comm γ β, add_comm (γ • v) (β • w)]

end Theorem10Normed

section Theorem10Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma focalNormSum_linearComb_lower_bound {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    {γ : ℝ} (hγ : 0 < γ) {v : V} (hv : ∀ i, v ≠ x i) (β : ℝ) (w : V) :
    posWeightSum α (fun j ↦ normAddLower (γ • (v - x j)) (β • (w - x j))) +
      negWeightSum α (fun k ↦ normAddUpper (γ • (v - x k)) (β • (w - x k))) ≤
      focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) := by
  rw [focalNormSum_def]
  have hrew :
      (fun i ↦ ‖γ • v + β • w - (γ + β) • x i‖) =
        (fun i ↦ ‖γ • (v - x i) + β • (w - x i)‖) :=
    funext fun i ↦ congrArg norm (by rw [add_smul, smul_sub, smul_sub]; abel)
  rw [hrew]
  exact posWeightSum_normAddLower_add_negWeightSum_normAddUpper_le α
    (fun i ↦ smul_ne_zero hγ.ne' (sub_ne_zero.mpr (hv i)))

private lemma focalNormSum_linearComb_upper_bound {n : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    {γ : ℝ} (hγ : 0 < γ) {v : V} (hv : ∀ i, v ≠ x i) (β : ℝ) (w : V) :
    focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) ≤
      posWeightSum α (fun j ↦ normAddUpper (γ • (v - x j)) (β • (w - x j))) +
        negWeightSum α (fun k ↦ normAddLower (γ • (v - x k)) (β • (w - x k))) := by
  rw [focalNormSum_def]
  have hrew :
      (fun i ↦ ‖γ • v + β • w - (γ + β) • x i‖) =
        (fun i ↦ ‖γ • (v - x i) + β • (w - x i)‖) :=
    funext fun i ↦ congrArg norm (by rw [add_smul, smul_sub, smul_sub]; abel)
  rw [hrew]
  exact linearWeight_le_posWeightSum_normAddUpper_add_negWeightSum_normAddLower α
    (fun i ↦ smul_ne_zero hγ.ne' (sub_ne_zero.mpr (hv i)))

/-- Part (1) of the two-vector linear-combination bound: when `0 < γ`, `∀ i, v ≠ x i`, and
`(γ + β) * c - posWeightSum α (fun j ↦ normAddLower (γ • (v - x j)) (β • (w - x j))) -
negWeightSum α (fun k ↦ normAddUpper (γ • (v - x k)) (β • (w - x k))) < 0`, we have
`(γ + β) * c ≤ focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w)`. Holds for arbitrary
`β, c : ℝ` without requiring `0 ≤ β` or `v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_linearComb_ge_add_of_lt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {γ : ℝ} (hγ : 0 < γ) {v : V} (hv : ∀ i, v ≠ x i) (β : ℝ) (w : V)
    (h : (γ + β) * c -
      posWeightSum α (fun j ↦ normAddLower (γ • (v - x j)) (β • (w - x j))) -
      negWeightSum α (fun k ↦ normAddUpper (γ • (v - x k)) (β • (w - x k))) < 0) :
    (γ + β) * c ≤ focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) := by
  have hbd := focalNormSum_linearComb_lower_bound α x hγ hv β w
  linarith

/-- Part (2) of the two-vector linear-combination bound: when `0 < γ`, `∀ i, v ≠ x i`, and
`0 < (γ + β) * c - posWeightSum α (fun j ↦ normAddUpper (γ • (v - x j)) (β • (w - x j))) -
negWeightSum α (fun k ↦ normAddLower (γ • (v - x k)) (β • (w - x k)))`, we have
`focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) ≤ (γ + β) * c`. Holds for arbitrary
`β, c : ℝ` without requiring `0 ≤ β` or `v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_linearComb_le_add_of_gt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {γ : ℝ} (hγ : 0 < γ) {v : V} (hv : ∀ i, v ≠ x i) (β : ℝ) (w : V)
    (h : 0 < (γ + β) * c -
      posWeightSum α (fun j ↦ normAddUpper (γ • (v - x j)) (β • (w - x j))) -
      negWeightSum α (fun k ↦ normAddLower (γ • (v - x k)) (β • (w - x k)))) :
    focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) ≤ (γ + β) * c := by
  have hbd := focalNormSum_linearComb_upper_bound α x hγ hv β w
  linarith

/-- Part (3) of the two-vector linear-combination bound: when `0 < γ`, `∀ i, v ≠ x i`, and
`0 < (β - γ) * c + posWeightSum α (fun j ↦ normAddLower (γ • (v - x j)) (β • (w - x j))) +
negWeightSum α (fun k ↦ normAddUpper (γ • (v - x k)) (β • (w - x k)))`, we have
`(γ - β) * c ≤ focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w)`. Holds for arbitrary
`β, c : ℝ` without requiring `0 ≤ β` or `v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_linearComb_ge_sub_of_gt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {γ : ℝ} (hγ : 0 < γ) {v : V} (hv : ∀ i, v ≠ x i) (β : ℝ) (w : V)
    (h : 0 < (β - γ) * c +
      posWeightSum α (fun j ↦ normAddLower (γ • (v - x j)) (β • (w - x j))) +
      negWeightSum α (fun k ↦ normAddUpper (γ • (v - x k)) (β • (w - x k)))) :
    (γ - β) * c ≤ focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) := by
  have hbd := focalNormSum_linearComb_lower_bound α x hγ hv β w
  linarith

/-- Part (4) of the two-vector linear-combination bound: when `0 < γ`, `∀ i, v ≠ x i`, and
`(β - γ) * c + posWeightSum α (fun j ↦ normAddUpper (γ • (v - x j)) (β • (w - x j))) +
negWeightSum α (fun k ↦ normAddLower (γ • (v - x k)) (β • (w - x k))) < 0`, we have
`focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) ≤ (γ - β) * c`. Holds for arbitrary
`β, c : ℝ` without requiring `0 ≤ β` or `v, w ∈ generalizedLocus α x c`. -/
theorem focalNormSum_linearComb_le_sub_of_lt {n : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {γ : ℝ} (hγ : 0 < γ) {v : V} (hv : ∀ i, v ≠ x i) (β : ℝ) (w : V)
    (h : (β - γ) * c +
      posWeightSum α (fun j ↦ normAddUpper (γ • (v - x j)) (β • (w - x j))) +
      negWeightSum α (fun k ↦ normAddLower (γ • (v - x k)) (β • (w - x k))) < 0) :
    focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) ≤ (γ - β) * c := by
  have hbd := focalNormSum_linearComb_upper_bound α x hγ hv β w
  linarith

end Theorem10Inner

/-! ### Multi-Vector Linear Combination Bounds -/

section MultiVectorNormed

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Delta identity for an arbitrary real linear combination `∑ r, β r • v r` of `m` vectors
`v r ∈ generalizedLocus α x c`, using absolute coefficients `|β r|` in the threshold
`(∑ r, |β r|) * c`. -/
theorem focalNormSum_sum_smul_abs_delta_eq {n m : ℕ} {α : Fin n → ℝ} {x : Fin n → V}
    {c : ℝ} {v : Fin m → V} (hvL : ∀ r, v r ∈ generalizedLocus α x c) (β : Fin m → ℝ) :
    ∑ i, α i * ((∑ r, |β r| * ‖v r - x i‖) -
      ‖∑ r, β r • v r - (∑ r, β r) • x i‖) =
      (∑ r, |β r|) * c - focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) := by
  have hsplit :
      (∑ i, α i * ((∑ r, |β r| * ‖v r - x i‖) -
        ‖∑ r, β r • v r - (∑ r, β r) • x i‖)) =
        (∑ i, α i * ∑ r, |β r| * ‖v r - x i‖) -
          ∑ i, α i * ‖∑ r, β r • v r - (∑ r, β r) • x i‖ := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hfirst : (∑ i, α i * ∑ r, |β r| * ‖v r - x i‖) = (∑ r, |β r|) * c := by
    calc
      (∑ i, α i * ∑ r, |β r| * ‖v r - x i‖) =
          ∑ i, ∑ r, |β r| * (α i * ‖v r - x i‖) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r, |β r| * ∑ i, α i * ‖v r - x i‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ r, |β r| * c := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← focalNormSum_eq_sum, mem_generalizedLocus_iff.mp (hvL r)]
      _ = (∑ r, |β r|) * c := (Finset.sum_mul _ _ _).symm
  rw [hsplit, hfirst, ← focalNormSum_eq_sum]

/-- Delta identity for a nonnegative linear combination `∑ r, β r • v r` of `m` vectors
`v r ∈ generalizedLocus α x c`. -/
theorem focalNormSum_sum_smul_delta_eq {n m : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v : Fin m → V} (hvL : ∀ r, v r ∈ generalizedLocus α x c)
    {β : Fin m → ℝ} (hβ : ∀ r, 0 ≤ β r) :
    ∑ i, α i * ((∑ r, β r * ‖v r - x i‖) -
      ‖∑ r, β r • v r - (∑ r, β r) • x i‖) =
      (∑ r, β r) * c - focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) := by
  have h := focalNormSum_sum_smul_abs_delta_eq hvL β
  simpa only [abs_of_nonneg (hβ _)] using h

/-- Triangle-inequality bound for an arbitrary signed linear combination `∑ r, β r • v r` of
vectors `v r ∈ generalizedLocus α x c` when all weights `α i` are nonnegative:
`focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤ (∑ r, |β r|) * c`. -/
theorem focalNormSum_sum_smul_le_abs_of_nonneg {n m : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {x : Fin n → V} {c : ℝ} {v : Fin m → V} (hvL : ∀ r, v r ∈ generalizedLocus α x c)
    (β : Fin m → ℝ) :
    focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤ (∑ r, |β r|) * c := by
  have hδ := focalNormSum_sum_smul_abs_delta_eq hvL β
  have hnonneg :
      0 ≤ ∑ i, α i * ((∑ r, |β r| * ‖v r - x i‖) -
        ‖∑ r, β r • v r - (∑ r, β r) • x i‖) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) ?_
    have heq : ∑ r, β r • v r - (∑ r, β r) • x i = ∑ r, β r • (v r - x i) := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    rw [heq]
    linarith [norm_sum_smul_le_sum_abs_mul_norm β (fun r ↦ v r - x i)]
  linarith

/-- Triangle-inequality bound for a nonnegative linear combination `∑ r, β r • v r` of vectors
`v r ∈ generalizedLocus α x c` when all weights `α i` are nonnegative:
`focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤ (∑ r, β r) * c`. -/
theorem focalNormSum_sum_smul_le_of_nonneg {n m : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i)
    {x : Fin n → V} {c : ℝ} {v : Fin m → V} (hvL : ∀ r, v r ∈ generalizedLocus α x c)
    {β : Fin m → ℝ} (hβ : ∀ r, 0 ≤ β r) :
    focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤ (∑ r, β r) * c := by
  have h := focalNormSum_sum_smul_le_abs_of_nonneg hα hvL β
  simpa only [abs_of_nonneg (hβ _)] using h

end MultiVectorNormed

section MultiVectorInner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma focalNormSum_sum_smul_lower_bound {n m : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    (v : Fin (m + 1) → V) {β : Fin (m + 1) → ℝ}
    (hβ : ∀ r, β r ≠ 0) (hv : ∀ i r, v r ≠ x i) :
    posWeightSum α (fun i ↦ iteratedNormLower (fun r ↦ β r • (v r - x i))) +
      negWeightSum α (fun i ↦ iteratedNormUpper (fun r ↦ β r • (v r - x i))) ≤
      focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) := by
  rw [focalNormSum_def]
  have hrew :
      (fun i ↦ ‖∑ r, β r • v r - (∑ r, β r) • x i‖) =
        (fun i ↦ ‖∑ r, β r • (v r - x i)‖) :=
    funext fun i ↦ by simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [hrew]
  exact posWeightSum_iteratedNormLower_add_negWeightSum_iteratedNormUpper_le α
    (fun i ↦ smul_ne_zero (hβ 0) (sub_ne_zero.mpr (hv i 0)))
    (fun i j ↦ smul_ne_zero (hβ j.castSucc) (sub_ne_zero.mpr (hv i j.castSucc)))

private lemma focalNormSum_sum_smul_upper_bound {n m : ℕ} (α : Fin n → ℝ) (x : Fin n → V)
    (v : Fin (m + 1) → V) {β : Fin (m + 1) → ℝ}
    (hβ : ∀ r, β r ≠ 0) (hv : ∀ i r, v r ≠ x i) :
    focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤
      posWeightSum α (fun i ↦ iteratedNormUpper (fun r ↦ β r • (v r - x i))) +
        negWeightSum α (fun i ↦ iteratedNormLower (fun r ↦ β r • (v r - x i))) := by
  rw [focalNormSum_def]
  have hrew :
      (fun i ↦ ‖∑ r, β r • v r - (∑ r, β r) • x i‖) =
        (fun i ↦ ‖∑ r, β r • (v r - x i)‖) :=
    funext fun i ↦ by simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [hrew]
  exact linearWeight_sum_le_posWeightSum_iteratedNormUpper_add_negWeightSum α
    (fun i ↦ smul_ne_zero (hβ 0) (sub_ne_zero.mpr (hv i 0)))
    (fun i j ↦ smul_ne_zero (hβ j.castSucc) (sub_ne_zero.mpr (hv i j.castSucc)))

/-- Repaired part (1) of the multi-vector linear-combination bound: for `m + 1` vectors `v` and
nonvanishing scalars `β` with `∀ i r, v r ≠ x i`, if
`(∑ r, β r) * c - posWeightSum α (fun i ↦ iteratedNormLower (fun r ↦ β r • (v r - x i))) -
negWeightSum α (fun i ↦ iteratedNormUpper (fun r ↦ β r • (v r - x i))) < 0`, then
`(∑ r, β r) * c ≤ focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r)`. -/
theorem focalNormSum_sum_smul_ge_of_lt {n m : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v : Fin (m + 1) → V} {β : Fin (m + 1) → ℝ}
    (hβ : ∀ r, β r ≠ 0) (hv : ∀ i r, v r ≠ x i)
    (h : (∑ r, β r) * c -
      posWeightSum α (fun i ↦ iteratedNormLower (fun r ↦ β r • (v r - x i))) -
      negWeightSum α (fun i ↦ iteratedNormUpper (fun r ↦ β r • (v r - x i))) < 0) :
    (∑ r, β r) * c ≤ focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) := by
  have hbd := focalNormSum_sum_smul_lower_bound α x v hβ hv
  linarith

/-- Repaired part (2) of the multi-vector linear-combination bound: for `m + 1` vectors `v` and
nonvanishing scalars `β` with `∀ i r, v r ≠ x i`, if
`0 < (∑ r, β r) * c - posWeightSum α (fun i ↦ iteratedNormUpper (fun r ↦ β r • (v r - x i))) -
negWeightSum α (fun i ↦ iteratedNormLower (fun r ↦ β r • (v r - x i)))`, then
`focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤ (∑ r, β r) * c`. -/
theorem focalNormSum_sum_smul_le_of_gt {n m : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v : Fin (m + 1) → V} {β : Fin (m + 1) → ℝ}
    (hβ : ∀ r, β r ≠ 0) (hv : ∀ i r, v r ≠ x i)
    (h : 0 < (∑ r, β r) * c -
      posWeightSum α (fun i ↦ iteratedNormUpper (fun r ↦ β r • (v r - x i))) -
      negWeightSum α (fun i ↦ iteratedNormLower (fun r ↦ β r • (v r - x i)))) :
    focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤ (∑ r, β r) * c := by
  have hbd := focalNormSum_sum_smul_upper_bound α x v hβ hv
  linarith

/-- Signed-coefficient lower bound variant (with `(∑ r, |β r|) * c` as the threshold):
if `(∑ r, |β r|) * c - posWeightSum α (fun i ↦ iteratedNormLower ...) -
negWeightSum α (fun i ↦ iteratedNormUpper ...) < 0`, then
`(∑ r, |β r|) * c ≤ focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r)`. -/
theorem focalNormSum_sum_smul_ge_abs_of_lt {n m : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v : Fin (m + 1) → V} {β : Fin (m + 1) → ℝ}
    (hβ : ∀ r, β r ≠ 0) (hv : ∀ i r, v r ≠ x i)
    (h : (∑ r, |β r|) * c -
      posWeightSum α (fun i ↦ iteratedNormLower (fun r ↦ β r • (v r - x i))) -
      negWeightSum α (fun i ↦ iteratedNormUpper (fun r ↦ β r • (v r - x i))) < 0) :
    (∑ r, |β r|) * c ≤ focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) := by
  have hbd := focalNormSum_sum_smul_lower_bound α x v hβ hv
  linarith

/-- Signed-coefficient upper bound variant (with `(∑ r, |β r|) * c` as the threshold):
if `0 < (∑ r, |β r|) * c - posWeightSum α (fun i ↦ iteratedNormUpper ...) -
negWeightSum α (fun i ↦ iteratedNormLower ...)`, then
`focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤ (∑ r, |β r|) * c`. -/
theorem focalNormSum_sum_smul_le_abs_of_gt {n m : ℕ} {α : Fin n → ℝ} {x : Fin n → V} {c : ℝ}
    {v : Fin (m + 1) → V} {β : Fin (m + 1) → ℝ}
    (hβ : ∀ r, β r ≠ 0) (hv : ∀ i r, v r ≠ x i)
    (h : 0 < (∑ r, |β r|) * c -
      posWeightSum α (fun i ↦ iteratedNormUpper (fun r ↦ β r • (v r - x i))) -
      negWeightSum α (fun i ↦ iteratedNormLower (fun r ↦ β r • (v r - x i)))) :
    focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) ≤ (∑ r, |β r|) * c := by
  have hbd := focalNormSum_sum_smul_upper_bound α x v hβ hv
  linarith

end MultiVectorInner

/-! ### Counterexamples to Source Discrepancies and Non-Vacuity Witnesses -/

section CounterexamplesAndWitnesses

private lemma e2_norm_sq_eq (a b : ℝ) : ‖!₂[a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma e2_norm_eq_of_nonneg {a b r : ℝ} (hr : 0 ≤ r) (hsq : a ^ 2 + b ^ 2 = r ^ 2) :
    ‖!₂[a, b]‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [hsq, Real.sqrt_sq hr]

private lemma e2_inner_eq (a₁ b₁ a₂ b₂ : ℝ) :
    ⟪!₂[a₁, b₁], !₂[a₂, b₂]⟫_ℝ = a₁ * a₂ + b₁ * b₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma e2_sub_eq {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha : a₁ - a₂ = a₃) (hb : b₁ - b₂ = b₃) :
    !₂[a₁, b₁] - !₂[a₂, b₂] = !₂[a₃, b₃] := by
  subst ha hb
  ext i
  fin_cases i <;> simp

private lemma e2_add_eq {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (ha : a₁ + a₂ = a₃) (hb : b₁ + b₂ = b₃) :
    !₂[a₁, b₁] + !₂[a₂, b₂] = !₂[a₃, b₃] := by
  subst ha hb
  ext i
  fin_cases i <;> simp

private lemma e2_smul_eq {r a b : ℝ} (a' b' : ℝ) (ha : r * a = a') (hb : r * b = b') :
    r • !₂[a, b] = !₂[a', b'] := by
  subst ha hb
  ext i
  fin_cases i <;> simp

private lemma e2_sub_norm_eq {a₁ b₁ a₂ b₂ : ℝ} (r : ℝ)
    (hr : 0 ≤ r) (hsq : (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 = r ^ 2) :
    ‖!₂[a₁, b₁] - !₂[a₂, b₂]‖ = r := by
  rw [e2_sub_eq rfl rfl]
  exact e2_norm_eq_of_nonneg hr hsq

private lemma e2_normAddLower_eq {a₁ b₁ a₂ b₂ : ℝ} (r val : ℝ)
    (hr : 0 ≤ r) (hsq : a₁ ^ 2 + b₁ ^ 2 = r ^ 2)
    (hval : (a₁ ^ 2 + b₁ ^ 2 + (a₁ * a₂ + b₁ * b₂)) / r = val) :
    normAddLower !₂[a₁, b₁] !₂[a₂, b₂] = val := by
  rw [normAddLower_def, e2_norm_sq_eq, e2_inner_eq, e2_norm_eq_of_nonneg hr hsq, hval]

private lemma e2_normAddUpper_eq {a₁ b₁ a₂ b₂ : ℝ} (rad : ℝ)
    (hrad : a₂ ^ 2 + b₂ ^ 2 + (a₁ ^ 2 + b₁ ^ 2 + (a₁ * a₂ + b₁ * b₂)) ^ 2 /
      (a₁ ^ 2 + b₁ ^ 2) = rad) :
    normAddUpper !₂[a₁, b₁] !₂[a₂, b₂] = Real.sqrt rad := by
  rw [normAddUpper_def, e2_norm_sq_eq, e2_norm_sq_eq, e2_inner_eq, hrad]

private lemma e2_mem_locus_two {a₀ a₁ c d₀ d₁ : ℝ} {x₀ x₁ z : EuclideanSpace ℝ (Fin 2)}
    (h₀ : ‖z - x₀‖ = d₀) (h₁ : ‖z - x₁‖ = d₁) (heq : a₀ * d₀ + a₁ * d₁ = c) :
    z ∈ generalizedLocus ![a₀, a₁] ![x₀, x₁] c := by
  rw [mem_generalizedLocus_iff, focalNormSum_eq_sum, Fin.sum_univ_two]
  simpa [h₀, h₁] using heq

private lemma e2_ne_of_fst_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) :
    !₂[a₁, b₁] ≠ !₂[a₂, b₂] := by
  intro heq
  exact h (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq)

private lemma e2_ne_of_snd_ne {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≠ b₂) :
    !₂[a₁, b₁] ≠ !₂[a₂, b₂] := by
  intro heq
  exact h (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq)

private lemma e2_ne_zero_of_fst_ne {a b : ℝ} (h : a ≠ 0) : !₂[a, b] ≠ 0 := by
  intro heq
  exact h (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq)

private lemma e2_ne_zero_of_snd_ne {a b : ℝ} (h : b ≠ 0) : !₂[a, b] ≠ 0 := by
  intro heq
  exact h (by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq)

/-- Counterexample refuting the printed `≥ 0` conclusion of part (4) of the two-vector addition
theorem: in `EuclideanSpace ℝ (Fin 2)` with distinct foci, mixed-sign weights `![1, -2]`, and
distinct locus points `v, w ∈ generalizedLocus α x (-15)` satisfying `∀ i, v ≠ x i` and
`∀ i, w ≠ x i`, the part (4) inequality holds strictly while
`focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) < 0`. -/
theorem counterexample_theorem8_part4 :
    ∃ (α : Fin 2 → ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
      (v w : EuclideanSpace ℝ (Fin 2)),
      x 0 ≠ x 1 ∧
      (∃ j, 0 < α j) ∧
      (∃ k, α k < 0) ∧
      v ∈ generalizedLocus α x c ∧
      w ∈ generalizedLocus α x c ∧
      v ≠ w ∧
      (∀ i, v ≠ x i) ∧
      (∀ i, w ≠ x i) ∧
      posWeightSum α (fun j ↦ normAddUpper (v - x j) (w - x j)) +
        negWeightSum α (fun k ↦ normAddLower (v - x k) (w - x k)) < 0 ∧
      focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v + w) < 0 := by
  let α : Fin 2 → ℝ := ![1, -2]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[18, 0]]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[7, 0]
  let w : EuclideanSpace ℝ (Fin 2) := !₂[9, 12]
  refine ⟨α, x, -15, v, w, e2_ne_of_fst_ne (by norm_num), ⟨0, by simp [α]⟩, ⟨1, by simp [α]⟩,
    ?_, ?_, e2_ne_of_fst_ne (by norm_num), ?_, ?_, ?_, ?_⟩
  · exact e2_mem_locus_two
      (e2_sub_norm_eq 7 (by norm_num) (by norm_num))
      (e2_sub_norm_eq 11 (by norm_num) (by norm_num))
      (by norm_num)
  · exact e2_mem_locus_two
      (e2_sub_norm_eq 15 (by norm_num) (by norm_num))
      (e2_sub_norm_eq 15 (by norm_num) (by norm_num))
      (by norm_num)
  · intro i; fin_cases i <;> exact e2_ne_of_fst_ne (by norm_num)
  · intro i; fin_cases i <;> exact e2_ne_of_fst_ne (by norm_num)
  · rw [posWeightSum_def, negWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hup0 : normAddUpper (v - x 0) (w - x 0) = Real.sqrt 481 := by
      rw [show v - x 0 = !₂[7, 0] from e2_sub_eq (by norm_num) (by norm_num),
        show w - x 0 = !₂[9, 12] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddUpper_eq 481 (by norm_num)
    have hlo1 : normAddLower (v - x 1) (w - x 1) = 20 := by
      rw [show v - x 1 = !₂[-11, 0] from e2_sub_eq (by norm_num) (by norm_num),
        show w - x 1 = !₂[-9, 12] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddLower_eq 11 20 (by norm_num) (by norm_num) (by norm_num)
    have hsqrt : Real.sqrt 481 < 22 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hup0, hlo1]
    norm_num
    linarith
  · rw [focalNormSum_eq_sum, Fin.sum_univ_two]
    have hd0 : v + w - (2 : ℝ) • x 0 = !₂[16, 12] := by
      rw [show x 0 = !₂[0, 0] from rfl, e2_smul_eq 0 0 (by norm_num) (by norm_num),
        show v + w = !₂[16, 12] from e2_add_eq (by norm_num) (by norm_num)]
      exact e2_sub_eq (by norm_num) (by norm_num)
    have hd1 : v + w - (2 : ℝ) • x 1 = !₂[-20, 12] := by
      rw [show x 1 = !₂[18, 0] from rfl, e2_smul_eq 36 0 (by norm_num) (by norm_num),
        show v + w = !₂[16, 12] from e2_add_eq (by norm_num) (by norm_num)]
      exact e2_sub_eq (by norm_num) (by norm_num)
    have hn0 : ‖v + w - (2 : ℝ) • x 0‖ = 20 := by
      rw [hd0]; exact e2_norm_eq_of_nonneg (by norm_num) (by norm_num)
    have hn1 : ‖v + w - (2 : ℝ) • x 1‖ = Real.sqrt 544 := by
      rw [hd1, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp; norm_num
    have hsqrt : (23 : ℝ) < Real.sqrt 544 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hn0, hn1]
    linarith

/-- Counterexample refuting the un-squared printed upper bound `Υ` on the squared norm
`‖∑ r, u r‖ ^ 2`: for two orthogonal vectors `u = ![!₂[3, 0], !₂[0, 3]]` in
`EuclideanSpace ℝ (Fin 2)`, the un-squared formula evaluates to `12 < 18 = ‖u 0 + u 1‖ ^ 2`. -/
theorem counterexample_upsilon_missing_square :
    ∃ (m : ℕ) (u : Fin (m + 1) → EuclideanSpace ℝ (Fin 2)),
      (∀ r, u r ≠ 0) ∧
      (∑ j : Fin m,
          (‖u j.castSucc‖ ^ 2 + ⟪u j.castSucc, iteratedTailSum u j⟫_ℝ) ^ 2 /
            ‖u j.castSucc‖ ^ 2) + ‖u (Fin.last m)‖ <
        ‖∑ r, u r‖ ^ 2 := by
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[3, 0], !₂[0, 3]]
  refine ⟨1, u, fun r ↦ ?_, ?_⟩
  · fin_cases r
    · exact e2_ne_zero_of_fst_ne (by norm_num)
    · exact e2_ne_zero_of_snd_ne (by norm_num)
  · rw [Fin.sum_univ_one, Fin.sum_univ_two]
    have htail : iteratedTailSum u 0 = u 1 := by rw [iteratedTailSum_zero, Fin.sum_univ_one]; rfl
    have hsum : u 0 + u 1 = !₂[3, 3] := e2_add_eq (by norm_num) (by norm_num)
    have hn0 : ‖u 0‖ ^ 2 = 9 := by
      rw [show u 0 = (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) from rfl, e2_norm_sq_eq]; norm_num
    have hn1 : ‖u 1‖ = 3 := by
      rw [show u 1 = (!₂[0, 3] : EuclideanSpace ℝ (Fin 2)) from rfl]
      exact e2_norm_eq_of_nonneg (by norm_num) (by norm_num)
    have hinn : ⟪u 0, u 1⟫_ℝ = 0 := by
      rw [show u 0 = (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) from rfl,
        show u 1 = (!₂[0, 3] : EuclideanSpace ℝ (Fin 2)) from rfl, e2_inner_eq]; norm_num
    have hnsum : ‖(!₂[3, 3] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 18 := by
      rw [e2_norm_sq_eq]; norm_num
    rw [Fin.castSucc_zero, show Fin.last 1 = 1 from rfl, htail, hn0, hn1, hinn, hsum, hnsum]
    norm_num

/-- Counterexample showing that omitting the square on the final term of `Υ` invalidates the
resulting part (2) multi-vector locus bound as well: on `EuclideanSpace ℝ (Fin 2)` with distinct
foci `![0, !₂[4, 10]]`, weights `![13, -11]`, scalars `β = ![1, 1]`, and locus vectors
`v = ![!₂[28, 0], !₂[-8, 15]]` in `generalizedLocus α x 78`, the printed hypothesis holds
strictly while `(∑ r, β r) * c = 156 < 182 = focalNormSum α (fun i ↦ (∑ r, β r) • x i)
(∑ r, β r • v r)`. -/
theorem counterexample_multivector_part2_printed :
    ∃ (α : Fin 2 → ℝ) (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
      (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (β : Fin 2 → ℝ),
      x 0 ≠ x 1 ∧
      (∀ r, 0 < β r) ∧
      (∀ r, v r ∈ generalizedLocus α x c) ∧
      (∀ i r, v r ≠ x i) ∧
      0 < (∑ r, β r) * c -
        posWeightSum α (fun i ↦
          Real.sqrt ((∑ j : Fin 1,
            (‖β j.castSucc • (v j.castSucc - x i)‖ ^ 2 +
              ⟪β j.castSucc • (v j.castSucc - x i),
                iteratedTailSum (fun r ↦ β r • (v r - x i)) j⟫_ℝ) ^ 2 /
              ‖β j.castSucc • (v j.castSucc - x i)‖ ^ 2) +
            ‖β (Fin.last 1) • (v (Fin.last 1) - x i)‖)) -
        negWeightSum α (fun i ↦
          iteratedNormLower (fun r ↦ β r • (v r - x i))) ∧
      (∑ r, β r) * c < focalNormSum α (fun i ↦ (∑ r, β r) • x i) (∑ r, β r • v r) := by
  let α : Fin 2 → ℝ := ![13, -11]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[4, 10]]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[28, 0], !₂[-8, 15]]
  let β : Fin 2 → ℝ := ![1, 1]
  have hβsum : ∑ r, β r = 2 := by rw [Fin.sum_univ_two]; simp [β]; norm_num
  refine ⟨α, x, 78, v, β, e2_ne_of_fst_ne (by norm_num), fun r ↦ by fin_cases r <;> simp [β],
    ?_, fun i r ↦ by fin_cases i <;> fin_cases r <;> exact e2_ne_of_fst_ne (by norm_num), ?_, ?_⟩
  · intro r
    fin_cases r
    · exact e2_mem_locus_two
        (e2_sub_norm_eq 28 (by norm_num) (by norm_num))
        (e2_sub_norm_eq 26 (by norm_num) (by norm_num))
        (by norm_num)
    · exact e2_mem_locus_two
        (e2_sub_norm_eq 17 (by norm_num) (by norm_num))
        (e2_sub_norm_eq 13 (by norm_num) (by norm_num))
        (by norm_num)
  · rw [hβsum, posWeightSum_def, negWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have htail : ∀ i,
        iteratedTailSum (fun r ↦ β r • (v r - x i)) 0 = β 1 • (v 1 - x i) := fun i ↦ by
      rw [iteratedTailSum_zero, Fin.sum_univ_one]; rfl
    have hu00 : β 0 • (v 0 - x 0) = !₂[28, 0] := by
      rw [show β 0 = 1 from rfl, one_smul]; exact e2_sub_eq (by norm_num) (by norm_num)
    have hu10 : β 1 • (v 1 - x 0) = !₂[-8, 15] := by
      rw [show β 1 = 1 from rfl, one_smul]; exact e2_sub_eq (by norm_num) (by norm_num)
    have hu01 : β 0 • (v 0 - x 1) = !₂[24, -10] := by
      rw [show β 0 = 1 from rfl, one_smul]; exact e2_sub_eq (by norm_num) (by norm_num)
    have hu11 : β 1 • (v 1 - x 1) = !₂[-12, 5] := by
      rw [show β 1 = 1 from rfl, one_smul]; exact e2_sub_eq (by norm_num) (by norm_num)
    have hups0 :
        Real.sqrt ((∑ j : Fin 1,
          (‖β j.castSucc • (v j.castSucc - x 0)‖ ^ 2 +
            ⟪β j.castSucc • (v j.castSucc - x 0),
              iteratedTailSum (fun r ↦ β r • (v r - x 0)) j⟫_ℝ) ^ 2 /
            ‖β j.castSucc • (v j.castSucc - x 0)‖ ^ 2) +
          ‖β (Fin.last 1) • (v (Fin.last 1) - x 0)‖) = Real.sqrt 417 := by
      rw [Fin.sum_univ_one, Fin.castSucc_zero, show Fin.last 1 = 1 from rfl, htail 0, hu00, hu10,
        e2_norm_sq_eq, e2_inner_eq,
        e2_norm_eq_of_nonneg (by norm_num : (0 : ℝ) ≤ 17) (by norm_num)]
      norm_num
    have hlo1 : iteratedNormLower (fun r ↦ β r • (v r - x 1)) = 13 := by
      rw [iteratedNormLower_def, Fin.sum_univ_one, Fin.succ_zero_eq_one, hu01, hu11,
        e2_norm_sq_eq, e2_inner_eq,
        e2_norm_eq_of_nonneg (by norm_num : (0 : ℝ) ≤ 26) (by norm_num)]
      norm_num
    have hsqrt : Real.sqrt 417 < 21 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmax : max (13 : ℝ) 0 = 13 ∧ max (-11 : ℝ) 0 = 0 ∧
        min (13 : ℝ) 0 = 0 ∧ min (-11 : ℝ) 0 = -11 := by norm_num
    rw [hmax.1, hmax.2.1, hmax.2.2.1, hmax.2.2.2, hups0, hlo1]
    linarith
  · have hvsum : ∑ r, β r • v r = !₂[20, 15] := by
      rw [Fin.sum_univ_two]
      simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
      exact e2_add_eq (by norm_num) (by norm_num)
    rw [hβsum, hvsum, focalNormSum_eq_sum, Fin.sum_univ_two]
    have hd0 : !₂[20, 15] - (2 : ℝ) • x 0 = !₂[20, 15] := by
      rw [show x 0 = !₂[0, 0] from rfl, e2_smul_eq 0 0 (by norm_num) (by norm_num)]
      exact e2_sub_eq (by norm_num) (by norm_num)
    have hd1 : !₂[20, 15] - (2 : ℝ) • x 1 = !₂[12, -5] := by
      rw [show x 1 = !₂[4, 10] from rfl, e2_smul_eq 8 20 (by norm_num) (by norm_num)]
      exact e2_sub_eq (by norm_num) (by norm_num)
    have hn0 : ‖!₂[20, 15] - (2 : ℝ) • x 0‖ = 25 := by
      rw [hd0]; exact e2_norm_eq_of_nonneg (by norm_num) (by norm_num)
    have hn1 : ‖!₂[20, 15] - (2 : ℝ) • x 1‖ = 13 := by
      rw [hd1]; exact e2_norm_eq_of_nonneg (by norm_num) (by norm_num)
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hn0, hn1]
    norm_num

/-- Joint intended-domain non-vacuity witness showing that the hypotheses and conclusions of
parts (1) and (2) of the vector-translation theorem are simultaneously inhabited on a non-degenerate
hyperbola in `EuclideanSpace ℝ (Fin 2)` with distinct foci and mixed-sign weights `![1, -1]`. -/
theorem exists_theorem7_nonvacuous_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (c : ℝ)
      (z y₁ y₂ : EuclideanSpace ℝ (Fin 2)),
      let α : Fin 2 → ℝ := ![1, -1]
      x 0 ≠ x 1 ∧
      z ∈ generalizedLocus α x c ∧
      (∀ i, z ≠ x i) ∧
      (c + (∑ i, α i) * ‖y₁‖ -
        posWeightSum α (fun j ↦ normAddLower (z - x j) y₁) -
        negWeightSum α (fun k ↦ normAddUpper (z - x k) y₁) < 0) ∧
      c + linearWeight α (fun _ ↦ ‖y₁‖) ≤ focalNormSum α x (z + y₁) ∧
      (0 < c + (∑ i, α i) * ‖y₂‖ -
        posWeightSum α (fun j ↦ normAddUpper (z - x j) y₂) -
        negWeightSum α (fun k ↦ normAddLower (z - x k) y₂)) ∧
      focalNormSum α x (z + y₂) ≤ c + linearWeight α (fun _ ↦ ‖y₂‖) := by
  let α : Fin 2 → ℝ := ![1, -1]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[4, 0]]
  let z : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
  let y₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
  let y₂ : EuclideanSpace ℝ (Fin 2) := !₂[-4, 3]
  have hz : ∀ i, z ≠ x i := fun i ↦ by
    fin_cases i
    · exact e2_ne_of_snd_ne (by norm_num)
    · exact e2_ne_of_fst_ne (by norm_num)
  have hmax : max (1 : ℝ) 0 = 1 ∧ max (-1 : ℝ) 0 = 0 ∧
      min (1 : ℝ) 0 = 0 ∧ min (-1 : ℝ) 0 = -1 := by norm_num
  have hcond1 :
      (-2 : ℝ) + (∑ i, α i) * ‖y₁‖ -
        posWeightSum α (fun j ↦ normAddLower (z - x j) y₁) -
        negWeightSum α (fun k ↦ normAddUpper (z - x k) y₁) < 0 := by
    rw [Fin.sum_univ_two, posWeightSum_def, negWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hlo0 : normAddLower (z - x 0) y₁ = 6 := by
      rw [show z - x 0 = !₂[0, 3] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddLower_eq 3 6 (by norm_num) (by norm_num) (by norm_num)
    have hup1 : normAddUpper (z - x 1) y₁ = Real.sqrt (1381 / 25) := by
      rw [show z - x 1 = !₂[-4, 3] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddUpper_eq (1381 / 25) (by norm_num)
    have hsqrt : Real.sqrt (1381 / 25) < 38 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hmax.1, hmax.2.1, hmax.2.2.1, hmax.2.2.2, hlo0, hup1]
    linarith
  have hcond2 :
      0 < (-2 : ℝ) + (∑ i, α i) * ‖y₂‖ -
        posWeightSum α (fun j ↦ normAddUpper (z - x j) y₂) -
        negWeightSum α (fun k ↦ normAddLower (z - x k) y₂) := by
    rw [Fin.sum_univ_two, posWeightSum_def, negWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hup0 : normAddUpper (z - x 0) y₂ = Real.sqrt 61 := by
      rw [show z - x 0 = !₂[0, 3] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddUpper_eq 61 (by norm_num)
    have hlo1 : normAddLower (z - x 1) y₂ = 10 := by
      rw [show z - x 1 = !₂[-4, 3] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddLower_eq 5 10 (by norm_num) (by norm_num) (by norm_num)
    have hsqrt : Real.sqrt 61 < 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hup0, hlo1]
    norm_num
    linarith
  refine ⟨x, -2, z, y₁, y₂, e2_ne_of_fst_ne (by norm_num), ?_, hz, hcond1,
    focalNormSum_add_ge_add_of_lt hz y₁ hcond1, hcond2,
    focalNormSum_add_le_add_of_gt hz y₂ hcond2⟩
  exact e2_mem_locus_two
    (e2_sub_norm_eq 3 (by norm_num) (by norm_num))
    (e2_sub_norm_eq 5 (by norm_num) (by norm_num))
    (by norm_num)

/-- Joint intended-domain non-vacuity witness showing that parts (1) and (2) of the two-vector
addition theorem are inhabited on non-degenerate hyperbolas in `EuclideanSpace ℝ (Fin 2)` with
distinct foci, mixed-sign weights `![1, -1]`, and distinct locus points `v ≠ w`. -/
theorem exists_theorem8_nonvacuous_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (c₁ c₂ : ℝ)
      (v₁ w₁ v₂ w₂ : EuclideanSpace ℝ (Fin 2)),
      let α : Fin 2 → ℝ := ![1, -1]
      x 0 ≠ x 1 ∧
      v₁ ∈ generalizedLocus α x c₁ ∧ w₁ ∈ generalizedLocus α x c₁ ∧
      v₁ ≠ w₁ ∧ (∀ i, v₁ ≠ x i) ∧
      (2 * c₁ - posWeightSum α (fun j ↦ normAddLower (v₁ - x j) (w₁ - x j)) -
        negWeightSum α (fun k ↦ normAddUpper (v₁ - x k) (w₁ - x k)) < 0) ∧
      2 * c₁ ≤ focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v₁ + w₁) ∧
      v₂ ∈ generalizedLocus α x c₂ ∧ w₂ ∈ generalizedLocus α x c₂ ∧
      v₂ ≠ w₂ ∧ (∀ i, v₂ ≠ x i) ∧
      (0 < 2 * c₂ - posWeightSum α (fun j ↦ normAddUpper (v₂ - x j) (w₂ - x j)) -
        negWeightSum α (fun k ↦ normAddLower (v₂ - x k) (w₂ - x k))) ∧
      focalNormSum α (fun i ↦ (2 : ℝ) • x i) (v₂ + w₂) ≤ 2 * c₂ := by
  let α : Fin 2 → ℝ := ![1, -1]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[4, 0]]
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[4, 3]
  let w₁ : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, 3]
  let w₂ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hv₁ : ∀ i, v₁ ≠ x i := fun i ↦ by fin_cases i <;> exact e2_ne_of_snd_ne (by norm_num)
  have hv₂ : ∀ i, v₂ ≠ x i := fun i ↦ by fin_cases i <;> exact e2_ne_of_snd_ne (by norm_num)
  have hsqrt10 : Real.sqrt 10 < 17 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcond1 :
      2 * (2 : ℝ) - posWeightSum α (fun j ↦ normAddLower (v₁ - x j) (w₁ - x j)) -
        negWeightSum α (fun k ↦ normAddUpper (v₁ - x k) (w₁ - x k)) < 0 := by
    rw [posWeightSum_def, negWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hlo0 : normAddLower (v₁ - x 0) (w₁ - x 0) = 37 / 5 := by
      rw [show v₁ - x 0 = !₂[4, 3] from e2_sub_eq (by norm_num) (by norm_num),
        show w₁ - x 0 = !₂[3, 0] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddLower_eq 5 (37 / 5) (by norm_num) (by norm_num) (by norm_num)
    have hup1 : normAddUpper (v₁ - x 1) (w₁ - x 1) = Real.sqrt 10 := by
      rw [show v₁ - x 1 = !₂[0, 3] from e2_sub_eq (by norm_num) (by norm_num),
        show w₁ - x 1 = !₂[-1, 0] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddUpper_eq 10 (by norm_num)
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hlo0, hup1]
    norm_num
    linarith
  have hcond2 :
      0 < 2 * (-2 : ℝ) - posWeightSum α (fun j ↦ normAddUpper (v₂ - x j) (w₂ - x j)) -
        negWeightSum α (fun k ↦ normAddLower (v₂ - x k) (w₂ - x k)) := by
    rw [posWeightSum_def, negWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hup0 : normAddUpper (v₂ - x 0) (w₂ - x 0) = Real.sqrt 10 := by
      rw [show v₂ - x 0 = !₂[0, 3] from e2_sub_eq (by norm_num) (by norm_num),
        show w₂ - x 0 = !₂[1, 0] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddUpper_eq 10 (by norm_num)
    have hlo1 : normAddLower (v₂ - x 1) (w₂ - x 1) = 37 / 5 := by
      rw [show v₂ - x 1 = !₂[-4, 3] from e2_sub_eq (by norm_num) (by norm_num),
        show w₂ - x 1 = !₂[-3, 0] from e2_sub_eq (by norm_num) (by norm_num)]
      exact e2_normAddLower_eq 5 (37 / 5) (by norm_num) (by norm_num) (by norm_num)
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hup0, hlo1]
    norm_num
    linarith
  refine ⟨x, 2, -2, v₁, w₁, v₂, w₂, e2_ne_of_fst_ne (by norm_num), ?_, ?_,
    e2_ne_of_fst_ne (by norm_num), hv₁, hcond1,
    focalNormSum_add_two_ge_two_mul_of_lt hv₁ w₁ hcond1, ?_, ?_,
    e2_ne_of_fst_ne (by norm_num), hv₂, hcond2,
    focalNormSum_add_two_le_two_mul_of_gt hv₂ w₂ hcond2⟩
  · exact e2_mem_locus_two
      (e2_sub_norm_eq 5 (by norm_num) (by norm_num))
      (e2_sub_norm_eq 3 (by norm_num) (by norm_num))
      (by norm_num)
  · exact e2_mem_locus_two
      (e2_sub_norm_eq 3 (by norm_num) (by norm_num))
      (e2_sub_norm_eq 1 (by norm_num) (by norm_num))
      (by norm_num)
  · exact e2_mem_locus_two
      (e2_sub_norm_eq 3 (by norm_num) (by norm_num))
      (e2_sub_norm_eq 5 (by norm_num) (by norm_num))
      (by norm_num)
  · exact e2_mem_locus_two
      (e2_sub_norm_eq 1 (by norm_num) (by norm_num))
      (e2_sub_norm_eq 3 (by norm_num) (by norm_num))
      (by norm_num)

/-- Joint intended-domain non-vacuity witness showing that part (1) of the two-vector
linear-combination theorem (`focalNormSum_linearComb_ge_add_of_lt`) is inhabited on a
non-degenerate hyperbola in `EuclideanSpace ℝ (Fin 2)` with distinct foci, mixed-sign weights
`![1, -1]`, distinct locus points `v ≠ w`, and distinct positive scalars `γ = 2`, `β = 3`. -/
theorem exists_theorem10_nonvacuous_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (c γ β : ℝ)
      (v w : EuclideanSpace ℝ (Fin 2)),
      let α : Fin 2 → ℝ := ![1, -1]
      x 0 ≠ x 1 ∧
      0 < γ ∧ 0 < β ∧
      v ∈ generalizedLocus α x c ∧
      w ∈ generalizedLocus α x c ∧
      v ≠ w ∧
      (∀ i, v ≠ x i) ∧
      ((γ + β) * c -
        posWeightSum α (fun j ↦ normAddLower (γ • (v - x j)) (β • (w - x j))) -
        negWeightSum α (fun k ↦ normAddUpper (γ • (v - x k)) (β • (w - x k))) < 0) ∧
      (γ + β) * c ≤ focalNormSum α (fun i ↦ (γ + β) • x i) (γ • v + β • w) := by
  let α : Fin 2 → ℝ := ![1, -1]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[4, 0]]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[4, 3]
  let w : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  have hv : ∀ i, v ≠ x i := fun i ↦ by fin_cases i <;> exact e2_ne_of_snd_ne (by norm_num)
  have hsqrt45 : Real.sqrt 45 < 36 / 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcond :
      ((2 : ℝ) + 3) * 2 -
        posWeightSum α (fun j ↦ normAddLower ((2 : ℝ) • (v - x j)) ((3 : ℝ) • (w - x j))) -
        negWeightSum α (fun k ↦ normAddUpper ((2 : ℝ) • (v - x k)) ((3 : ℝ) • (w - x k))) < 0 := by
    rw [posWeightSum_def, negWeightSum_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hlo0 : normAddLower ((2 : ℝ) • (v - x 0)) ((3 : ℝ) • (w - x 0)) = 86 / 5 := by
      rw [show v - x 0 = !₂[4, 3] from e2_sub_eq (by norm_num) (by norm_num),
        show w - x 0 = !₂[3, 0] from e2_sub_eq (by norm_num) (by norm_num),
        e2_smul_eq 8 6 (by norm_num) (by norm_num),
        e2_smul_eq 9 0 (by norm_num) (by norm_num)]
      exact e2_normAddLower_eq 10 (86 / 5) (by norm_num) (by norm_num) (by norm_num)
    have hup1 : normAddUpper ((2 : ℝ) • (v - x 1)) ((3 : ℝ) • (w - x 1)) = Real.sqrt 45 := by
      rw [show v - x 1 = !₂[0, 3] from e2_sub_eq (by norm_num) (by norm_num),
        show w - x 1 = !₂[-1, 0] from e2_sub_eq (by norm_num) (by norm_num),
        e2_smul_eq 0 6 (by norm_num) (by norm_num),
        e2_smul_eq (-3) 0 (by norm_num) (by norm_num)]
      exact e2_normAddUpper_eq 45 (by norm_num)
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hlo0, hup1]
    norm_num
    linarith
  refine ⟨x, 2, 2, 3, v, w, e2_ne_of_fst_ne (by norm_num), by norm_num, by norm_num, ?_, ?_,
    e2_ne_of_fst_ne (by norm_num), hv, hcond,
    focalNormSum_linearComb_ge_add_of_lt (γ := 2) (c := 2) (by norm_num) hv 3 w hcond⟩
  · exact e2_mem_locus_two
      (e2_sub_norm_eq 5 (by norm_num) (by norm_num))
      (e2_sub_norm_eq 3 (by norm_num) (by norm_num))
      (by norm_num)
  · exact e2_mem_locus_two
      (e2_sub_norm_eq 3 (by norm_num) (by norm_num))
      (e2_sub_norm_eq 1 (by norm_num) (by norm_num))
      (by norm_num)

/-- Non-vacuity witness for the inner-product Law of Cosines
(`norm_add_sq_eq_norm_sq_add_norm_sq_add_two_mul_cos_angle`) on `EuclideanSpace ℝ (Fin 2)` with
non-orthogonal nonzero vectors `(3, 0)` and `(3, 4)`. -/
theorem exists_theorem16_nonvacuous_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x ≠ 0 ∧ y ≠ 0 ∧ ⟪x, y⟫_ℝ ≠ 0 ∧
      ‖x‖ = 3 ∧ ‖y‖ = 5 ∧ ‖x + y‖ ^ 2 = 52 ∧
      Real.cos (InnerProductGeometry.angle x y) = 3 / 5 ∧
      ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 +
        2 * ‖x‖ * ‖y‖ * Real.cos (InnerProductGeometry.angle x y) := by
  have hxnorm : ‖(!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 3 :=
    e2_norm_eq_of_nonneg (by norm_num) (by norm_num)
  have hynorm : ‖(!₂[(3 : ℝ), 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 :=
    e2_norm_eq_of_nonneg (by norm_num) (by norm_num)
  have hxysum : (!₂[(3 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) + !₂[3, 4] = !₂[6, 4] :=
    e2_add_eq (by norm_num) (by norm_num)
  refine ⟨!₂[3, 0], !₂[3, 4], e2_ne_zero_of_fst_ne (by norm_num),
    e2_ne_zero_of_fst_ne (by norm_num), ?_, hxnorm, hynorm, ?_, ?_,
    norm_add_sq_eq_norm_sq_add_norm_sq_add_two_mul_cos_angle !₂[3, 0] !₂[3, 4]⟩
  · rw [e2_inner_eq]
    norm_num
  · rw [hxysum, e2_norm_sq_eq]
    norm_num
  · rw [InnerProductGeometry.cos_angle, e2_inner_eq, hxnorm, hynorm]
    norm_num

end CounterexamplesAndWitnesses

end

end Papers.arxiv_2402_17884
