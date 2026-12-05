module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MurphyKate Montee,
   "Finding Fibonacci in the Hyperbolic Plane", arXiv:2404.04389 (v1),
   https://arxiv.org/abs/2404.04389v1. Original paper copyright (c) 2024 MurphyKate Montee,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2404_04389.DiskRecurrence
public import Papers.arxiv_2404_04389.EuclideanDisk
public import Papers.arxiv_2404_04389.HyperbolicGeometry

/-!
# Main Theorems for `arXiv:2404.04389v1`: Perimeter, Area, Asymptotics, and Isoperimetry

This module synthesizes the combinatorial recurrence on $X_7$ (`DiskRecurrence`), the Fibonacci
matrix and telescoping identities (`FibonacciIdentities`), the Euclidean hexagonal disk formulas on
$X_6$ (`EuclideanDisk`), and the hyperbolic/Euclidean plane geometry (`HyperbolicGeometry`) to
prove all headline results of MurphyKate Montee's *"Finding Fibonacci in the Hyperbolic Plane"*
(`arXiv:2404.04389v1`):

## Main declarations

- **Perimeter of $D_7(r)$**:
  `Papers.arxiv_2404_04389.combPerimeter_X7_eq`,
  `Papers.arxiv_2404_04389.combPerimeter_X7_succ_eq_matrix_sum`,
  `Papers.arxiv_2404_04389.combPerimeter_X7_small_values`,
  `Papers.arxiv_2404_04389.combPerimeter_X7_exponential_lower`,
  `Papers.arxiv_2404_04389.combPerimeter_X6_lt_combPerimeter_X7`,
  `Papers.arxiv_2404_04389.tendsto_combPerimeter_X6_div_X7_zero`.
- **Area of $D_7(r)$**:
  `Papers.arxiv_2404_04389.combArea_X7_intCast_eq`,
  `Papers.arxiv_2404_04389.combArea_X7_eq`,
  `Papers.arxiv_2404_04389.combArea_X7_small_values`,
  `Papers.arxiv_2404_04389.combArea_X7_diff_small_values`.
- **Asymptotic area-to-perimeter limit and linear isoperimetric inequalities**:
  `Papers.arxiv_2404_04389.tendsto_combArea_div_combPerimeter_X7`,
  `Papers.arxiv_2404_04389.combPerimeter_X7_ge_div_seven`,
  `Papers.arxiv_2404_04389.combArea_X7_le_seven_mul_combPerimeter`,
  `Papers.arxiv_2404_04389.combArea_div_combPerimeter_X7_le_seven`,
  `Papers.arxiv_2404_04389.combArea_X7_lt_sqrt_five_mul_combPerimeter`,
  `Papers.arxiv_2404_04389.combArea_div_combPerimeter_X7_lt_sqrt_five`,
  `Papers.arxiv_2404_04389.combPerimeter_X7_ge_div_sqrt_five`,
  `Papers.arxiv_2404_04389.not_comb_isoperimetric_above_inv_sqrt_five`.
- **Geometric hyperbolic isoperimetry vs. Euclidean scaling failure**:
  `Papers.arxiv_2404_04389.hyperbolic_X7_geometric_isoperimetric`,
  `Papers.arxiv_2404_04389.not_exists_comb_linear_isoperimetric_X6`,
  `Papers.arxiv_2404_04389.not_exists_geometric_linear_isoperimetric_X6`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2404.04389v1`):

- Section 1 (`main.tex` lines 78–101): `combPerimeter_X6_eq`,
  `combPerimeter_X7_eq`, `combPerimeter_X7_small_values`.
- Section 2 (`main.tex` lines 134–163):
  `combPerimeter_X7_succ_eq_matrix_sum`.
- Section 3 (`main.tex` lines 174–191): `combPerimeter_X7_exponential_lower`,
  `hyperbolic_X7_geometric_isoperimetric`, `not_exists_comb_linear_isoperimetric_X6`,
  `not_exists_geometric_linear_isoperimetric_X6`.
- Section 4 (`main.tex` lines 207–264):
  `combArea_X7_intCast_eq`, `combArea_X7_eq`, `combArea_X7_small_values`,
  `combArea_X7_diff_small_values`, `tendsto_combArea_div_combPerimeter_X7`,
  `combPerimeter_X7_ge_div_seven`, `combArea_div_combPerimeter_X7_lt_sqrt_five`.

## Formalization Notes

See `Papers/arxiv_2404_04389/ErrataCounterexamples.lean` and `README.md#formalization-notes`
for the five statement/table discrepancies in `main.tex` (`arXiv:2404.04389v1`) and their formal
refutations on `X7`.
-/

public section

namespace Papers.arxiv_2404_04389

open MeasureTheory

/-! ### 1. Combinatorial Perimeter Formula $P_7(r) = 7 F_{2r}$ and Exponential Growth -/

/-- Exact combinatorial perimeter of the radius-`r` disk in `X7`:
`combPerimeter X7 .center r = 7 * Nat.fib (2 * r)` for all `r : ℕ`. -/
theorem combPerimeter_X7_eq (r : ℕ) :
    combPerimeter X7 .center r = 7 * Nat.fib (2 * r) := by
  cases r with
  | zero => simp
  | succ k =>
    rw [← blueCount_add_yellowCount_succ k,
      blueCount_eq_seven_mul_fib (Nat.le_add_left 1 k),
      yellowCount_eq_seven_mul_fib (Nat.le_add_left 1 k),
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
      show 2 * (k + 1) - 2 = 2 * k by omega,
      ← mul_add, add_comm (Nat.fib (2 * k + 1)), ← Nat.fib_add_two,
      show 2 * k + 2 = 2 * (k + 1) by ring]

/-- Matrix-power expression for `combPerimeter X7 .center (r + 1)` via `diskRecMatrix ^ r`:
the boundary vertex counts `(B_{r+1}, Y_{r+1})` sum to `7 * Nat.fib (2 * (r + 1))`. -/
theorem combPerimeter_X7_succ_eq_matrix_sum (r : ℕ) :
    combPerimeter X7 .center (r + 1) =
        ((diskRecMatrix ^ r).mulVec ![7, 0]) 0 +
          ((diskRecMatrix ^ r).mulVec ![7, 0]) 1 ∧
      ((diskRecMatrix ^ r).mulVec ![7, 0]) 0 +
          ((diskRecMatrix ^ r).mulVec ![7, 0]) 1 =
        7 * Nat.fib (2 * (r + 1)) := by
  have hvec := blueCount_yellowCount_vec_eq_pow_mulVec r
  have h0 : blueCount (r + 1) = ((diskRecMatrix ^ r).mulVec ![7, 0]) 0 :=
    congr_fun hvec 0
  have h1 : yellowCount (r + 1) = ((diskRecMatrix ^ r).mulVec ![7, 0]) 1 :=
    congr_fun hvec 1
  have hsum : combPerimeter X7 .center (r + 1) =
      ((diskRecMatrix ^ r).mulVec ![7, 0]) 0 + ((diskRecMatrix ^ r).mulVec ![7, 0]) 1 := by
    rw [← blueCount_add_yellowCount_succ r, h0, h1]
  exact ⟨hsum, hsum.symm.trans (combPerimeter_X7_eq (r + 1))⟩

/-- Exact values of `combPerimeter X7 .center r` for `r = 1, ..., 6`. -/
theorem combPerimeter_X7_small_values :
    combPerimeter X7 .center 1 = 7 ∧
      combPerimeter X7 .center 2 = 21 ∧
      combPerimeter X7 .center 3 = 56 ∧
      combPerimeter X7 .center 4 = 147 ∧
      combPerimeter X7 .center 5 = 385 ∧
      combPerimeter X7 .center 6 = 1008 := by
  simp only [combPerimeter_X7_eq]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Exponential lower bound `7 * Real.goldenRatio ^ (2 * r - 2) ≤ P_7(r)` for `1 ≤ r`. -/
theorem combPerimeter_X7_exponential_lower {r : ℕ} (hr : 1 ≤ r) :
    7 * Real.goldenRatio ^ (2 * r - 2) ≤ (combPerimeter X7 .center r : ℝ) := by
  rw [combPerimeter_X7_eq r]
  push_cast
  exact seven_mul_goldenRatio_pow_le_perim_expr hr

/-- For every positive radius `1 ≤ r`, the hyperbolic disk perimeter `P_7(r)` strictly exceeds
the Euclidean hexagonal disk perimeter `P_6(r) = 6 * r`. -/
theorem combPerimeter_X6_lt_combPerimeter_X7 (p : ℤ × ℤ) {r : ℕ} (hr : 1 ≤ r) :
    combPerimeter X6 p r < combPerimeter X7 .center r := by
  rw [combPerimeter_X6_eq p r, combPerimeter_X7_eq r]
  have hle : r ≤ Nat.fib (2 * r) := by
    rcases (by omega : r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | hr3
    · decide
    · decide
    · exact le_trans (by omega : r ≤ 2 * r) (Nat.le_fib_self (by omega))
  omega

/-- Ratio comparison between Euclidean linear growth `P_6(r) = 6r` and hyperbolic exponential
growth `P_7(r) = 7 F_{2r}`: `P_6(r) / P_7(r) → 0` as `r → ∞`. -/
theorem tendsto_combPerimeter_X6_div_X7_zero (p : ℤ × ℤ) :
    Filter.Tendsto
      (fun r : ℕ ↦ (combPerimeter X6 p r : ℝ) / (combPerimeter X7 .center r : ℝ))
      Filter.atTop (nhds 0) := by
  have h1 : ∀ᶠ r : ℕ in Filter.atTop,
      0 ≤ (combPerimeter X6 p r : ℝ) / (combPerimeter X7 .center r : ℝ) :=
    Filter.Eventually.of_forall fun r ↦ by positivity
  have h2 : ∀ᶠ r : ℕ in Filter.atTop,
      (combPerimeter X6 p r : ℝ) / (combPerimeter X7 .center r : ℝ) ≤
        ((6 * r : ℕ) : ℝ) / (7 * Real.goldenRatio ^ (2 * r - 2)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
    rw [combPerimeter_X6_eq p r]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity)
      (combPerimeter_X7_exponential_lower hr)
  have hbound : Filter.Tendsto
      (fun r : ℕ ↦ ((6 * r : ℕ) : ℝ) / (7 * Real.goldenRatio ^ (2 * r - 2)))
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun r : ℕ ↦ (r : ℝ) / (Real.goldenRatio ^ 2) ^ r)
        Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_pow_const_div_const_pow_of_one_lt 1 (by
          have := Real.one_lt_goldenRatio
          nlinarith : (1 : ℝ) < Real.goldenRatio ^ 2))
    have hscaled : Filter.Tendsto
        (fun r : ℕ ↦ (6 * Real.goldenRatio ^ 2 / 7) * ((r : ℝ) / (Real.goldenRatio ^ 2) ^ r))
        Filter.atTop (nhds ((6 * Real.goldenRatio ^ 2 / 7) * 0)) :=
      tendsto_const_nhds.mul hpow
    rw [mul_zero] at hscaled
    refine hscaled.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
    dsimp only
    have hφ : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
    have hpow_eq : Real.goldenRatio ^ (2 * r - 2) =
        (Real.goldenRatio ^ 2) ^ r / Real.goldenRatio ^ 2 := by
      have hidx : 2 * r = (2 * r - 2) + 2 := by omega
      calc
        Real.goldenRatio ^ (2 * r - 2)
          = Real.goldenRatio ^ ((2 * r - 2) + 2) / Real.goldenRatio ^ 2 := by
            rw [pow_add, mul_div_cancel_right₀ _ (pow_ne_zero 2 hφ)]
        _ = (Real.goldenRatio ^ 2) ^ r / Real.goldenRatio ^ 2 := by
            rw [← hidx, pow_mul]
    rw [Nat.cast_mul, Nat.cast_ofNat, hpow_eq]
    field_simp [hφ]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound h1 h2

/-! ### 2. Combinatorial Area Formula $A(r) = 7(4F_{2r-2} + 3F_{2r-3} - 2)$ -/

/-- All-radius signed-integer combinatorial area formula in `X7`:
`(combArea X7 .center r : ℤ) = 7 * (4 * Int.fib (2 * r - 2) + 3 * Int.fib (2 * r - 3) - 2)`
for every `r : ℕ` (including `r = 0` and `r = 1`). -/
theorem combArea_X7_intCast_eq (r : ℕ) :
    (combArea X7 .center r : ℤ) =
      7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) :=
  area_seq_intCast_eq_intFib combArea_X7_zero combArea_X7_one
    (fun _ hk ↦ combArea_X7_step_fib hk) r

/-- Natural-number combinatorial area formula in `X7` for `2 ≤ r`:
`combArea X7 .center r = 7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2)`. -/
theorem combArea_X7_eq {r : ℕ} (hr : 2 ≤ r) :
    combArea X7 .center r = 7 * (4 * Nat.fib (2 * r - 2) + 3 * Nat.fib (2 * r - 3) - 2) :=
  area_seq_eq_nat combArea_X7_one (fun _ hk ↦ combArea_X7_step_fib hk) hr

/-- Exact values of `combArea X7 .center r` for `r = 0, ..., 6`. -/
theorem combArea_X7_small_values :
    combArea X7 .center 0 = 0 ∧
      combArea X7 .center 1 = 7 ∧
      combArea X7 .center 2 = 35 ∧
      combArea X7 .center 3 = 112 ∧
      combArea X7 .center 4 = 315 ∧
      combArea X7 .center 5 = 847 ∧
      combArea X7 .center 6 = 2240 := by
  refine ⟨combArea_X7_zero, combArea_X7_one, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [combArea_X7_eq (by decide)]
      decide

/-- Exact shell area differences `combArea X7 .center r - combArea X7 .center (r - 1)` for
`r = 1, ..., 6`. -/
theorem combArea_X7_diff_small_values :
    combArea X7 .center 1 - combArea X7 .center 0 = 7 ∧
      combArea X7 .center 2 - combArea X7 .center 1 = 28 ∧
      combArea X7 .center 3 - combArea X7 .center 2 = 77 ∧
      combArea X7 .center 4 - combArea X7 .center 3 = 203 ∧
      combArea X7 .center 5 - combArea X7 .center 4 = 532 ∧
      combArea X7 .center 6 - combArea X7 .center 5 = 1393 := by
  rcases combArea_X7_small_values with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  rw [h0, h1, h2, h3, h4, h5, h6]
  decide

/-! ### 3. Asymptotic Area-to-Perimeter Ratio $\sqrt{5}$ and Linear Isoperimetry -/

private lemma combArea_X7_real_eq (r : ℕ) :
    (combArea X7 .center r : ℝ) =
      ((7 * (4 * Int.fib (2 * (r : ℤ) - 2) + 3 * Int.fib (2 * (r : ℤ) - 3) - 2) : ℤ) : ℝ) := by
  exact_mod_cast combArea_X7_intCast_eq r

private lemma combPerimeter_X7_real_eq (r : ℕ) :
    (combPerimeter X7 .center r : ℝ) = 7 * (Nat.fib (2 * r) : ℝ) := by
  rw [combPerimeter_X7_eq r]
  push_cast
  rfl

/-- Exact asymptotic ratio of combinatorial area to combinatorial perimeter in `X7`:
`combArea X7 .center r / combPerimeter X7 .center r → √5` as `r → ∞`. -/
theorem tendsto_combArea_div_combPerimeter_X7 :
    Filter.Tendsto
      (fun r : ℕ ↦ (combArea X7 .center r : ℝ) / (combPerimeter X7 .center r : ℝ))
      Filter.atTop (nhds (Real.sqrt 5)) := by
  refine tendsto_area_expr_div_perim_expr.congr' ?_
  refine Filter.eventually_atTop.mpr ⟨0, fun r _ ↦ ?_⟩
  dsimp only
  rw [combArea_X7_real_eq r, combPerimeter_X7_real_eq r]

/-- Combinatorial linear isoperimetric inequality on `X7`:
`combPerimeter X7 .center r ≥ combArea X7 .center r / 7` for every `r : ℕ`. -/
theorem combPerimeter_X7_ge_div_seven (r : ℕ) :
    (combArea X7 .center r : ℝ) / 7 ≤ (combPerimeter X7 .center r : ℝ) := by
  have hle : (combArea X7 .center r : ℝ) ≤ 7 * (combPerimeter X7 .center r : ℝ) := by
    rw [combPerimeter_X7_eq r]
    push_cast
    have hint := area_intFib_le_seven_mul_perim_expr r
    rw [← combArea_X7_intCast_eq r] at hint
    exact_mod_cast hint
  linarith

/-- Natural-number linear isoperimetric inequality on `X7`:
`combArea X7 .center r ≤ 7 * combPerimeter X7 .center r` for all `r : ℕ`. -/
theorem combArea_X7_le_seven_mul_combPerimeter (r : ℕ) :
    combArea X7 .center r ≤ 7 * combPerimeter X7 .center r := by
  have h := combPerimeter_X7_ge_div_seven r
  have h' : (combArea X7 .center r : ℝ) ≤ ((7 * combPerimeter X7 .center r : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h'

/-- Ratio form `combArea X7 .center r / combPerimeter X7 .center r ≤ 7` for `1 ≤ r`. -/
theorem combArea_div_combPerimeter_X7_le_seven {r : ℕ} (hr : 1 ≤ r) :
    (combArea X7 .center r : ℝ) / (combPerimeter X7 .center r : ℝ) ≤ 7 := by
  rw [combArea_X7_real_eq r, combPerimeter_X7_real_eq r]
  exact area_intFib_div_perim_expr_le_seven hr

/-- Sharp strict linear isoperimetric bound on `X7`: for every `1 ≤ r`,
`combArea X7 .center r < √5 * combPerimeter X7 .center r`. -/
theorem combArea_X7_lt_sqrt_five_mul_combPerimeter {r : ℕ} (hr : 1 ≤ r) :
    (combArea X7 .center r : ℝ) < Real.sqrt 5 * (combPerimeter X7 .center r : ℝ) := by
  rw [combArea_X7_real_eq r, combPerimeter_X7_real_eq r]
  exact area_intFib_lt_sqrt_five_mul_perim_expr hr

/-- Sharp strict ratio bound `combArea X7 .center r / combPerimeter X7 .center r < √5` for
`1 ≤ r`. -/
theorem combArea_div_combPerimeter_X7_lt_sqrt_five {r : ℕ} (hr : 1 ≤ r) :
    (combArea X7 .center r : ℝ) / (combPerimeter X7 .center r : ℝ) < Real.sqrt 5 := by
  have hP_pos : (0 : ℝ) < combPerimeter X7 .center r := by
    rw [combPerimeter_X7_eq r]
    exact_mod_cast Nat.mul_pos (by decide) (Nat.fib_pos.mpr (by omega))
  exact (div_lt_iff₀ hP_pos).mpr (combArea_X7_lt_sqrt_five_mul_combPerimeter hr)

/-- Sharp all-radius linear isoperimetric inequality with constant `1 / √5`:
`combArea X7 .center r / √5 ≤ combPerimeter X7 .center r` for all `r : ℕ`. -/
theorem combPerimeter_X7_ge_div_sqrt_five (r : ℕ) :
    (combArea X7 .center r : ℝ) / Real.sqrt 5 ≤ (combPerimeter X7 .center r : ℝ) := by
  have h5pos : 0 < Real.sqrt 5 := by positivity
  rw [div_le_iff₀ h5pos, mul_comm]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · exact (combArea_X7_lt_sqrt_five_mul_combPerimeter hr).le

/-- Optimality of `1 / √5`: no constant `c > 1 / √5` satisfies `c * A(r) ≤ P(r)` for all `r`. -/
theorem not_comb_isoperimetric_above_inv_sqrt_five {c : ℝ} (hc : 1 / Real.sqrt 5 < c) :
    ¬ ∀ r : ℕ, c * (combArea X7 .center r : ℝ) ≤ (combPerimeter X7 .center r : ℝ) := by
  intro hbound
  have h5pos : 0 < Real.sqrt 5 := by positivity
  have hc_pos : 0 < c := lt_trans (one_div_pos.mpr h5pos) hc
  have hc_inv : c⁻¹ < Real.sqrt 5 := by
    have h1 : 1 < Real.sqrt 5 * c := by
      rw [mul_comm]
      exact (div_lt_iff₀ h5pos).mp hc
    exact (inv_lt_iff_one_lt_mul₀ hc_pos).mpr h1
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_combArea_div_combPerimeter_X7.eventually (lt_mem_nhds hc_inv))
  let r := max N 1
  have hr_ge_N : N ≤ r := le_max_left N 1
  have hr1 : 1 ≤ r := le_max_right N 1
  have hP_pos : (0 : ℝ) < combPerimeter X7 .center r := by
    rw [combPerimeter_X7_eq r]
    exact_mod_cast Nat.mul_pos (by decide) (Nat.fib_pos.mpr (by omega))
  have hratio_gt : c⁻¹ < (combArea X7 .center r : ℝ) / (combPerimeter X7 .center r : ℝ) :=
    hN r hr_ge_N
  have hle : (combArea X7 .center r : ℝ) ≤ c⁻¹ * (combPerimeter X7 .center r : ℝ) := by
    calc
      (combArea X7 .center r : ℝ) = c⁻¹ * (c * (combArea X7 .center r : ℝ)) := by
        field_simp [hc_pos.ne']
      _ ≤ c⁻¹ * (combPerimeter X7 .center r : ℝ) :=
        mul_le_mul_of_nonneg_left (hbound r) (inv_nonneg.mpr hc_pos.le)
  have hratio_le : (combArea X7 .center r : ℝ) / (combPerimeter X7 .center r : ℝ) ≤ c⁻¹ :=
    (div_le_iff₀ hP_pos).mpr hle
  linarith

/-! ### 4. Geometric Realization on `X7` (`π / 7`) vs. Euclidean Scaling Failure on `X6` -/

/-- **Geometric linear isoperimetric inequality on the hyperbolic realization of `X7`**:
realizing `X7` by equilateral hyperbolic triangles `Hyperbolic.equilateralHyperbolicTriangleSeven`
of side length `s = Hyperbolic.equilateralHyperbolicSideSeven > 0` and hyperbolic area
`a = |(equilateralHyperbolicTriangleSeven).carrier| = π / 7`, there exists `c' > 0` (explicitly
`c' = s / π`, and sharply up to `s / (π / 7 * √5)`) such that
`c' * (a * A(r)) ≤ s * P(r)` for all `r : ℕ`. -/
theorem hyperbolic_X7_geometric_isoperimetric :
    0 < Hyperbolic.equilateralHyperbolicSideSeven ∧
      (volume Hyperbolic.equilateralHyperbolicTriangleSeven.carrier).toReal = Real.pi / 7 ∧
      ∃ c' : ℝ, 0 < c' ∧ ∀ r : ℕ,
        c' * ((volume Hyperbolic.equilateralHyperbolicTriangleSeven.carrier).toReal *
            (combArea X7 .center r : ℝ)) ≤
          Hyperbolic.equilateralHyperbolicSideSeven * (combPerimeter X7 .center r : ℝ) := by
  have hs := Hyperbolic.equilateralHyperbolicSideSeven_pos
  have ha := Hyperbolic.volume_equilateralHyperbolicTriangleSeven
  have ha_pos : 0 < (volume Hyperbolic.equilateralHyperbolicTriangleSeven.carrier).toReal := by
    rw [ha]; positivity
  refine ⟨hs, ha, (Euclidean.combinatorial_linear_isoperimetric_iff_geometric
    (combPerimeter X7 .center) (combArea X7 .center) hs ha_pos).mp ?_⟩
  refine ⟨1 / 7, by norm_num, fun r ↦ ?_⟩
  have h := combPerimeter_X7_ge_div_seven r
  linarith

/-- **Failure of combinatorial linear isoperimetry on the Euclidean complex `X6`**:
since `P_6(r) = 6r` and `A_6(r) = 6r²`, no positive constant `c > 0` satisfies
`c * combArea X6 p r ≤ combPerimeter X6 p r` for all `r : ℕ`. -/
theorem not_exists_comb_linear_isoperimetric_X6 (p : ℤ × ℤ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ r : ℕ, c * (combArea X6 p r : ℝ) ≤ (combPerimeter X6 p r : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / c)
  have hr1 : 0 < (r : ℝ) := lt_trans (one_div_pos.mpr hc) hr
  have hle := hbound r
  rw [combArea_X6_eq p r, combPerimeter_X6_eq p r] at hle
  push_cast at hle
  have hlt : 1 < c * (r : ℝ) := (div_lt_iff₀' hc).mp (by simpa [one_div] using hr)
  nlinarith

/-- **Failure of geometric linear isoperimetry on the Euclidean realization of `X6`**:
realizing `X6` by unit-side Euclidean equilateral triangles of area `√3 / 4`, no constant `c' > 0`
satisfies `c' * (area * combArea X6 p r) ≤ 1 * combPerimeter X6 p r` for all `r : ℕ`. -/
theorem not_exists_geometric_linear_isoperimetric_X6 (p : ℤ × ℤ) :
    ¬ ∃ c' : ℝ, 0 < c' ∧ ∀ r : ℕ,
      c' * ((volume (convexHull ℝ
          ({Euclidean.eucTriV0, Euclidean.eucTriV1, Euclidean.eucTriV2} :
            Set (EuclideanSpace ℝ (Fin 2))))).toReal * (combArea X6 p r : ℝ)) ≤
        1 * (combPerimeter X6 p r : ℝ) := by
  have ha : 0 < (volume (convexHull ℝ
      ({Euclidean.eucTriV0, Euclidean.eucTriV1, Euclidean.eucTriV2} :
        Set (EuclideanSpace ℝ (Fin 2))))).toReal := by
    rw [Euclidean.volume_convexHull_eucTri]
    positivity
  rw [← Euclidean.combinatorial_linear_isoperimetric_iff_geometric
    (combPerimeter X6 p) (combArea X6 p) one_pos ha]
  exact not_exists_comb_linear_isoperimetric_X6 p

end Papers.arxiv_2404_04389
