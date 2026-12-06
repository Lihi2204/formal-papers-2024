module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivo Dravins, Marcel Koch, Victoria Griehl, and Katharina Kormann, "Performance evaluation of
mixed-precision Runge--Kutta methods for the solution of partial differential equations",
arXiv:2412.16638 (v1), https://arxiv.org/abs/2412.16638. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.Binade
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.IMEXRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.SplitRungeKutta
public import Papers.arxiv_2412_16638.PerturbedMethods

import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# DIRK Mixed-Precision Methods 4s3pB, 4s3pC, and IEEE 754 Stability

Formalization of Subsections 2.2.2, 2.2.3, and 2.3 of Dravins, Koch, Griehl, and Kormann
(`arXiv:2412.16638v1`), covering:
- **Method `4s3pB`** (`Sections/mixedRK.tex`, Subsection 2.2.2, Table `ButchertabB`):
  - `tableau4s3pBPrinted` (using the literal printed entry `a_{4,2}^ε = 0.051944240459852` at line
    150) fails order 2 (`∑ b_i c_i ≠ 1 / 2`), fails first-order Grant cancellation
    (`∑ i j, b_i a^ε_{ij} ≠ 0`), and fails `IsAStable` at `z = (-100 : ℂ)`
    (`tableau4s3pBPrinted_not_order_and_not_aStable`);
  - `tableau4s3pBRepaired` (replacing `a_{4,2}^ε` with `-3.867724727682735` so that
    `a_{4,2} + a_{4,2}^ε = -3 / 2 = b_2`) is diagonally implicit with constant diagonal `1 / 2`,
    satisfies order 1 exactly and order-2/3 plus `∑ i j, b_i a^ε_{ij} = 0` to `< 2e-15`, while
    `1 < |∑ i j, b_i a^ε_{ij} c_j|`, explaining `E_B = O(τ^3) + O(ε τ^2)`;
  - `tableau4s3pBCombinedExact` (the exact rational SDIRK4(3) base tableau) is order-3, stiffly
    accurate, `A`-stable, and `L`-stable under standard Lean axioms.
- **Method `4s3pC`** (`Sections/mixedRK.tex`, Subsection 2.2.3, Table `ButchertabC`):
  - `tableau4s3pC` is diagonally implicit with strictly positive diagonal entries, violates
    entrywise decoupling (`weights 1 * lowMatrix 1 0 ≠ 0`, explaining `O(ε τ^2)` for non-smooth
    perturbations), satisfies exact order 1 and `< 2e-15` order-2/3 and all four smooth Grant
    order-3 residuals (explaining `O(τ^3) + O(ε τ^3)` for smooth perturbations), and is not
    `L`-stable.
- **IEEE 754 Table 5 and FP16 Stability Shrinkage** (`Sections/mixedRK.tex`, Subsection 2.3):
  - smallest and largest normal bounds for binary16 (`p = 11`), binary32 (`p = 24`), and
    binary64 (`p = 53`) matching `tab:normalnumbers`, with `FloatingPoint.IsBinaryFloat`
    certificates;
  - `halfPrecision_inv_sq_overflow_at_003`: `65504 < 1 / h ^ 2` at `h = 3 / 1000`;
  - `tableau4s3pAFP16` (`lowMatrix` rounded via `FloatingPoint.rnBinade 11`) and
    `tableau4s3pA_vs_fp16_stability_at_neg_100`: `‖R_{64}(-100)‖ ≤ 1` while `1 < ‖R_{16}(-100)‖`.

## Main declarations

- `tableau4s3pBPrinted`, `tableau4s3pBPrinted_not_order_and_not_aStable`,
  `tableau4s3pBRepaired`, `tableau4s3pBRepaired_isDiagonallyImplicit`,
  `tableau4s3pBRepaired_order_and_grant_residuals`, `tableau4s3pBCombinedExact`,
  `tableau4s3pBCombinedExact_isOrderThree`, `tableau4s3pBCombinedExact_isStifflyAccurate`,
  `tableau4s3pBCombinedExact_isAStable`, `tableau4s3pBCombinedExact_isLStable`.
- `tableau4s3pC`, `tableau4s3pC_isDiagonallyImplicit_pos_diag`, `tableau4s3pC_not_decoupled`,
  `tableau4s3pC_order_and_grant_residuals`, `not_tableau4s3pC_isLStable`.
- `ieeeBinary16MinNormal`, `ieeeBinary16MaxNormal`, `ieeeBinary32MinNormal`,
  `ieeeBinary32MaxNormal`, `ieeeBinary64MinNormal`, `ieeeBinary64MaxNormal`,
  `ieeeNormalBounds_isBinaryFloat`, `halfPrecision_inv_sq_overflow_at_003`,
  `tableau4s3pAFP16`, `rnBinade_tableau4s3pA_lowMatrix_00`,
  `rnBinade_tableau4s3pA_lowMatrix_20`, `tableau4s3pA_vs_fp16_stability_at_neg_100`.

## Source correspondence

- `Sections/mixedRK.tex`: Subsection `2.2.2` (Table `ButchertabB`, lines 126--155), Subsection
  `2.2.3` (Table `ButchertabC`, lines 156--192), and Subsection `2.3` (`sec:stability`,
  `tab:normalnumbers`, `fig:StabilityMPA`, lines 193--240).

## Formalization Notes

- `Sections/mixedRK.tex:150`, Table `ButchertabB` (`arXiv:2412.16638v1`): prints
  `a_{4,2}^\varepsilon = 0.051944240459852` instead of `-3.867724727682735`
  (`tableau4s3pBPrinted_not_order_and_not_aStable`).
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2412_16638

private lemma stabilityFunction_four_eq_of_det_ne_zero (T : ButcherTableau 4) {z : ℂ}
    (hz : (T.stabilityPencil z).det ≠ 0) :
    T.stabilityFunction z =
      (T.stabilityPencil z + z • Matrix.vecMulVec 1 T.complexWeights).det /
        (T.stabilityPencil z).det :=
  T.stabilityFunction_eq_det_div hz

/-! ### Method 4s3pB (`Sections/mixedRK.tex`, Subsection 2.2.2, Table `ButchertabB`) -/

section Method4s3pB

/-- Literal printed split Butcher tableau of Method `4s3pB` from Table `ButchertabB`
(`Sections/mixedRK.tex`, lines 136--152), retaining the misprinted entry
`a_{4,2}^ε = 0.051944240459852`. -/
@[nolint defsWithUnderscore]
noncomputable def tableau4s3pBPrinted : SplitButcherTableau 4 where
  highMatrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => 2543016042796356 / 10 ^ 15
    | 2, 0 => 2451484396921318 / 10 ^ 15
    | 2, 1 => 24108961241221 / 10 ^ 15
    | 3, 0 => 2073861819468268 / 10 ^ 15
    | 3, 1 => 2367724727682735 / 10 ^ 15
    | 3, 2 => 1711868223075524 / 10 ^ 15
    | _, _ => 0
  lowMatrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 2
    | 1, 0 => -2376349376129689 / 10 ^ 15
    | 1, 1 => 1 / 2
    | 2, 0 => -2951484396921318 / 10 ^ 15
    | 2, 1 => 475891038758779 / 10 ^ 15
    | 2, 2 => 1 / 2
    | 3, 0 => -573861819468268 / 10 ^ 15
    | 3, 1 => 51944240459852 / 10 ^ 15
    | 3, 2 => -1211868223075524 / 10 ^ 15
    | 3, 3 => 1 / 2
    | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 3 / 2 | 1 => -3 / 2 | 2 => 1 / 2 | _ => 1 / 2
  nodes := fun i ↦
    match i.1 with
    | 0 => 1 / 2
    | 1 => 2543016042796356 / 10 ^ 15 + (-2376349376129689 / 10 ^ 15 + 1 / 2)
    | 2 => 2451484396921318 / 10 ^ 15 + 24108961241221 / 10 ^ 15 +
        (-2951484396921318 / 10 ^ 15 + 475891038758779 / 10 ^ 15 + 1 / 2)
    | _ => 2073861819468268 / 10 ^ 15 + 2367724727682735 / 10 ^ 15 +
        1711868223075524 / 10 ^ 15 +
        (-573861819468268 / 10 ^ 15 + 51944240459852 / 10 ^ 15 -
          1211868223075524 / 10 ^ 15 + 1 / 2)

/-- `tableau4s3pBPrinted` has row-sum consistent nodes. -/
theorem tableau4s3pBPrinted_isNodeConsistent :
    tableau4s3pBPrinted.toButcherTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp only [tableau4s3pBPrinted, SplitButcherTableau.toButcherTableau_matrix,
      Matrix.add_apply, Matrix.of_apply, Fin.isValue] <;>
    norm_num

/-- **Printed `ButchertabB` erratum counterexample (`Sections/mixedRK.tex`, line 150)**:
with the literal printed entry `a_{4,2}^ε = 0.051944240459852`, `tableau4s3pBPrinted` violates
classical order 2 (`∑ b_i c_i ≠ 1 / 2`), violates first-order Grant cancellation
(`∑_{i,j} b_i a^ε_{ij} ≠ 0`), and violates `A`-stability at `z = (-100 : ℂ)`. -/
theorem tableau4s3pBPrinted_not_order_and_not_aStable :
    (∑ i : Fin 4, tableau4s3pBPrinted.weights i * tableau4s3pBPrinted.nodes i) ≠ 1 / 2 ∧
      (∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pBPrinted.weights i * tableau4s3pBPrinted.lowMatrix i j) ≠ 0 ∧
      ¬ tableau4s3pBPrinted.toButcherTableau.IsAStable := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, tableau4s3pBPrinted, Fin.isValue]
    norm_num
  · simp only [Fin.sum_univ_four, tableau4s3pBPrinted, Matrix.of_apply, Fin.isValue]
    norm_num
  · intro hA
    have h100 := (hA (-100) (by norm_num)).2
    have hdet : (tableau4s3pBPrinted.toButcherTableau.stabilityPencil (-100)).det ≠ 0 := by
      rw [Matrix.det_fin_four]
      simp only [ButcherTableau.stabilityPencil_apply,
        SplitButcherTableau.toButcherTableau_matrix, Matrix.add_apply, Matrix.one_apply,
        Fin.isValue, tableau4s3pBPrinted, Matrix.of_apply]
      push_cast
      norm_num
    rw [stabilityFunction_four_eq_of_det_ne_zero _ hdet, Matrix.det_fin_four,
      Matrix.det_fin_four] at h100
    simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply,
      SplitButcherTableau.toButcherTableau_matrix, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, ButcherTableau.complexWeights_apply,
      SplitButcherTableau.toButcherTableau_weights, smul_eq_mul, Matrix.one_apply, Fin.isValue,
      tableau4s3pBPrinted, Matrix.of_apply] at h100
    push_cast at h100
    norm_num at h100

/-- Repaired split Butcher tableau of Method `4s3pB`, correcting `a_{4,2}^ε` from
`0.051944240459852` to `-3.867724727682735` so that `a_{4,2} + a_{4,2}^ε = -3 / 2 = b_2`. -/
@[nolint defsWithUnderscore]
noncomputable def tableau4s3pBRepaired : SplitButcherTableau 4 where
  highMatrix := tableau4s3pBPrinted.highMatrix
  lowMatrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 2
    | 1, 0 => -2376349376129689 / 10 ^ 15
    | 1, 1 => 1 / 2
    | 2, 0 => -2951484396921318 / 10 ^ 15
    | 2, 1 => 475891038758779 / 10 ^ 15
    | 2, 2 => 1 / 2
    | 3, 0 => -573861819468268 / 10 ^ 15
    | 3, 1 => -3867724727682735 / 10 ^ 15
    | 3, 2 => -1211868223075524 / 10 ^ 15
    | 3, 3 => 1 / 2
    | _, _ => 0
  weights := tableau4s3pBPrinted.weights
  nodes := fun i ↦
    match i.1 with
    | 0 => 1 / 2
    | 1 => 2543016042796356 / 10 ^ 15 + (-2376349376129689 / 10 ^ 15 + 1 / 2)
    | 2 => 1 / 2
    | _ => 1

/-- `tableau4s3pBRepaired` has row-sum consistent nodes. -/
theorem tableau4s3pBRepaired_isNodeConsistent :
    tableau4s3pBRepaired.toButcherTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp only [tableau4s3pBRepaired, tableau4s3pBPrinted,
      SplitButcherTableau.toButcherTableau_matrix, Matrix.add_apply, Matrix.of_apply,
      Fin.isValue] <;>
    norm_num

/-- `tableau4s3pBRepaired` is diagonally implicit with constant diagonal entry `1 / 2`. -/
theorem tableau4s3pBRepaired_isDiagonallyImplicit :
    tableau4s3pBRepaired.toButcherTableau.IsDiagonallyImplicit ∧
      ∀ i : Fin 4, tableau4s3pBRepaired.toButcherTableau.matrix i i = 1 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [ButcherTableau.isDiagonallyImplicit_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [tableau4s3pBRepaired, tableau4s3pBPrinted]
  · intro i
    fin_cases i <;>
      simp [tableau4s3pBRepaired, tableau4s3pBPrinted]

/-- Order and Grant perturbation residuals for `tableau4s3pBRepaired`: exact order 1, `< 2e-15`
order-2/3 residuals and first-order Grant cancellation `∑_{i,j} b_i a^ε_{ij}`, whereas
`1 / 4 < |∑_{i,j} b_i a^ε_{ij} c_j|`, explaining `E_B = O(τ^3) + O(ε τ^2)`
(`Sections/mixedRK.tex`, lines 129--131). -/
theorem tableau4s3pBRepaired_order_and_grant_residuals :
    tableau4s3pBRepaired.toButcherTableau.IsOrderOne ∧
      |(∑ i : Fin 4, tableau4s3pBRepaired.weights i * tableau4s3pBRepaired.nodes i) - 1 / 2| <
        2e-15 ∧
      |(∑ i : Fin 4, tableau4s3pBRepaired.weights i * tableau4s3pBRepaired.nodes i ^ 2) - 1 / 3| <
        2e-15 ∧
      |(∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pBRepaired.weights i * tableau4s3pBRepaired.toButcherTableau.matrix i j *
          tableau4s3pBRepaired.nodes j) - 1 / 6| < 2e-15 ∧
      |∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pBRepaired.weights i * tableau4s3pBRepaired.lowMatrix i j| < 2e-15 ∧
      1 / 4 < |∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pBRepaired.weights i * tableau4s3pBRepaired.lowMatrix i j *
          tableau4s3pBRepaired.nodes j| := by
  simp only [ButcherTableau.isOrderOne_iff, SplitButcherTableau.toButcherTableau_weights,
    SplitButcherTableau.toButcherTableau_matrix, Fin.sum_univ_four, tableau4s3pBRepaired,
    tableau4s3pBPrinted, Matrix.of_apply, Matrix.add_apply, Fin.isValue]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Exact rational 4-stage, 3rd-order stiffly accurate SDIRK base Butcher tableau underlying
Method `4s3pB`, with constant diagonal `γ = 1 / 2` and `b = (3 / 2, -3 / 2, 1 / 2, 1 / 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def tableau4s3pBCombinedExact : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 2
    | 1, 0 => 1 / 6
    | 1, 1 => 1 / 2
    | 2, 0 => -1 / 2
    | 2, 1 => 1 / 2
    | 2, 2 => 1 / 2
    | 3, 0 => 3 / 2
    | 3, 1 => -3 / 2
    | 3, 2 => 1 / 2
    | 3, 3 => 1 / 2
    | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 3 / 2 | 1 => -3 / 2 | 2 => 1 / 2 | _ => 1 / 2
  nodes := fun i ↦ match i.1 with | 0 => 1 / 2 | 1 => 2 / 3 | 2 => 1 / 2 | _ => 1

/-- `tableau4s3pBCombinedExact` satisfies all classical order-3 Butcher conditions. -/
theorem tableau4s3pBCombinedExact_isOrderThree : tableau4s3pBCombinedExact.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff,
    ButcherTableau.isOrderOne_iff]
  simp only [Fin.sum_univ_four, tableau4s3pBCombinedExact, Matrix.of_apply, Fin.isValue]
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

/-- `tableau4s3pBCombinedExact` is stiffly accurate (`a_{4,j} = b_j`). -/
theorem tableau4s3pBCombinedExact_isStifflyAccurate :
    tableau4s3pBCombinedExact.IsStifflyAccurate := by
  rw [ButcherTableau.isStifflyAccurate_iff]
  intro j
  fin_cases j <;> simp [tableau4s3pBCombinedExact]

private lemma det_tableau4s3pBCombinedExact_stabilityPencil (z : ℂ) :
    (tableau4s3pBCombinedExact.stabilityPencil z).det = (1 - z / 2) ^ 4 := by
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [Matrix.det_fin_four]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, h3, tableau4s3pBCombinedExact, Matrix.of_apply]
  push_cast
  ring

private lemma tableau4s3pBCombinedExact_stabilityFunction {z : ℂ} (hz : 1 - z / 2 ≠ 0) :
    tableau4s3pBCombinedExact.stabilityFunction z =
      (1 - z + (1 / 6 : ℂ) * z ^ 3) / (1 - z / 2) ^ 4 := by
  have h3 : (3 : Fin 4).val = 3 := rfl
  have hdet_ne : (tableau4s3pBCombinedExact.stabilityPencil z).det ≠ 0 := by
    rw [det_tableau4s3pBCombinedExact_stabilityPencil]
    exact pow_ne_zero 4 hz
  rw [stabilityFunction_four_eq_of_det_ne_zero _ hdet_ne,
    det_tableau4s3pBCombinedExact_stabilityPencil]
  congr 1
  rw [Matrix.det_fin_four]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, ButcherTableau.complexWeights_apply, smul_eq_mul,
    Matrix.one_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
    tableau4s3pBCombinedExact, Matrix.of_apply]
  push_cast
  ring

/-- `tableau4s3pBCombinedExact` is $A$-stable (`‖R(z)‖ ≤ 1` for all `z.re ≤ 0`). -/
theorem tableau4s3pBCombinedExact_isAStable : tableau4s3pBCombinedExact.IsAStable := by
  rw [ButcherTableau.isAStable_iff]
  intro z hz
  have hre : 0 < (1 - z / 2).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re]
    linarith
  have hlin_ne : 1 - z / 2 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hdet_ne : (tableau4s3pBCombinedExact.stabilityPencil z).det ≠ 0 := by
    rw [det_tableau4s3pBCombinedExact_stabilityPencil]
    exact pow_ne_zero 4 hlin_ne
  refine ⟨hdet_ne, ?_⟩
  rw [tableau4s3pBCombinedExact_stabilityFunction hlin_ne, norm_div, norm_pow]
  have hden_pos : 0 < ‖1 - z / 2‖ ^ 4 := pow_pos (norm_pos_iff.mpr hlin_ne) 4
  rw [div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) (by positivity), ← pow_mul]
  set u : ℝ := -z.re
  set v : ℝ := z.im ^ 2
  have hu : 0 ≤ u := by simp [u]; linarith
  have hv : 0 ≤ v := sq_nonneg z.im
  have hpoly :
      256 * (‖1 - z / 2‖ ^ (4 * 2) - ‖1 - z + (1 / 6 : ℂ) * z ^ 3‖ ^ 2) =
        (1 / 9) * u * (3 * u ^ 3 + 32 * u ^ 2 + 72 * u + 48) *
            (3 * u ^ 4 + 16 * u ^ 3 + 72 * u ^ 2 + 144 * u + 96) +
          (4 * u ^ 6 + 48 * u ^ 5 + (656 / 3) * u ^ 4 + 640 * u ^ 3 + 960 * u ^ 2 + 512 * u) * v +
          (6 * u ^ 4 + 48 * u ^ 3 + (368 / 3) * u ^ 2 + 192 * u + 32 / 3) * v ^ 2 +
          (4 * u ^ 2 + 16 * u + 80 / 9) * v ^ 3 + v ^ 4 := by
    have hpow8 : ∀ w : ℂ, ‖w‖ ^ (4 * 2) = (Complex.normSq w) ^ 4 := fun w ↦ by
      rw [mul_comm 4 2, pow_mul, Complex.sq_norm]
    rw [hpow8, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.mul_re,
      Complex.mul_im, pow_three, u, v]
    ring
  have hrhs_nn : 0 ≤ 256 * (‖1 - z / 2‖ ^ (4 * 2) - ‖1 - z + (1 / 6 : ℂ) * z ^ 3‖ ^ 2) := by
    rw [hpoly]
    positivity
  linarith

/-- `tableau4s3pBCombinedExact` is $L$-stable (`A`-stable and `R(z) → 0` as `|z| → ∞`). -/
theorem tableau4s3pBCombinedExact_isLStable : tableau4s3pBCombinedExact.IsLStable := by
  refine ⟨tableau4s3pBCombinedExact_isAStable,
    tableau4s3pBCombinedExact.tendsto_stabilityFunction_cobounded_zero ?_
      ⟨Fin.last 3, fun j ↦ ?_⟩⟩
  · rw [Matrix.det_fin_four]
    simp only [tableau4s3pBCombinedExact, Matrix.of_apply, Fin.isValue]
    norm_num
  · exact tableau4s3pBCombinedExact_isStifflyAccurate j

end Method4s3pB

/-! ### Method 4s3pC (`Sections/mixedRK.tex`, Subsection 2.2.3, Table `ButchertabC`) -/

section Method4s3pC

/-- Split Butcher tableau of Method `4s3pC` from Table `ButchertabC` (`Sections/mixedRK.tex`,
lines 169--190). -/
@[nolint defsWithUnderscore]
noncomputable def tableau4s3pC : SplitButcherTableau 4 where
  highMatrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 0 => -50470366527530 / 10 ^ 15
    | 2, 0 => 368613367355336 / 10 ^ 15
    | 2, 1 => 273504374252976 / 10 ^ 15
    | 3, 0 => 1803794668975043 / 10 ^ 15
    | 3, 1 => 97485042980759 / 10 ^ 15
    | 3, 2 => -1895660952342050 / 10 ^ 15
    | _, _ => 0
  lowMatrix := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 511243008730995 / 10 ^ 15
    | 1, 0 => -1999347282862640 / 10 ^ 15
    | 1, 1 => 1957161067302390 / 10 ^ 15
    | 2, 0 => 443312893511937 / 10 ^ 15
    | 2, 1 => -573131033672219 / 10 ^ 15
    | 2, 2 => 128283796414019 / 10 ^ 15
    | 3, 0 => -2
    | 3, 1 => -160330320741428 / 10 ^ 15
    | 3, 2 => 579597314161362 / 10 ^ 15
    | 3, 3 => 1484688928981990 / 10 ^ 15
    | _, _ => 0
  weights := fun i ↦
    match i.1 with
    | 0 => 2837446974069 / 10 ^ 15
    | 1 => 336264433650450 / 10 ^ 15
    | 2 => 806376720267787 / 10 ^ 15
    | _ => -145478600892306 / 10 ^ 15
  nodes := fun i ↦
    match i.1 with
    | 0 => 511243008730995 / 10 ^ 15
    | 1 => -92656582087780 / 10 ^ 15
    | 2 => 640583397862049 / 10 ^ 15
    | _ => -90425317984324 / 10 ^ 15

/-- `tableau4s3pC` has row-sum consistent nodes. -/
theorem tableau4s3pC_isNodeConsistent :
    tableau4s3pC.toButcherTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  rw [Fin.sum_univ_four]
  fin_cases i <;>
    simp only [tableau4s3pC, SplitButcherTableau.toButcherTableau_matrix, Matrix.add_apply,
      Matrix.of_apply, Fin.isValue] <;>
    norm_num

/-- `tableau4s3pC` is diagonally implicit with strictly positive diagonal entries. -/
theorem tableau4s3pC_isDiagonallyImplicit_pos_diag :
    tableau4s3pC.toButcherTableau.IsDiagonallyImplicit ∧
      ∀ i : Fin 4, 0 < tableau4s3pC.toButcherTableau.matrix i i := by
  refine ⟨?_, ?_⟩
  · rw [ButcherTableau.isDiagonallyImplicit_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [tableau4s3pC]
  · intro i
    fin_cases i <;>
      simp only [SplitButcherTableau.toButcherTableau_matrix, Matrix.add_apply, tableau4s3pC,
        Matrix.of_apply] <;>
      norm_num

/-- Entrywise quadrature-stage decoupling fails for `tableau4s3pC` (`b_1 a^ε_{1,0} ≠ 0`),
explaining the `O(ε τ^2)` error term when `(f - f^ε) / ε` is non-smooth
(`Sections/mixedRK.tex`, lines 161--164). -/
theorem tableau4s3pC_not_decoupled :
    tableau4s3pC.weights 1 * tableau4s3pC.lowMatrix 1 0 ≠ 0 := by
  simp only [tableau4s3pC, Matrix.of_apply, Fin.isValue]
  norm_num

/-- Classical order and smooth Grant order-3 condition residuals for `tableau4s3pC`: exact order 1
and `< 2e-15` residuals for order-2/3 and all four smooth Grant order-3 conditions, explaining
`E_C = O(τ^3) + O(ε τ^3)` for smooth perturbations (`Sections/mixedRK.tex`, lines 158--160). -/
theorem tableau4s3pC_order_and_grant_residuals :
    tableau4s3pC.toButcherTableau.IsOrderOne ∧
      |(∑ i : Fin 4, tableau4s3pC.weights i * tableau4s3pC.nodes i) - 1 / 2| < 2e-15 ∧
      |(∑ i : Fin 4, tableau4s3pC.weights i * tableau4s3pC.nodes i ^ 2) - 1 / 3| < 2e-15 ∧
      |(∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pC.weights i * tableau4s3pC.toButcherTableau.matrix i j *
          tableau4s3pC.nodes j) - 1 / 6| < 2e-15 ∧
      |∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pC.weights i * tableau4s3pC.lowMatrix i j| < 2e-15 ∧
      |∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pC.weights i * tableau4s3pC.lowMatrix i j * tableau4s3pC.nodes j| < 2e-15 ∧
      |∑ i : Fin 4, ∑ j : Fin 4,
        tableau4s3pC.weights i * tableau4s3pC.nodes i * tableau4s3pC.lowMatrix i j| < 2e-15 ∧
      |∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4,
        tableau4s3pC.weights i * tableau4s3pC.toButcherTableau.matrix i j *
          tableau4s3pC.lowMatrix j k| < 2e-15 := by
  simp only [ButcherTableau.isOrderOne_iff, SplitButcherTableau.toButcherTableau_weights,
    SplitButcherTableau.toButcherTableau_matrix, Fin.sum_univ_four, tableau4s3pC,
    Matrix.of_apply, Matrix.add_apply, Fin.isValue]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- `tableau4s3pC` is not $L$-stable: its stability function converges along `-∞` to a nonzero
limit `R_C(-∞) ≠ 0`. -/
theorem not_tableau4s3pC_isLStable : ¬ tableau4s3pC.toButcherTableau.IsLStable := by
  intro hL
  let T := tableau4s3pC.toButcherTableau
  let A := T.complexMatrix
  let b := T.complexWeights
  have hA_det : A.det ≠ 0 := by
    rw [Matrix.det_fin_four]
    simp only [ButcherTableau.complexMatrix_apply, SplitButcherTableau.toButcherTableau_matrix,
      Matrix.add_apply, Fin.isValue, T, A, tableau4s3pC, Matrix.of_apply]
    push_cast
    norm_num
  have hnegA_det : (-A).det ≠ 0 := by
    rw [Matrix.det_neg]
    exact mul_ne_zero (neg_one_pow_ne_zero _) hA_det
  let L_inf : ℂ := (-A + Matrix.vecMulVec 1 b).det / (-A).det
  have hL_inf_ne : L_inf ≠ 0 := by
    apply div_ne_zero _ hnegA_det
    rw [Matrix.det_fin_four]
    simp only [Matrix.add_apply, Matrix.neg_apply, ButcherTableau.complexMatrix_apply,
      SplitButcherTableau.toButcherTableau_matrix, Matrix.vecMulVec_apply, Pi.one_apply,
      ButcherTableau.complexWeights_apply, SplitButcherTableau.toButcherTableau_weights,
      Fin.isValue, T, A, b, tableau4s3pC, Matrix.of_apply]
    push_cast
    norm_num
  have hseq : Filter.Tendsto (fun n : ℕ ↦ -(n : ℂ)) Filter.atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa [norm_neg] using tendsto_natCast_atTop_atTop (R := ℝ)
  have hlim0 : Filter.Tendsto (fun n : ℕ ↦ T.stabilityFunction (-(n : ℂ))) Filter.atTop (𝓝 0) :=
    hL.2.comp hseq
  let Q : ℂ → Matrix (Fin 4) (Fin 4) ℂ := fun z ↦ z⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℂ) - A
  have hinv_seq : Filter.Tendsto (fun n : ℕ ↦ (-(n : ℂ))⁻¹) Filter.atTop (𝓝 0) :=
    Filter.tendsto_inv₀_cobounded.comp hseq
  have hlimL :
      Filter.Tendsto (fun n : ℕ ↦ T.stabilityFunction (-(n : ℂ))) Filter.atTop (𝓝 L_inf) := by
    have hQ_seq : Filter.Tendsto (fun n : ℕ ↦ Q (-(n : ℂ))) Filter.atTop (𝓝 (-A)) := by
      simpa [Q, zero_smul, zero_sub] using
        (hinv_seq.smul_const (1 : Matrix (Fin 4) (Fin 4) ℂ)).sub_const A
    have hdet_ev : ∀ᶠ n : ℕ in Filter.atTop, (Q (-(n : ℂ))).det ≠ 0 :=
      (continuous_id.matrix_det.continuousAt.tendsto.comp hQ_seq).eventually_ne hnegA_det
    have hn_ev : ∀ᶠ n : ℕ in Filter.atTop, (-(n : ℂ)) ≠ 0 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn h0
      have hnat : (n : ℂ) = 0 := neg_eq_zero.mp h0
      exact Nat.ne_of_gt hn (Nat.cast_eq_zero.mp hnat)
    have hratio : Filter.Tendsto
        (fun n : ℕ ↦ (Q (-(n : ℂ)) + Matrix.vecMulVec 1 b).det / (Q (-(n : ℂ))).det)
        Filter.atTop (𝓝 L_inf) :=
      Filter.Tendsto.div
        (((continuous_id.add continuous_const).matrix_det.continuousAt.tendsto).comp hQ_seq)
        (continuous_id.matrix_det.continuousAt.tendsto.comp hQ_seq) hnegA_det
    refine hratio.congr' ?_
    filter_upwards [hdet_ev, hn_ev] with n hQn hn
    have hPz : T.stabilityPencil (-(n : ℂ)) = (-(n : ℂ)) • Q (-(n : ℂ)) := by
      rw [ButcherTableau.stabilityPencil_def]
      dsimp only [Q]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hP_det : (T.stabilityPencil (-(n : ℂ))).det ≠ 0 := by
      rw [hPz, Matrix.det_smul, Fintype.card_fin]
      exact mul_ne_zero (pow_ne_zero 4 hn) hQn
    rw [stabilityFunction_four_eq_of_det_ne_zero T hP_det, hPz,
      show (-(n : ℂ)) • Q (-(n : ℂ)) + (-(n : ℂ)) • Matrix.vecMulVec 1 b =
        (-(n : ℂ)) • (Q (-(n : ℂ)) + Matrix.vecMulVec 1 b) by rw [smul_add],
      Matrix.det_smul, Matrix.det_smul, Fintype.card_fin,
      mul_div_mul_left _ _ (pow_ne_zero 4 hn)]
  exact hL_inf_ne (tendsto_nhds_unique hlimL hlim0)

end Method4s3pC

/-! ### IEEE 754 Normal Bounds and FP16 Stability Shrinkage (`Sections/mixedRK.tex`, Sec. 2.3) -/

section IEEE754AndFP16

/-- Smallest positive normal number `2 ^ (-14)` in IEEE 754 binary16 (`p = 11`, `emin = -14`). -/
@[nolint defsWithUnderscore]
noncomputable def ieeeBinary16MinNormal : ℝ := (2 : ℝ) ^ (-14 : ℤ)
/-- Largest normal number `2 ^ 15 * (2 - 2 ^ (1 - 11)) = 65504` in IEEE 754 binary16. -/
@[nolint defsWithUnderscore]
noncomputable def ieeeBinary16MaxNormal : ℝ :=
  (2 : ℝ) ^ (15 : ℤ) * (2 - (2 : ℝ) ^ (1 - (11 : ℤ)))
/-- Smallest positive normal number `2 ^ (-126)` in IEEE 754 binary32 (`p = 24`, `emin = -126`). -/
@[nolint defsWithUnderscore]
noncomputable def ieeeBinary32MinNormal : ℝ := (2 : ℝ) ^ (-126 : ℤ)
/-- Largest normal number `2 ^ 127 * (2 - 2 ^ (1 - 24))` in IEEE 754 binary32. -/
@[nolint defsWithUnderscore]
noncomputable def ieeeBinary32MaxNormal : ℝ :=
  (2 : ℝ) ^ (127 : ℤ) * (2 - (2 : ℝ) ^ (1 - (24 : ℤ)))
/-- Smallest positive normal number `2 ^ (-1022)` in IEEE 754 binary64 (`p = 53`,
`emin = -1022`). -/
@[nolint defsWithUnderscore]
noncomputable def ieeeBinary64MinNormal : ℝ := (2 : ℝ) ^ (-1022 : ℤ)
/-- Largest normal number `2 ^ 1023 * (2 - 2 ^ (1 - 53))` in IEEE 754 binary64. -/
@[nolint defsWithUnderscore]
noncomputable def ieeeBinary64MaxNormal : ℝ :=
  (2 : ℝ) ^ (1023 : ℤ) * (2 - (2 : ℝ) ^ (1 - (53 : ℤ)))

private lemma isBinaryFloat_maxNormal {p : ℕ} (hp : 2 ≤ p) (emax : ℤ) :
    FloatingPoint.IsBinaryFloat p ((2 : ℝ) ^ emax * (2 - (2 : ℝ) ^ (1 - (p : ℤ)))) := by
  have hm_eq : (2 ^ p - 1 : ℤ) = ((2 ^ p - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub (Nat.one_le_pow p 2 (by norm_num))]
    push_cast
    ring
  have hm_nat : ((2 ^ p - 1 : ℤ)).natAbs = 2 ^ p - 1 := by
    rw [hm_eq, Int.natAbs_natCast]
  rw [FloatingPoint.isBinaryFloat_iff]
  refine Or.inr ⟨emax, (2 ^ p - 1 : ℤ), ?_, ?_, ?_⟩
  · rw [hm_nat]
    have hpow : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hge2 : 2 ≤ 2 ^ (p - 1) :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  · rw [hm_nat]
    have : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
    omega
  · push_cast
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    rw [sub_mul, ← zpow_natCast, ← zpow_add₀ h2, one_mul]
    have h1 : (p : ℤ) + (emax + 1 - (p : ℤ)) = emax + 1 := by ring
    have h2e : (2 : ℝ) ^ (emax + 1) = (2 : ℝ) ^ emax * 2 := by
      rw [zpow_add₀ h2, zpow_one]
    have h3e : (2 : ℝ) ^ (emax + 1 - (p : ℤ)) = (2 : ℝ) ^ emax * (2 : ℝ) ^ (1 - (p : ℤ)) := by
      rw [← zpow_add₀ h2]
      congr 1
      ring
    rw [h1, h2e, h3e]
    ring

/-- IEEE 754 Table 5 (`tab:normalnumbers`, lines 203--205) grid membership and exact value
`ieeeBinary16MaxNormal = 65504`. -/
theorem ieeeNormalBounds_isBinaryFloat :
    FloatingPoint.IsBinaryFloat 11 ieeeBinary16MinNormal ∧
      FloatingPoint.IsBinaryFloat 11 ieeeBinary16MaxNormal ∧
      ieeeBinary16MaxNormal = 65504 ∧
      FloatingPoint.IsBinaryFloat 24 ieeeBinary32MinNormal ∧
      FloatingPoint.IsBinaryFloat 24 ieeeBinary32MaxNormal ∧
      FloatingPoint.IsBinaryFloat 53 ieeeBinary64MinNormal ∧
      FloatingPoint.IsBinaryFloat 53 ieeeBinary64MaxNormal :=
  ⟨FloatingPoint.isBinaryFloat_zpow_two (by omega) (-14),
    isBinaryFloat_maxNormal (by omega) 15,
    by rw [ieeeBinary16MaxNormal]; norm_num,
    FloatingPoint.isBinaryFloat_zpow_two (by omega) (-126),
    isBinaryFloat_maxNormal (by omega) 127,
    FloatingPoint.isBinaryFloat_zpow_two (by omega) (-1022),
    isBinaryFloat_maxNormal (by omega) 1023⟩

/-- Half-precision overflow example (`Sections/mixedRK.tex`, line 210): at `h = 0.003 = 3 / 1000`,
the discrete Laplacian scaling `1 / h ^ 2` exceeds the binary16 largest normal number `65504`. -/
theorem halfPrecision_inv_sq_overflow_at_003 :
    let h : ℝ := 3 / 1000
    65504 < 1 / h ^ 2 := by
  dsimp only
  norm_num

/-- Split Butcher tableau of Method `4s3pA` with `lowMatrix` rounded to IEEE 754 binary16
(`FloatingPoint.rnBinade 11`), modeling the half-precision coefficient truncation in Subsection 2.3
(`fig:StabilityMPA`, lines 217--228). -/
@[nolint defsWithUnderscore]
noncomputable def tableau4s3pAFP16 : SplitButcherTableau 4 where
  highMatrix := tableau4s3pA.highMatrix
  lowMatrix := Matrix.of fun i j ↦ FloatingPoint.rnBinade 11 (tableau4s3pA.lowMatrix i j)
  weights := tableau4s3pA.weights
  nodes := fun i ↦
    ∑ j : Fin 4,
      (tableau4s3pA.highMatrix i j + FloatingPoint.rnBinade 11 (tableau4s3pA.lowMatrix i j))

/-- Exact binary16 rounding of `a_{1,1}^ε = 0.788675134594813` (`1615 / 2048`). -/
theorem rnBinade_tableau4s3pA_lowMatrix_00 :
    FloatingPoint.rnBinade 11 (tableau4s3pA.lowMatrix 0 0) = 1615 / 2048 := by
  have hgrid : FloatingPoint.IsBinaryFloat 11 (1615 / 2048 : ℝ) := by
    rw [FloatingPoint.isBinaryFloat_iff]
    exact Or.inr ⟨-1, 1615, by norm_num, by norm_num, by norm_num⟩
  have hsplit : tableau4s3pA.lowMatrix 0 0 =
      (1615 / 2048 : ℝ) + (tableau4s3pA.lowMatrix 0 0 - 1615 / 2048) := by ring
  rw [hsplit]
  refine FloatingPoint.rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp
    (by omega) (-1) hgrid (by norm_num) (by norm_num) ?_ ?_
  · simp only [tableau4s3pA_lowMatrix_apply, Fin.val_zero]
    norm_num
  · simp only [tableau4s3pA_lowMatrix_apply, Fin.val_zero]
    norm_num

/-- Exact binary16 rounding of `a_{3,1}^ε = 0.051944240459852` (`1702 / 32768`). -/
theorem rnBinade_tableau4s3pA_lowMatrix_20 :
    FloatingPoint.rnBinade 11 (tableau4s3pA.lowMatrix 2 0) = 1702 / 32768 := by
  have hgrid : FloatingPoint.IsBinaryFloat 11 (1702 / 32768 : ℝ) := by
    rw [FloatingPoint.isBinaryFloat_iff]
    exact Or.inr ⟨-5, 1702, by norm_num, by norm_num, by norm_num⟩
  have hsplit : tableau4s3pA.lowMatrix 2 0 =
      (1702 / 32768 : ℝ) + (tableau4s3pA.lowMatrix 2 0 - 1702 / 32768) := by ring
  rw [hsplit]
  refine FloatingPoint.rnBinade_add_eq_self_of_isBinaryFloat_of_lt_half_ulp
    (by omega) (-5) hgrid (by norm_num) (by norm_num) ?_ ?_
  · simp only [tableau4s3pA_lowMatrix_apply, Fin.val_two, Fin.val_zero]
    norm_num
  · simp only [tableau4s3pA_lowMatrix_apply, Fin.val_two, Fin.val_zero]
    norm_num

/-- **FP16 stability-region shrinkage witness (`Sections/mixedRK.tex`, `fig:StabilityMPA`)**:
at `z = (-100 : ℂ)`, the full-precision `4s3pA` stability function satisfies `‖R_{64}(-100)‖ ≤ 1`,
whereas rounding `A^{(ε)}` to binary16 yields `1 < ‖R_{16}(-100)‖`. -/
theorem tableau4s3pA_vs_fp16_stability_at_neg_100 :
    ‖tableau4s3pA.toButcherTableau.stabilityFunction (-100)‖ ≤ 1 ∧
      1 < ‖tableau4s3pAFP16.toButcherTableau.stabilityFunction (-100)‖ := by
  have h22_eq : tableau4s3pA.lowMatrix 2 2 = tableau4s3pA.lowMatrix 0 0 := by
    simp [tableau4s3pA_lowMatrix_apply]
  refine ⟨?_, ?_⟩
  · have hdet : (tableau4s3pA.toButcherTableau.stabilityPencil (-100)).det ≠ 0 := by
      rw [Matrix.det_fin_four]
      simp only [ButcherTableau.stabilityPencil_apply,
        SplitButcherTableau.toButcherTableau_matrix, Matrix.add_apply, Matrix.one_apply,
        Fin.isValue, tableau4s3pA_highMatrix_apply, tableau4s3pA_lowMatrix_apply]
      push_cast
      norm_num
    rw [stabilityFunction_four_eq_of_det_ne_zero _ hdet, Matrix.det_fin_four, Matrix.det_fin_four]
    simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply,
      SplitButcherTableau.toButcherTableau_matrix, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, ButcherTableau.complexWeights_apply,
      SplitButcherTableau.toButcherTableau_weights, smul_eq_mul, Matrix.one_apply, Fin.isValue,
      tableau4s3pA_highMatrix_apply, tableau4s3pA_lowMatrix_apply, tableau4s3pA_weights_apply]
    push_cast
    norm_num
  · have hdet : (tableau4s3pAFP16.toButcherTableau.stabilityPencil (-100)).det ≠ 0 := by
      rw [Matrix.det_fin_four]
      simp only [ButcherTableau.stabilityPencil_apply,
        SplitButcherTableau.toButcherTableau_matrix, Matrix.add_apply, Matrix.one_apply,
        Fin.isValue, tableau4s3pAFP16, Matrix.of_apply, h22_eq,
        rnBinade_tableau4s3pA_lowMatrix_00, rnBinade_tableau4s3pA_lowMatrix_20]
      simp only [tableau4s3pA_highMatrix_apply, tableau4s3pA_lowMatrix_apply, Fin.isValue,
        FloatingPoint.rnBinade_zero]
      push_cast
      norm_num
    rw [stabilityFunction_four_eq_of_det_ne_zero _ hdet, Matrix.det_fin_four, Matrix.det_fin_four]
    simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply,
      SplitButcherTableau.toButcherTableau_matrix, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.one_apply, ButcherTableau.complexWeights_apply,
      SplitButcherTableau.toButcherTableau_weights, smul_eq_mul, Matrix.one_apply, Fin.isValue,
      tableau4s3pAFP16, Matrix.of_apply, h22_eq,
      rnBinade_tableau4s3pA_lowMatrix_00, rnBinade_tableau4s3pA_lowMatrix_20]
    simp only [tableau4s3pA_highMatrix_apply, tableau4s3pA_lowMatrix_apply,
      tableau4s3pA_weights_apply, Fin.isValue, FloatingPoint.rnBinade_zero]
    push_cast
    norm_num

end IEEE754AndFP16

end Papers.arxiv_2412_16638
