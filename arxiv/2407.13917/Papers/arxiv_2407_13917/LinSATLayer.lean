module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runzhong Wang, Yunhao Zhang, Ziao Guo,
   Tianyi Chen, Xiaokang Yang, Junchi Yan, "LinSATNet: The Positive Linear Satisfiability Neural
   Networks", arXiv:2407.13917 (v1), https://arxiv.org/abs/2407.13917, DOI:
   https://doi.org/10.5555/3618408.3619931. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LinSAT Positive Linear Constraint Encoding and Lagrangian Analysis

This module formalizes the positive linear constraint satisfiability formulation, marginal
distribution encoding, multi-constraint stacking equivalence, benchmark feasibility/infeasibility
systems, and entropic regularization KKT analysis of Wang, Zhang, Guo, Chen, Yang, and Yan,
*LinSATNet: The Positive Linear Satisfiability Neural Networks* (`arXiv:2407.13917v1`).

## Main declarations

- `PosLinearSystem`, `IsPosLinearFeasible`, `isPosLinearFeasible_def`: positive linear packing
  (`A x ≤ b`), covering (`C x ≥ d`), and equality (`E x = f`) constraint systems on `[0, 1]^l`.
- `encodeWeightMatrix`, `encodeScoreMatrix`, `encodeScoreMatrix_pos`: construction and strict
  positivity of the `2 × (l + 1)` weight and temperature-scaled exponential score matrices.
- `packingMarginalU`, `packingMarginalV`, `packing_iff_exists_dummy`: single-constraint packing
  marginal pair, mass balance, and equivalence via a bounded slack variable.
- `coveringMultiplier`, `coveringMarginalU`, `coveringMarginalV`, `one_le_coveringMultiplier`,
  `covering_iff_exists_dummy`: single-constraint covering marginal pair with floor multiplier
  `γ = ⌊∑ c / d⌋`, mass balance, and equivalence via a bounded slack variable.
- `equalityMarginalU`, `equalityMarginalV`, `equalityMarginal_nonneg`,
  `equality_iff_exists_dummy`: single-constraint equality marginal pair, mass balance,
  nonnegativity, and equivalence via a bounded slack variable.
- `stackedMarginalU`, `stackedMarginalV`, `stackedMarginal_nonneg`, `stackedMarginal_balanced`,
  `isPosLinearFeasible_iff_exists_marginalMatrix`,
  `isPosLinearFeasible_iff_exists_nonneg_marginalMatrix`: multi-constraint marginal stacking with
  dedicated per-constraint dummy columns and exact equivalence to positive linear feasibility.
- `appendixDFeasibleSys`, `appendixDPlan`, `appendixD_feasible_x`, `appendixD_feasible_plan`,
  `appendixDInfeasibleSys`, `appendixD_infeasible`: four-variable feasible and infeasible examples
  illustrating joint marginal realizability.
- `entropicObj`, `entropicLagrangian`, `hasDerivAt_entropicLagrangian`,
  `entropicLagrangian_grad_eq_zero_iff`, `entropicKKT_diagonal_of_const_col`,
  `log_exp_score_range_le`, `log_exp_score_range_le_of_matrix`: entropic regularization Lagrangian,
  entrywise partial derivative, KKT stationarity factorization, rank-1 diagonal scaling for
  column-constant marginals, and temperature-scaled logarithmic score-range bounds.

## Source correspondence

Formalizes `arXiv:2407.13917v1` (`example_paper.tex`):
- Section 1, Eq. (1): positive linear constraint system.
- Section 3.3, Eqs. (12)–(16): score matrix encoding,
  packing/covering/equality marginals, and multi-constraint marginal stacking.
- Appendix C, Eqs. (35a)–(37c) & Eq. (38): entropic regularization
  Lagrangian, KKT stationarity, and temperature-scaled convergence bound.
- Appendix D, Eqs. (39)–(42): four-variable feasible and
  infeasible systems.

Iterative Sinkhorn convergence rates (Section 3.2) and neural case studies (Sections 4–6) are
not part of this module.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_13917

/-! ### Positive Linear Constraint Systems -/

/-- A positive linear constraint system `A x ≤ b`, `C x ≥ d`, `E x = f` on `x ∈ [0, 1]^l`
with nonnegative coefficient matrices and right-hand side vectors. -/
@[ext]
structure PosLinearSystem (mA mC mE l : ℕ) where
  /-- Packing constraint matrix `A` (`mA × l`). -/
  A : Matrix (Fin mA) (Fin l) ℝ
  /-- Packing upper-bound vector `b`. -/
  b : Fin mA → ℝ
  /-- Covering constraint matrix `C` (`mC × l`). -/
  C : Matrix (Fin mC) (Fin l) ℝ
  /-- Covering lower-bound vector `d`. -/
  d : Fin mC → ℝ
  /-- Equality constraint matrix `E` (`mE × l`). -/
  E : Matrix (Fin mE) (Fin l) ℝ
  /-- Equality target vector `f`. -/
  f : Fin mE → ℝ
  /-- Entrywise nonnegativity of `A`. -/
  A_nonneg : ∀ i j, 0 ≤ A i j
  /-- Entrywise nonnegativity of `b`. -/
  b_nonneg : ∀ i, 0 ≤ b i
  /-- Entrywise nonnegativity of `C`. -/
  C_nonneg : ∀ i j, 0 ≤ C i j
  /-- Entrywise nonnegativity of `d`. -/
  d_nonneg : ∀ i, 0 ≤ d i
  /-- Entrywise nonnegativity of `E`. -/
  E_nonneg : ∀ i j, 0 ≤ E i j
  /-- Entrywise nonnegativity of `f`. -/
  f_nonneg : ∀ i, 0 ≤ f i

/-- Feasibility predicate asserting `x ∈ [0, 1]^l` satisfies `A x ≤ b`, `C x ≥ d`, and `E x = f`. -/
@[expose]
def IsPosLinearFeasible {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (x : Fin l → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
    (∀ i, ∑ j, sys.A i j * x j ≤ sys.b i) ∧
    (∀ i, sys.d i ≤ ∑ j, sys.C i j * x j) ∧
    (∀ i, ∑ j, sys.E i j * x j = sys.f i)

/-- Unfolding characterization of `IsPosLinearFeasible`. -/
theorem isPosLinearFeasible_def {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (x : Fin l → ℝ) :
    IsPosLinearFeasible sys x ↔
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
        (∀ i, ∑ j, sys.A i j * x j ≤ sys.b i) ∧
        (∀ i, sys.d i ≤ ∑ j, sys.C i j * x j) ∧
        (∀ i, ∑ j, sys.E i j * x j = sys.f i) :=
  Iff.rfl

/-! ### Weight and Score Matrix Encoding -/

/-- Encodes an `l`-dimensional vector `y` and dummy value `β` into a `2 × (l + 1)` weight matrix
with `[y_1, …, y_l, β]` in row `0` and `[β, …, β]` in row `1`. -/
@[expose]
def encodeWeightMatrix {l : ℕ} (y : Fin l → ℝ) (β : ℝ) : Matrix (Fin 2) (Fin (l + 1)) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then Fin.lastCases β y j else β

/-- Defining entry formula for `encodeWeightMatrix`. -/
theorem encodeWeightMatrix_def {l : ℕ} (y : Fin l → ℝ) (β : ℝ) (i : Fin 2)
    (j : Fin (l + 1)) :
    encodeWeightMatrix y β i j = if i = 0 then Fin.lastCases β y j else β :=
  rfl

@[simp]
theorem encodeWeightMatrix_zero_castSucc {l : ℕ} (y : Fin l → ℝ) (β : ℝ) (j : Fin l) :
    encodeWeightMatrix y β 0 (Fin.castSucc j) = y j := by
  simp [encodeWeightMatrix_def]

@[simp]
theorem encodeWeightMatrix_zero_last {l : ℕ} (y : Fin l → ℝ) (β : ℝ) :
    encodeWeightMatrix y β 0 (Fin.last l) = β := by
  simp [encodeWeightMatrix_def]

@[simp]
theorem encodeWeightMatrix_one {l : ℕ} (y : Fin l → ℝ) (β : ℝ) (j : Fin (l + 1)) :
    encodeWeightMatrix y β 1 j = β := by
  simp [encodeWeightMatrix_def]

/-- Temperature-scaled exponential score matrix `S = exp(W / τ)` associated with `y` and `β`. -/
@[expose]
noncomputable def encodeScoreMatrix {l : ℕ} (y : Fin l → ℝ) (β τ : ℝ) :
    Matrix (Fin 2) (Fin (l + 1)) ℝ :=
  (encodeWeightMatrix y β).map fun w ↦ Real.exp (w / τ)

/-- Defining entry formula for `encodeScoreMatrix`. -/
theorem encodeScoreMatrix_def {l : ℕ} (y : Fin l → ℝ) (β τ : ℝ) (i : Fin 2)
    (j : Fin (l + 1)) :
    encodeScoreMatrix y β τ i j = Real.exp (encodeWeightMatrix y β i j / τ) :=
  rfl

@[simp]
theorem encodeScoreMatrix_zero_castSucc {l : ℕ} (y : Fin l → ℝ) (β τ : ℝ) (j : Fin l) :
    encodeScoreMatrix y β τ 0 (Fin.castSucc j) = Real.exp (y j / τ) := by
  simp [encodeScoreMatrix_def]

@[simp]
theorem encodeScoreMatrix_zero_last {l : ℕ} (y : Fin l → ℝ) (β τ : ℝ) :
    encodeScoreMatrix y β τ 0 (Fin.last l) = Real.exp (β / τ) := by
  simp [encodeScoreMatrix_def]

@[simp]
theorem encodeScoreMatrix_one {l : ℕ} (y : Fin l → ℝ) (β τ : ℝ) (j : Fin (l + 1)) :
    encodeScoreMatrix y β τ 1 j = Real.exp (β / τ) := by
  simp [encodeScoreMatrix_def]

/-- Every entry of `encodeScoreMatrix y β τ` is strictly positive. -/
theorem encodeScoreMatrix_pos {l : ℕ} (y : Fin l → ℝ) (β τ : ℝ) (i : Fin 2)
    (j : Fin (l + 1)) :
    0 < encodeScoreMatrix y β τ i j := by
  rw [encodeScoreMatrix_def]
  exact Real.exp_pos _

/-! ### Single-Constraint Marginal Encodings -/

/-- Column marginal vector `u_p = [a_1, …, a_l, b]` for a packing constraint `a · x ≤ b`. -/
def packingMarginalU {l : ℕ} (a : Fin l → ℝ) (b : ℝ) : Fin (l + 1) → ℝ :=
  Fin.lastCases b a

/-- Row marginal vector `v_p = [b, ∑ j, a j]` for a packing constraint `a · x ≤ b`. -/
def packingMarginalV {l : ℕ} (a : Fin l → ℝ) (b : ℝ) : Fin 2 → ℝ :=
  ![b, ∑ j, a j]

@[simp]
theorem packingMarginalU_castSucc {l : ℕ} (a : Fin l → ℝ) (b : ℝ) (j : Fin l) :
    packingMarginalU a b (Fin.castSucc j) = a j :=
  Fin.lastCases_castSucc j

@[simp]
theorem packingMarginalU_last {l : ℕ} (a : Fin l → ℝ) (b : ℝ) :
    packingMarginalU a b (Fin.last l) = b :=
  Fin.lastCases_last

@[simp]
theorem packingMarginalV_zero {l : ℕ} (a : Fin l → ℝ) (b : ℝ) :
    packingMarginalV a b 0 = b := by
  simp [packingMarginalV]

@[simp]
theorem packingMarginalV_one {l : ℕ} (a : Fin l → ℝ) (b : ℝ) :
    packingMarginalV a b 1 = ∑ j, a j := by
  simp [packingMarginalV]

/-- Total mass balance between the column and row packing marginals. -/
theorem sum_packingMarginalU_eq_sum_packingMarginalV {l : ℕ} (a : Fin l → ℝ) (b : ℝ) :
    ∑ j, packingMarginalU a b j = ∑ i, packingMarginalV a b i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
  simp [add_comm]

/-- A packing inequality `a · x ≤ b` on `x ∈ [0, 1]^l` is equivalent to the existence of a slack
variable `xd ∈ [0, 1]` satisfying the two-row transportation marginal equations. -/
theorem packing_iff_exists_dummy {l : ℕ} (a x : Fin l → ℝ) (b : ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (ha : ∀ j, 0 ≤ a j) (hb : 0 ≤ b) :
    (∑ j, a j * x j ≤ b) ↔
      ∃ xd, 0 ≤ xd ∧ xd ≤ 1 ∧
        ∑ j, a j * x j + b * xd = b ∧
        ∑ j, a j * (1 - x j) + b * (1 - xd) = ∑ j, a j := by
  have hcomp : ∀ xd : ℝ,
      (∑ j, a j * x j + b * xd) + (∑ j, a j * (1 - x j) + b * (1 - xd)) =
        (∑ j, a j) + b := by
    intro xd
    have hsum : ∑ j, (a j * x j + a j * (1 - x j)) = ∑ j, a j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc
      (∑ j, a j * x j + b * xd) + (∑ j, a j * (1 - x j) + b * (1 - xd))
          = ((∑ j, a j * x j) + ∑ j, a j * (1 - x j)) + (b * xd + b * (1 - xd)) :=
            add_add_add_comm _ _ _ _
      _ = (∑ j, (a j * x j + a j * (1 - x j))) + (b * xd + b * (1 - xd)) := by
            rw [← Finset.sum_add_distrib]
      _ = (∑ j, a j) + b := by
            rw [hsum]
            ring
  constructor
  · intro hle
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hsum_nonneg : 0 ≤ ∑ j, a j * x j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (hx j).1
      have hsum_zero : ∑ j, a j * x j = 0 := le_antisymm hle hsum_nonneg
      refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩
      · simp [hsum_zero]
      · have htot := hcomp 0
        linarith
    · refine ⟨(b - ∑ j, a j * x j) / b, ?_, ?_, ?_, ?_⟩
      · exact div_nonneg (sub_nonneg.mpr hle) (le_of_lt hb_pos)
      · rw [div_le_one hb_pos]
        have hsum_nonneg : 0 ≤ ∑ j, a j * x j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (hx j).1
        linarith
      · have hmul : b * ((b - ∑ j, a j * x j) / b) = b - ∑ j, a j * x j :=
          mul_div_cancel₀ _ (ne_of_gt hb_pos)
        linarith
      · have hmul : b * ((b - ∑ j, a j * x j) / b) = b - ∑ j, a j * x j :=
          mul_div_cancel₀ _ (ne_of_gt hb_pos)
        have htot := hcomp ((b - ∑ j, a j * x j) / b)
        linarith
  · rintro ⟨xd, hxd0, _, hrow0, _⟩
    have hbd : 0 ≤ b * xd := mul_nonneg hb hxd0
    linarith

/-- Integer floor multiplier `γ = ⌊(∑ j, c j) / d⌋` for a covering constraint `c · x ≥ d`. -/
noncomputable def coveringMultiplier {l : ℕ} (c : Fin l → ℝ) (d : ℝ) : ℕ :=
  Nat.floor ((∑ j, c j) / d)

/-- Column marginal vector `u_c = [c_1, …, c_l, γ d]` for a covering constraint `c · x ≥ d`. -/
noncomputable def coveringMarginalU {l : ℕ} (c : Fin l → ℝ) (d : ℝ) : Fin (l + 1) → ℝ :=
  Fin.lastCases ((coveringMultiplier c d : ℝ) * d) c

/-- Row marginal vector `v_c = [(γ + 1) d, ∑ j, c j - d]` for a covering constraint `c · x ≥ d`. -/
noncomputable def coveringMarginalV {l : ℕ} (c : Fin l → ℝ) (d : ℝ) : Fin 2 → ℝ :=
  ![((coveringMultiplier c d : ℝ) + 1) * d, ∑ j, c j - d]

@[simp]
theorem coveringMarginalU_castSucc {l : ℕ} (c : Fin l → ℝ) (d : ℝ) (j : Fin l) :
    coveringMarginalU c d (Fin.castSucc j) = c j :=
  Fin.lastCases_castSucc j

@[simp]
theorem coveringMarginalU_last {l : ℕ} (c : Fin l → ℝ) (d : ℝ) :
    coveringMarginalU c d (Fin.last l) = (coveringMultiplier c d : ℝ) * d :=
  Fin.lastCases_last

@[simp]
theorem coveringMarginalV_zero {l : ℕ} (c : Fin l → ℝ) (d : ℝ) :
    coveringMarginalV c d 0 = ((coveringMultiplier c d : ℝ) + 1) * d := by
  simp [coveringMarginalV]

@[simp]
theorem coveringMarginalV_one {l : ℕ} (c : Fin l → ℝ) (d : ℝ) :
    coveringMarginalV c d 1 = ∑ j, c j - d := by
  simp [coveringMarginalV]

/-- Whenever `0 < d` and `d ≤ ∑ j, c j`, the covering multiplier satisfies `1 ≤ γ`. -/
theorem one_le_coveringMultiplier {l : ℕ} (c : Fin l → ℝ) (d : ℝ)
    (hd : 0 < d) (hcd : d ≤ ∑ j, c j) :
    1 ≤ coveringMultiplier c d := by
  rw [coveringMultiplier, Nat.one_le_floor_iff]
  exact (one_le_div hd).mpr hcd

/-- Total mass balance between the column and row covering marginals. -/
theorem sum_coveringMarginalU_eq_sum_coveringMarginalV {l : ℕ} (c : Fin l → ℝ) (d : ℝ) :
    ∑ j, coveringMarginalU c d j = ∑ i, coveringMarginalV c d i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
  simp only [coveringMarginalU_castSucc, coveringMarginalU_last,
    coveringMarginalV_zero, coveringMarginalV_one]
  ring

/-- A covering inequality `d ≤ c · x` on `x ∈ [0, 1]^l` is equivalent to the existence of a slack
variable `xd ∈ [0, 1]` satisfying the two-row transportation marginal equations. -/
theorem covering_iff_exists_dummy {l : ℕ} (c x : Fin l → ℝ) (d : ℝ)
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (hc : ∀ j, 0 ≤ c j) (hd : 0 < d) (hcd : d ≤ ∑ j, c j) :
    (d ≤ ∑ j, c j * x j) ↔
      ∃ xd, 0 ≤ xd ∧ xd ≤ 1 ∧
        ∑ j, c j * x j + (coveringMultiplier c d : ℝ) * d * xd =
          ((coveringMultiplier c d : ℝ) + 1) * d ∧
        ∑ j, c j * (1 - x j) + (coveringMultiplier c d : ℝ) * d * (1 - xd) =
          ∑ j, c j - d := by
  set γ : ℕ := coveringMultiplier c d
  have hγ_ge : 1 ≤ γ := one_le_coveringMultiplier c d hd hcd
  have hγ_pos : (0 : ℝ) < (γ : ℝ) * d := by
    have h1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ_ge
    positivity
  have hcomp : ∀ xd : ℝ,
      (∑ j, c j * x j + (γ : ℝ) * d * xd) +
        (∑ j, c j * (1 - x j) + (γ : ℝ) * d * (1 - xd)) =
        ((γ : ℝ) + 1) * d + (∑ j, c j - d) := by
    intro xd
    have hsum : ∑ j, (c j * x j + c j * (1 - x j)) = ∑ j, c j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    calc
      (∑ j, c j * x j + (γ : ℝ) * d * xd) +
          (∑ j, c j * (1 - x j) + (γ : ℝ) * d * (1 - xd))
          = ((∑ j, c j * x j) + ∑ j, c j * (1 - x j)) +
              ((γ : ℝ) * d * xd + (γ : ℝ) * d * (1 - xd)) :=
            add_add_add_comm _ _ _ _
      _ = (∑ j, (c j * x j + c j * (1 - x j))) +
              ((γ : ℝ) * d * xd + (γ : ℝ) * d * (1 - xd)) := by
            rw [← Finset.sum_add_distrib]
      _ = ((γ : ℝ) + 1) * d + (∑ j, c j - d) := by
            rw [hsum]
            ring
  constructor
  · intro hge
    have hsum_le : ∑ j, c j * x j ≤ ∑ j, c j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_of_le_one_right (hc j) (hx j).2
    have hlt_floor : (∑ j, c j) / d < (γ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsum_lt : ∑ j, c j < ((γ : ℝ) + 1) * d := (div_lt_iff₀ hd).mp hlt_floor
    refine ⟨(((γ : ℝ) + 1) * d - ∑ j, c j * x j) / ((γ : ℝ) * d), ?_, ?_, ?_, ?_⟩
    · refine div_nonneg ?_ (le_of_lt hγ_pos)
      linarith
    · rw [div_le_one hγ_pos]
      linarith
    · have hmul : (γ : ℝ) * d * ((((γ : ℝ) + 1) * d - ∑ j, c j * x j) / ((γ : ℝ) * d)) =
          ((γ : ℝ) + 1) * d - ∑ j, c j * x j :=
        mul_div_cancel₀ _ (ne_of_gt hγ_pos)
      linarith
    · have hmul : (γ : ℝ) * d * ((((γ : ℝ) + 1) * d - ∑ j, c j * x j) / ((γ : ℝ) * d)) =
          ((γ : ℝ) + 1) * d - ∑ j, c j * x j :=
        mul_div_cancel₀ _ (ne_of_gt hγ_pos)
      have htot := hcomp ((((γ : ℝ) + 1) * d - ∑ j, c j * x j) / ((γ : ℝ) * d))
      linarith
  · rintro ⟨xd, _, hxd1, hrow0, _⟩
    have hmul_le : (γ : ℝ) * d * xd ≤ (γ : ℝ) * d :=
      mul_le_of_le_one_right (le_of_lt hγ_pos) hxd1
    linarith

/-- Column marginal vector `u_e = [e_1, …, e_l, 0]` for an equality constraint `e · x = f`. -/
def equalityMarginalU {l : ℕ} (e : Fin l → ℝ) : Fin (l + 1) → ℝ :=
  Fin.lastCases 0 e

/-- Row marginal vector `v_e = [f, ∑ j, e j - f]` for an equality constraint `e · x = f`. -/
def equalityMarginalV {l : ℕ} (e : Fin l → ℝ) (f : ℝ) : Fin 2 → ℝ :=
  ![f, ∑ j, e j - f]

@[simp]
theorem equalityMarginalU_castSucc {l : ℕ} (e : Fin l → ℝ) (j : Fin l) :
    equalityMarginalU e (Fin.castSucc j) = e j :=
  Fin.lastCases_castSucc j

@[simp]
theorem equalityMarginalU_last {l : ℕ} (e : Fin l → ℝ) :
    equalityMarginalU e (Fin.last l) = 0 :=
  Fin.lastCases_last

@[simp]
theorem equalityMarginalV_zero {l : ℕ} (e : Fin l → ℝ) (f : ℝ) :
    equalityMarginalV e f 0 = f := by
  simp [equalityMarginalV]

@[simp]
theorem equalityMarginalV_one {l : ℕ} (e : Fin l → ℝ) (f : ℝ) :
    equalityMarginalV e f 1 = ∑ j, e j - f := by
  simp [equalityMarginalV]

/-- Total mass balance between the column and row equality marginals. -/
theorem sum_equalityMarginalU_eq_sum_equalityMarginalV {l : ℕ} (e : Fin l → ℝ) (f : ℝ) :
    ∑ j, equalityMarginalU e j = ∑ i, equalityMarginalV e f i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]
  simp

/-- Nonnegativity of the column and row equality marginals when `e ≥ 0` and `0 ≤ f ≤ ∑ j, e j`. -/
theorem equalityMarginal_nonneg {l : ℕ} (e : Fin l → ℝ) (f : ℝ)
    (he : ∀ j, 0 ≤ e j) (hf0 : 0 ≤ f) (hfe : f ≤ ∑ j, e j) :
    (∀ j, 0 ≤ equalityMarginalU e j) ∧ (∀ i, 0 ≤ equalityMarginalV e f i) := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · simp
    · simp [he k]
  · fin_cases i
    · simp [hf0]
    · simp [sub_nonneg.mpr hfe]

/-- An equality constraint `e · x = f` on `x ∈ [0, 1]^l` is equivalent to the existence of a slack
variable `xd ∈ [0, 1]` satisfying the two-row transportation marginal equations. -/
theorem equality_iff_exists_dummy {l : ℕ} (e x : Fin l → ℝ) (f : ℝ) :
    (∑ j, e j * x j = f) ↔
      ∃ xd, 0 ≤ xd ∧ xd ≤ 1 ∧
        ∑ j, e j * x j + 0 * xd = f ∧
        ∑ j, e j * (1 - x j) + 0 * (1 - xd) = ∑ j, e j - f := by
  constructor
  · intro heq
    refine ⟨0, le_rfl, zero_le_one, ?_, ?_⟩
    · simp [heq]
    · have hsum : ∑ j, e j * (1 - x j) = (∑ j, e j) - ∑ j, e j * x j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp [hsum, heq]
  · rintro ⟨xd, _, _, hrow0, _⟩
    simpa using hrow0

/-! ### Multi-Constraint Marginal Stacking and Equivalence -/

private def rowCoeff {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) :
    Fin (mA + mC + mE) → Fin l → ℝ :=
  Fin.addCases (m := mA + mC) (n := mE)
    (Fin.addCases (m := mA) (n := mC) (fun i ↦ sys.A i) (fun i ↦ sys.C i))
    (fun i ↦ sys.E i)

@[simp]
private lemma rowCoeff_pack {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) (i : Fin mA) :
    rowCoeff sys (Fin.castAdd mE (Fin.castAdd mC i)) = sys.A i := by
  simp [rowCoeff]

@[simp]
private lemma rowCoeff_cov {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) (i : Fin mC) :
    rowCoeff sys (Fin.castAdd mE (Fin.natAdd mA i)) = sys.C i := by
  simp [rowCoeff]

@[simp]
private lemma rowCoeff_eq {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) (i : Fin mE) :
    rowCoeff sys (Fin.natAdd (mA + mC) i) = sys.E i := by
  simp [rowCoeff]

private noncomputable def dummyWeight {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) :
    Fin (mA + mC + mE) → ℝ :=
  Fin.addCases (m := mA + mC) (n := mE)
    (Fin.addCases (m := mA) (n := mC) sys.b
      fun i ↦ (coveringMultiplier (sys.C i) (sys.d i) : ℝ) * sys.d i)
    (fun _ ↦ 0)

@[simp]
private lemma dummyWeight_pack {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) (i : Fin mA) :
    dummyWeight sys (Fin.castAdd mE (Fin.castAdd mC i)) = sys.b i := by
  simp [dummyWeight]

@[simp]
private lemma dummyWeight_cov {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) (i : Fin mC) :
    dummyWeight sys (Fin.castAdd mE (Fin.natAdd mA i)) =
      (coveringMultiplier (sys.C i) (sys.d i) : ℝ) * sys.d i := by
  simp [dummyWeight]

@[simp]
private lemma dummyWeight_eq {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) (i : Fin mE) :
    dummyWeight sys (Fin.natAdd (mA + mC) i) = 0 := by
  simp [dummyWeight]

/-- Stacked column marginal matrix `U ∈ ℝ^{(mA + mC + mE) × (l + mA + mC + mE)}` encoding all
packing, covering, and equality constraints with dedicated per-constraint dummy columns. -/
noncomputable def stackedMarginalU {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (η : Fin (mA + mC + mE)) : Fin (l + (mA + mC + mE)) → ℝ :=
  Fin.addCases (rowCoeff sys η) (fun r ↦ if r = η then dummyWeight sys η else 0)

/-- Stacked row marginal matrix `V ∈ ℝ^{(mA + mC + mE) × 2}` encoding the target row totals
for each packing, covering, and equality constraint. -/
noncomputable def stackedMarginalV {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l) :
    Fin (mA + mC + mE) → Fin 2 → ℝ :=
  Fin.addCases (m := mA + mC) (n := mE)
    (Fin.addCases (m := mA) (n := mC)
      (fun i ↦ packingMarginalV (sys.A i) (sys.b i))
      (fun i ↦ coveringMarginalV (sys.C i) (sys.d i)))
    (fun i ↦ equalityMarginalV (sys.E i) (sys.f i))

@[simp]
theorem stackedMarginalU_pack_castAdd {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mA) (j : Fin l) :
    stackedMarginalU sys (Fin.castAdd mE (Fin.castAdd mC i))
      (Fin.castAdd (mA + mC + mE) j) = sys.A i j := by
  simp [stackedMarginalU]

@[simp]
theorem stackedMarginalU_cov_castAdd {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mC) (j : Fin l) :
    stackedMarginalU sys (Fin.castAdd mE (Fin.natAdd mA i))
      (Fin.castAdd (mA + mC + mE) j) = sys.C i j := by
  simp [stackedMarginalU]

@[simp]
theorem stackedMarginalU_eq_castAdd {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mE) (j : Fin l) :
    stackedMarginalU sys (Fin.natAdd (mA + mC) i)
      (Fin.castAdd (mA + mC + mE) j) = sys.E i j := by
  simp [stackedMarginalU]

@[simp]
theorem stackedMarginalU_natAdd_of_ne {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (η r : Fin (mA + mC + mE)) (h : r ≠ η) :
    stackedMarginalU sys η (Fin.natAdd l r) = 0 := by
  simp [stackedMarginalU, h]

@[simp]
theorem stackedMarginalU_pack_natAdd {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mA) :
    stackedMarginalU sys (Fin.castAdd mE (Fin.castAdd mC i))
      (Fin.natAdd l (Fin.castAdd mE (Fin.castAdd mC i))) = sys.b i := by
  simp [stackedMarginalU]

@[simp]
theorem stackedMarginalU_cov_natAdd {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mC) :
    stackedMarginalU sys (Fin.castAdd mE (Fin.natAdd mA i))
      (Fin.natAdd l (Fin.castAdd mE (Fin.natAdd mA i))) =
      (coveringMultiplier (sys.C i) (sys.d i) : ℝ) * sys.d i := by
  simp [stackedMarginalU]

@[simp]
theorem stackedMarginalU_eq_natAdd {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mE) :
    stackedMarginalU sys (Fin.natAdd (mA + mC) i)
      (Fin.natAdd l (Fin.natAdd (mA + mC) i)) = 0 := by
  simp [stackedMarginalU]

@[simp]
theorem stackedMarginalV_pack {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mA) :
    stackedMarginalV sys (Fin.castAdd mE (Fin.castAdd mC i)) =
      packingMarginalV (sys.A i) (sys.b i) := by
  simp [stackedMarginalV]

@[simp]
theorem stackedMarginalV_cov {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mC) :
    stackedMarginalV sys (Fin.castAdd mE (Fin.natAdd mA i)) =
      coveringMarginalV (sys.C i) (sys.d i) := by
  simp [stackedMarginalV]

@[simp]
theorem stackedMarginalV_eq {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (i : Fin mE) :
    stackedMarginalV sys (Fin.natAdd (mA + mC) i) =
      equalityMarginalV (sys.E i) (sys.f i) := by
  simp [stackedMarginalV]

private lemma rowCoeff_nonneg {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (η : Fin (mA + mC + mE)) (j : Fin l) :
    0 ≤ rowCoeff sys η j := by
  revert η
  rw [Fin.forall_fin_add]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Fin.forall_fin_add]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [rowCoeff_pack]
      exact sys.A_nonneg i j
    · rw [rowCoeff_cov]
      exact sys.C_nonneg i j
  · rw [rowCoeff_eq]
    exact sys.E_nonneg i j

private lemma dummyWeight_nonneg {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (η : Fin (mA + mC + mE)) :
    0 ≤ dummyWeight sys η := by
  revert η
  rw [Fin.forall_fin_add]
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [Fin.forall_fin_add]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [dummyWeight_pack]
      exact sys.b_nonneg i
    · rw [dummyWeight_cov]
      exact mul_nonneg (Nat.cast_nonneg _) (sys.d_nonneg i)
  · rw [dummyWeight_eq]

/-- All entries of `stackedMarginalU` and `stackedMarginalV` are nonnegative when the covering
and equality right-hand sides do not exceed the corresponding row sums. -/
theorem stackedMarginal_nonneg {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (hd_le : ∀ i, sys.d i ≤ ∑ j, sys.C i j) (hf_le : ∀ i, sys.f i ≤ ∑ j, sys.E i j) :
    (∀ η j, 0 ≤ stackedMarginalU sys η j) ∧
      (∀ η i, 0 ≤ stackedMarginalV sys η i) := by
  refine ⟨fun η col ↦ ?_, fun η i ↦ ?_⟩
  · refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) col
    · simp only [stackedMarginalU, Fin.addCases_left]
      exact rowCoeff_nonneg sys η j
    · simp only [stackedMarginalU, Fin.addCases_right]
      split_ifs
      · exact dummyWeight_nonneg sys η
      · exact le_rfl
  · revert η i
    rw [Fin.forall_fin_add]
    refine ⟨?_, fun iE ↦ ?_⟩
    · rw [Fin.forall_fin_add]
      refine ⟨fun iA ↦ ?_, fun iC ↦ ?_⟩
      · rw [Fin.forall_fin_two]
        simp only [stackedMarginalV_pack, packingMarginalV_zero, packingMarginalV_one]
        exact ⟨sys.b_nonneg iA, Finset.sum_nonneg fun j _ ↦ sys.A_nonneg iA j⟩
      · rw [Fin.forall_fin_two]
        simp only [stackedMarginalV_cov, coveringMarginalV_zero, coveringMarginalV_one]
        refine ⟨mul_nonneg (by positivity) (sys.d_nonneg iC), sub_nonneg.mpr (hd_le iC)⟩
    · rw [Fin.forall_fin_two]
      simp only [stackedMarginalV_eq, equalityMarginalV_zero, equalityMarginalV_one]
      exact ⟨sys.f_nonneg iE, sub_nonneg.mpr (hf_le iE)⟩

/-- Every constraint row `η` in the stacked marginal matrices has equal column and row
total mass. -/
theorem stackedMarginal_balanced {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (η : Fin (mA + mC + mE)) :
    ∑ j, stackedMarginalU sys η j = ∑ i, stackedMarginalV sys η i := by
  have hsumU : ∑ col, stackedMarginalU sys η col =
      (∑ j : Fin l, rowCoeff sys η j) + dummyWeight sys η := by
    rw [Fin.sum_univ_add]
    simp only [stackedMarginalU, Fin.addCases_left, Fin.addCases_right]
    rw [Finset.sum_ite_eq' Finset.univ η]
    simp
  rw [hsumU]
  revert η
  rw [Fin.forall_fin_add]
  refine ⟨?_, fun iE ↦ ?_⟩
  · rw [Fin.forall_fin_add]
    refine ⟨fun iA ↦ ?_, fun iC ↦ ?_⟩
    · rw [rowCoeff_pack, dummyWeight_pack, stackedMarginalV_pack,
        ← sum_packingMarginalU_eq_sum_packingMarginalV, Fin.sum_univ_castSucc]
      simp
    · rw [rowCoeff_cov, dummyWeight_cov, stackedMarginalV_cov,
        ← sum_coveringMarginalU_eq_sum_coveringMarginalV, Fin.sum_univ_castSucc]
      simp
  · rw [rowCoeff_eq, dummyWeight_eq, stackedMarginalV_eq,
      ← sum_equalityMarginalU_eq_sum_equalityMarginalV, Fin.sum_univ_castSucc]
    simp

private lemma sum_plan_stackedMarginalU {mA mC mE l : ℕ} (sys : PosLinearSystem mA mC mE l)
    (Z : Matrix (Fin 2) (Fin (l + (mA + mC + mE))) ℝ)
    (η : Fin (mA + mC + mE)) (i : Fin 2) :
    ∑ col, Z i col * stackedMarginalU sys η col =
      (∑ j : Fin l, rowCoeff sys η j * Z i (Fin.castAdd (mA + mC + mE) j)) +
        dummyWeight sys η * Z i (Fin.natAdd l η) := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [stackedMarginalU, mul_comm]
  · rw [Finset.sum_eq_single η]
    · simp [stackedMarginalU, mul_comm]
    · intro r _ hr
      simp [stackedMarginalU, hr]
    · intro hmem
      exact absurd (Finset.mem_univ η) hmem

/-- Main equivalence theorem: a vector `x : Fin l → ℝ` is feasible for `sys` if and only if
there exists a column-normalized matrix `Z ∈ [0, 1]^{2 × (l + mA + mC + mE)}` whose first `l`
entries in row `0` equal `x` and which satisfies all stacked marginal equations. -/
theorem isPosLinearFeasible_iff_exists_marginalMatrix {mA mC mE l : ℕ}
    (sys : PosLinearSystem mA mC mE l) (x : Fin l → ℝ)
    (hd_pos : ∀ i, 0 < sys.d i)
    (hd_le : ∀ i, sys.d i ≤ ∑ j, sys.C i j) :
    IsPosLinearFeasible sys x ↔
      ∃ Z : Matrix (Fin 2) (Fin (l + (mA + mC + mE))) ℝ,
        (∀ i j, 0 ≤ Z i j) ∧
        (∀ j, ∑ i, Z i j = 1) ∧
        (∀ j : Fin l, Z 0 (Fin.castAdd (mA + mC + mE) j) = x j) ∧
        (∀ η i, ∑ j, Z i j * stackedMarginalU sys η j = stackedMarginalV sys η i) := by
  constructor
  · rintro ⟨hx, hA, hC, hE⟩
    have hexA : ∀ i : Fin mA, ∃ xd, 0 ≤ xd ∧ xd ≤ 1 ∧
        ∑ j, sys.A i j * x j + sys.b i * xd = sys.b i ∧
        ∑ j, sys.A i j * (1 - x j) + sys.b i * (1 - xd) = ∑ j, sys.A i j :=
      fun i ↦ (packing_iff_exists_dummy (sys.A i) x (sys.b i) hx
        (sys.A_nonneg i) (sys.b_nonneg i)).mp (hA i)
    have hexC : ∀ i : Fin mC, ∃ xd, 0 ≤ xd ∧ xd ≤ 1 ∧
        ∑ j, sys.C i j * x j + (coveringMultiplier (sys.C i) (sys.d i) : ℝ) * sys.d i * xd =
          ((coveringMultiplier (sys.C i) (sys.d i) : ℝ) + 1) * sys.d i ∧
        ∑ j, sys.C i j * (1 - x j) +
            (coveringMultiplier (sys.C i) (sys.d i) : ℝ) * sys.d i * (1 - xd) =
          ∑ j, sys.C i j - sys.d i :=
      fun i ↦ (covering_iff_exists_dummy (sys.C i) x (sys.d i) hx
        (sys.C_nonneg i) (hd_pos i) (hd_le i)).mp (hC i)
    have hexE : ∀ i : Fin mE, ∃ xd, 0 ≤ xd ∧ xd ≤ 1 ∧
        ∑ j, sys.E i j * x j + 0 * xd = sys.f i ∧
        ∑ j, sys.E i j * (1 - x j) + 0 * (1 - xd) = ∑ j, sys.E i j - sys.f i :=
      fun i ↦ (equality_iff_exists_dummy (sys.E i) x (sys.f i)).mp (hE i)
    let xdA : Fin mA → ℝ := fun i ↦ Classical.choose (hexA i)
    let xdC : Fin mC → ℝ := fun i ↦ Classical.choose (hexC i)
    let xdE : Fin mE → ℝ := fun i ↦ Classical.choose (hexE i)
    let xd : Fin (mA + mC + mE) → ℝ :=
      Fin.addCases (m := mA + mC) (n := mE) (Fin.addCases (m := mA) (n := mC) xdA xdC) xdE
    let colTop : Fin (l + (mA + mC + mE)) → ℝ := Fin.addCases x xd
    have hcolTop : ∀ col, 0 ≤ colTop col ∧ colTop col ≤ 1 := by
      intro col
      refine Fin.addCases (fun j ↦ ?_) (fun η ↦ ?_) col
      · simpa [colTop] using hx j
      · simp only [colTop, Fin.addCases_right]
        revert η
        rw [Fin.forall_fin_add]
        refine ⟨?_, fun iE ↦ ?_⟩
        · rw [Fin.forall_fin_add]
          refine ⟨fun iA ↦ ?_, fun iC ↦ ?_⟩
          · simp only [xd, Fin.addCases_left]
            exact ⟨(Classical.choose_spec (hexA iA)).1, (Classical.choose_spec (hexA iA)).2.1⟩
          · simp only [xd, Fin.addCases_left, Fin.addCases_right]
            exact ⟨(Classical.choose_spec (hexC iC)).1, (Classical.choose_spec (hexC iC)).2.1⟩
        · simp only [xd, Fin.addCases_right]
          exact ⟨(Classical.choose_spec (hexE iE)).1, (Classical.choose_spec (hexE iE)).2.1⟩
    let Z : Matrix (Fin 2) (Fin (l + (mA + mC + mE))) ℝ :=
      Matrix.of fun i col ↦ if i = 0 then colTop col else 1 - colTop col
    refine ⟨Z, fun i col ↦ ?_, fun col ↦ ?_, fun j ↦ ?_, fun η i ↦ ?_⟩
    · fin_cases i
      · simp [Z, (hcolTop col).1]
      · simp [Z, sub_nonneg.mpr (hcolTop col).2]
    · rw [Fin.sum_univ_two]
      simp [Z]
    · simp [Z, colTop]
    · rw [sum_plan_stackedMarginalU]
      revert η i
      rw [Fin.forall_fin_add]
      refine ⟨?_, fun iE ↦ ?_⟩
      · rw [Fin.forall_fin_add]
        refine ⟨fun iA ↦ ?_, fun iC ↦ ?_⟩
        · rw [Fin.forall_fin_two]
          have hspec := (Classical.choose_spec (hexA iA)).2.2
          refine ⟨?_, ?_⟩
          · simpa [Z, colTop, xd, xdA, rowCoeff_pack, dummyWeight_pack,
              stackedMarginalV_pack] using hspec.1
          · simpa [Z, colTop, xd, xdA, rowCoeff_pack, dummyWeight_pack,
              stackedMarginalV_pack] using hspec.2
        · rw [Fin.forall_fin_two]
          have hspec := (Classical.choose_spec (hexC iC)).2.2
          refine ⟨?_, ?_⟩
          · simpa [Z, colTop, xd, xdC, rowCoeff_cov, dummyWeight_cov,
              stackedMarginalV_cov] using hspec.1
          · simpa [Z, colTop, xd, xdC, rowCoeff_cov, dummyWeight_cov,
              stackedMarginalV_cov] using hspec.2
      · rw [Fin.forall_fin_two]
        have hspec := (Classical.choose_spec (hexE iE)).2.2
        refine ⟨?_, ?_⟩
        · simpa [Z, colTop, xd, xdE, rowCoeff_eq, dummyWeight_eq,
            stackedMarginalV_eq] using hspec.1
        · simpa [Z, colTop, xd, xdE, rowCoeff_eq, dummyWeight_eq,
            stackedMarginalV_eq] using hspec.2
  · rintro ⟨Z, hZ0, hZcol, hZx, hZmarg⟩
    have hZ_unit : ∀ col, 0 ≤ Z 0 col ∧ Z 0 col ≤ 1 ∧ Z 1 col = 1 - Z 0 col := by
      intro col
      have hsum : Z 0 col + Z 1 col = 1 := by simpa [Fin.sum_univ_two] using hZcol col
      refine ⟨hZ0 0 col, ?_, ?_⟩
      · linarith [hZ0 1 col]
      · linarith
    have hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
      intro j
      rw [← hZx j]
      exact ⟨(hZ_unit _).1, (hZ_unit _).2.1⟩
    refine ⟨hx, fun iA ↦ ?_, fun iC ↦ ?_, fun iE ↦ ?_⟩
    · let η := Fin.castAdd mE (Fin.castAdd mC iA)
      have hm0 := hZmarg η 0
      have hm1 := hZmarg η 1
      rw [sum_plan_stackedMarginalU] at hm0 hm1
      rw [packing_iff_exists_dummy (sys.A iA) x (sys.b iA) hx
        (sys.A_nonneg iA) (sys.b_nonneg iA)]
      refine ⟨Z 0 (Fin.natAdd l η), (hZ_unit _).1, (hZ_unit _).2.1, ?_, ?_⟩
      · simpa [η, rowCoeff_pack, dummyWeight_pack, stackedMarginalV_pack, hZx] using hm0
      · have h1 : ∀ j : Fin l, Z 1 (Fin.castAdd (mA + mC + mE) j) = 1 - x j := by
          intro j
          rw [(hZ_unit _).2.2, hZx j]
        have hd1 : Z 1 (Fin.natAdd l η) = 1 - Z 0 (Fin.natAdd l η) := (hZ_unit _).2.2
        simpa [η, rowCoeff_pack, dummyWeight_pack, stackedMarginalV_pack, h1, hd1] using hm1
    · let η := Fin.castAdd mE (Fin.natAdd mA iC)
      have hm0 := hZmarg η 0
      have hm1 := hZmarg η 1
      rw [sum_plan_stackedMarginalU] at hm0 hm1
      rw [covering_iff_exists_dummy (sys.C iC) x (sys.d iC) hx
        (sys.C_nonneg iC) (hd_pos iC) (hd_le iC)]
      refine ⟨Z 0 (Fin.natAdd l η), (hZ_unit _).1, (hZ_unit _).2.1, ?_, ?_⟩
      · simpa [η, rowCoeff_cov, dummyWeight_cov, stackedMarginalV_cov, hZx] using hm0
      · have h1 : ∀ j : Fin l, Z 1 (Fin.castAdd (mA + mC + mE) j) = 1 - x j := by
          intro j
          rw [(hZ_unit _).2.2, hZx j]
        have hd1 : Z 1 (Fin.natAdd l η) = 1 - Z 0 (Fin.natAdd l η) := (hZ_unit _).2.2
        simpa [η, rowCoeff_cov, dummyWeight_cov, stackedMarginalV_cov, h1, hd1] using hm1
    · let η := Fin.natAdd (mA + mC) iE
      have hm0 := hZmarg η 0
      have hm1 := hZmarg η 1
      rw [sum_plan_stackedMarginalU] at hm0 hm1
      rw [equality_iff_exists_dummy (sys.E iE) x (sys.f iE)]
      refine ⟨Z 0 (Fin.natAdd l η), (hZ_unit _).1, (hZ_unit _).2.1, ?_, ?_⟩
      · simpa [η, rowCoeff_eq, dummyWeight_eq, stackedMarginalV_eq, hZx] using hm0
      · have h1 : ∀ j : Fin l, Z 1 (Fin.castAdd (mA + mC + mE) j) = 1 - x j := by
          intro j
          rw [(hZ_unit _).2.2, hZx j]
        have hd1 : Z 1 (Fin.natAdd l η) = 1 - Z 0 (Fin.natAdd l η) := (hZ_unit _).2.2
        simpa [η, rowCoeff_eq, dummyWeight_eq, stackedMarginalV_eq, h1, hd1] using hm1

/-- Combined nonnegativity and realizability characterization: under `0 < d`, `d ≤ ∑ C`, and
`f ≤ ∑ E`, `x` is feasible for `sys` if and only if the stacked marginals are nonnegative and
realized by a column-normalized plan `Z ∈ [0, 1]^{2 × (l + mA + mC + mE)}` extending `x`. -/
theorem isPosLinearFeasible_iff_exists_nonneg_marginalMatrix {mA mC mE l : ℕ}
    (sys : PosLinearSystem mA mC mE l) (x : Fin l → ℝ)
    (hd_pos : ∀ i, 0 < sys.d i)
    (hd_le : ∀ i, sys.d i ≤ ∑ j, sys.C i j)
    (hf_le : ∀ i, sys.f i ≤ ∑ j, sys.E i j) :
    IsPosLinearFeasible sys x ↔
      (∀ η j, 0 ≤ stackedMarginalU sys η j) ∧
        (∀ η i, 0 ≤ stackedMarginalV sys η i) ∧
        ∃ Z : Matrix (Fin 2) (Fin (l + (mA + mC + mE))) ℝ,
          (∀ i j, 0 ≤ Z i j) ∧
          (∀ j, ∑ i, Z i j = 1) ∧
          (∀ j : Fin l, Z 0 (Fin.castAdd (mA + mC + mE) j) = x j) ∧
          (∀ η i, ∑ j, Z i j * stackedMarginalU sys η j = stackedMarginalV sys η i) := by
  have hnonneg := stackedMarginal_nonneg sys hd_le hf_le
  rw [isPosLinearFeasible_iff_exists_marginalMatrix sys x hd_pos hd_le]
  exact ⟨fun h ↦ ⟨hnonneg.1, hnonneg.2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-! ### Appendix D Feasibility and Infeasibility Benchmark Systems -/

/-- Feasible four-variable positive linear packing system `x_1 + x_2 ≤ 1`, `x_3 + x_4 ≤ 1`,
`x_1 + x_3 ≤ 1`, `x_2 + x_4 ≤ 1`. -/
def appendixDFeasibleSys : PosLinearSystem 4 0 0 4 where
  A := Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![0, 1, 0, 1]]
  b := ![1, 1, 1, 1]
  C := Matrix.of fun i _ ↦ Fin.elim0 i
  d := Fin.elim0
  E := Matrix.of fun i _ ↦ Fin.elim0 i
  f := Fin.elim0
  A_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  b_nonneg := by
    intro i
    fin_cases i <;> norm_num
  C_nonneg := fun i ↦ Fin.elim0 i
  d_nonneg := fun i ↦ Fin.elim0 i
  E_nonneg := fun i ↦ Fin.elim0 i
  f_nonneg := fun i ↦ Fin.elim0 i

/-- Transportation plan matrix `Z ∈ ℝ^{2 × 5}` corresponding to `x = [1, 0, 0, 1]` for
`appendixDFeasibleSys`. -/
def appendixDPlan : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of ![![1, 0, 0, 1, 0], ![0, 1, 1, 0, 1]]

private lemma sum_fin5_packingMarginalU (a : Fin 4 → ℝ) (b : ℝ) (r : Fin 5 → ℝ) :
    ∑ j : Fin 5, r j * packingMarginalU a b j =
      r 0 * a 0 + r 1 * a 1 + r 2 * a 2 + r 3 * a 3 + r 4 * b := by
  rw [Fin.sum_univ_castSucc]
  simp only [packingMarginalU_castSucc, packingMarginalU_last]
  rw [Fin.sum_univ_four]
  simp [add_assoc]

/-- The vector `x = [1, 0, 0, 1]` is feasible for `appendixDFeasibleSys`. -/
theorem appendixD_feasible_x : IsPosLinearFeasible appendixDFeasibleSys ![1, 0, 0, 1] := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  · fin_cases j <;> norm_num
  · fin_cases i <;> simp [appendixDFeasibleSys, Fin.sum_univ_four]

/-- The matrix `appendixDPlan` has entries in `[0, 1]`, column sums equal to `1`, and matches all
four packing marginal pairs of `appendixDFeasibleSys`. -/
theorem appendixD_feasible_plan :
    (∀ i j, 0 ≤ appendixDPlan i j ∧ appendixDPlan i j ≤ 1) ∧
      (∀ j, ∑ i, appendixDPlan i j = 1) ∧
      (∀ η : Fin 4, ∀ i : Fin 2,
        ∑ j : Fin 5,
          appendixDPlan i j *
            packingMarginalU (appendixDFeasibleSys.A η) (appendixDFeasibleSys.b η) j =
          packingMarginalV (appendixDFeasibleSys.A η) (appendixDFeasibleSys.b η) i) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun η i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [appendixDPlan]
  · fin_cases j <;> simp [appendixDPlan, Fin.sum_univ_two]
  · rw [sum_fin5_packingMarginalU]
    fin_cases η <;> fin_cases i <;>
      simp [appendixDPlan, appendixDFeasibleSys, Fin.sum_univ_four]

/-- Infeasible four-variable positive linear system `x_1 + x_3 ≤ 1`, `x_2 + x_4 ≤ 1`,
`x_1 + x_2 ≥ 2`, `x_3 + x_4 ≥ 2`. -/
def appendixDInfeasibleSys : PosLinearSystem 2 2 0 4 where
  A := Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1]]
  b := ![1, 1]
  C := Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]]
  d := ![2, 2]
  E := Matrix.of fun i _ ↦ Fin.elim0 i
  f := Fin.elim0
  A_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  b_nonneg := by
    intro i
    fin_cases i <;> norm_num
  C_nonneg := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  d_nonneg := by
    intro i
    fin_cases i <;> norm_num
  E_nonneg := fun i ↦ Fin.elim0 i
  f_nonneg := fun i ↦ Fin.elim0 i

/-- The system `appendixDInfeasibleSys` has no feasible point `x : Fin 4 → ℝ`. -/
theorem appendixD_infeasible : ∀ x, ¬ IsPosLinearFeasible appendixDInfeasibleSys x := by
  rintro x ⟨_, hA, hC, _⟩
  have hA0 : x 0 + x 2 ≤ 1 := by
    simpa [appendixDInfeasibleSys, Fin.sum_univ_four] using hA 0
  have hA1 : x 1 + x 3 ≤ 1 := by
    simpa [appendixDInfeasibleSys, Fin.sum_univ_four] using hA 1
  have hC0 : 2 ≤ x 0 + x 1 := by
    simpa [appendixDInfeasibleSys, Fin.sum_univ_four] using hC 0
  have hC1 : 2 ≤ x 2 + x 3 := by
    simpa [appendixDInfeasibleSys, Fin.sum_univ_four] using hC 1
  linarith

/-! ### Appendix C Entropic Regularization Lagrangian, KKT Stationarity, and Score Bound -/

/-- Entropic regularized linear objective `-tr(Wᵀ Γ) + τ ∑_{i, j} Γ_{i, j} log Γ_{i, j}`. -/
@[expose]
noncomputable def entropicObj {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  -∑ i, ∑ j, W i j * Γ i j + τ * ∑ i, ∑ j, Γ i j * Real.log (Γ i j)

/-- Unfolding formula for `entropicObj`. -/
theorem entropicObj_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ) :
    entropicObj W τ Γ =
      -∑ i, ∑ j, W i j * Γ i j + τ * ∑ i, ∑ j, Γ i j * Real.log (Γ i j) :=
  rfl

/-- Lagrangian of the entropic regularized multi-marginal transport problem with dual multipliers
`θv` for row marginals `Γ u_η = v_η` and `θu` for column normalization `Γᵀ 1 = 1`. -/
@[expose]
noncomputable def entropicLagrangian {m n k : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ)
    (θv : Fin k → Fin m → ℝ) (θu : Fin k → Fin n → ℝ) : ℝ :=
  entropicObj W τ Γ +
    ∑ η, ((∑ i, θv η i * ((∑ j, Γ i j * U η j) - V η i)) +
      (∑ j, θu η j * ((∑ i, Γ i j) - 1)))

/-- Unfolding formula for `entropicLagrangian`. -/
theorem entropicLagrangian_def {m n k : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ)
    (θv : Fin k → Fin m → ℝ) (θu : Fin k → Fin n → ℝ) :
    entropicLagrangian W τ U V Γ θv θu =
      entropicObj W τ Γ +
        ∑ η, ((∑ i, θv η i * ((∑ j, Γ i j * U η j) - V η i)) +
          (∑ j, θu η j * ((∑ i, Γ i j) - 1))) :=
  rfl

private lemma sum_sum_ite_eq {m n : ℕ} (i₀ : Fin m) (j₀ : Fin n) (f : Fin m → Fin n → ℝ) :
    ∑ i, ∑ j, (if i = i₀ ∧ j = j₀ then f i j else 0) = f i₀ j₀ := by
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

/-- Entrywise partial derivative of `entropicLagrangian` with respect to `Γ_{i₀, j₀}` when
`0 < Γ_{i₀, j₀}`. -/
theorem hasDerivAt_entropicLagrangian {m n k : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (U : Fin k → Fin n → ℝ) (V : Fin k → Fin m → ℝ)
    (Γ : Matrix (Fin m) (Fin n) ℝ)
    (θv : Fin k → Fin m → ℝ) (θu : Fin k → Fin n → ℝ)
    (i₀ : Fin m) (j₀ : Fin n) (hΓ : 0 < Γ i₀ j₀) :
    HasDerivAt
      (fun t ↦ entropicLagrangian W τ U V
        (Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then t else Γ i j) θv θu)
      (τ * Real.log (Γ i₀ j₀) + τ - W i₀ j₀ +
        (∑ η, θv η i₀ * U η j₀) + ∑ η, θu η j₀)
      (Γ i₀ j₀) := by
  let Γ' : ℝ → Matrix (Fin m) (Fin n) ℝ :=
    fun t ↦ Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then t else Γ i j
  have h_entry : ∀ i j,
      HasDerivAt (fun t ↦ Γ' t i j) (if i = i₀ ∧ j = j₀ then 1 else 0) (Γ i₀ j₀) := by
    intro i j
    by_cases h : i = i₀ ∧ j = j₀
    · simp only [Γ', Matrix.of_apply, h]
      exact hasDerivAt_id (Γ i₀ j₀)
    · simp only [Γ', Matrix.of_apply, h, ↓reduceIte]
      exact hasDerivAt_const (Γ i₀ j₀) (Γ i j)
  have h_lin : HasDerivAt (fun t ↦ -∑ i, ∑ j, W i j * Γ' t i j) (-W i₀ j₀) (Γ i₀ j₀) := by
    have h1 : ∀ i, HasDerivAt (fun t ↦ ∑ j, W i j * Γ' t i j)
        (∑ j, if i = i₀ ∧ j = j₀ then W i j else 0) (Γ i₀ j₀) := by
      intro i
      have hi : HasDerivAt (fun t ↦ ∑ j : Fin n, W i j * Γ' t i j)
          (∑ j : Fin n, W i j * (if i = i₀ ∧ j = j₀ then 1 else 0)) (Γ i₀ j₀) :=
        HasDerivAt.fun_sum fun j _ ↦ (h_entry i j).const_mul (W i j)
      have heq : (∑ j : Fin n, W i j * (if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0)) =
          ∑ j : Fin n, if i = i₀ ∧ j = j₀ then W i j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rwa [heq] at hi
    have hsum : HasDerivAt (fun t ↦ ∑ i : Fin m, ∑ j : Fin n, W i j * Γ' t i j)
        (∑ i : Fin m, ∑ j : Fin n, if i = i₀ ∧ j = j₀ then W i j else 0) (Γ i₀ j₀) :=
      HasDerivAt.fun_sum fun i _ ↦ h1 i
    have h2 := hsum.fun_neg
    rwa [sum_sum_ite_eq i₀ j₀ W] at h2
  have h_ent : HasDerivAt (fun t ↦ τ * ∑ i, ∑ j, Γ' t i j * Real.log (Γ' t i j))
      (τ * (Real.log (Γ i₀ j₀) + 1)) (Γ i₀ j₀) := by
    have h_cell : ∀ i j,
        HasDerivAt (fun t ↦ Γ' t i j * Real.log (Γ' t i j))
          (if i = i₀ ∧ j = j₀ then Real.log (Γ i₀ j₀) + 1 else 0) (Γ i₀ j₀) := by
      intro i j
      by_cases h : i = i₀ ∧ j = j₀
      · rcases h with ⟨rfl, rfl⟩
        have hid : HasDerivAt (fun t ↦ Γ' t i j) 1 (Γ i j) := by
          simpa using h_entry i j
        have hlog : HasDerivAt (fun t ↦ Real.log (Γ' t i j)) (1 / Γ i j) (Γ i j) := by
          have hlog1 := hid.log (by simp [Γ', ne_of_gt hΓ])
          simpa [Γ'] using hlog1
        have hmul := hid.fun_mul hlog
        have hΓ'_eq : Γ' (Γ i j) i j = Γ i j := by simp [Γ']
        have hval : 1 * Real.log (Γ' (Γ i j) i j) + Γ' (Γ i j) i j * (1 / Γ i j) =
            Real.log (Γ i j) + 1 := by
          rw [hΓ'_eq, one_mul, mul_one_div, div_self (ne_of_gt hΓ)]
        rw [hval] at hmul
        simpa using hmul
      · have hconst : (fun t ↦ Γ' t i j * Real.log (Γ' t i j)) =
            fun _ ↦ Γ i j * Real.log (Γ i j) := by
          ext t
          simp [Γ', h]
        rw [hconst]
        simpa [h] using hasDerivAt_const (Γ i₀ j₀) (Γ i j * Real.log (Γ i j))
    have h1 : ∀ i, HasDerivAt (fun t ↦ ∑ j : Fin n, Γ' t i j * Real.log (Γ' t i j))
        (∑ j : Fin n, if i = i₀ ∧ j = j₀ then Real.log (Γ i₀ j₀) + 1 else 0) (Γ i₀ j₀) :=
      fun i ↦ HasDerivAt.fun_sum fun j _ ↦ h_cell i j
    have hsum : HasDerivAt (fun t ↦ ∑ i : Fin m, ∑ j : Fin n, Γ' t i j * Real.log (Γ' t i j))
        (∑ i : Fin m, ∑ j : Fin n, if i = i₀ ∧ j = j₀ then Real.log (Γ i₀ j₀) + 1 else 0)
        (Γ i₀ j₀) :=
      HasDerivAt.fun_sum fun i _ ↦ h1 i
    have h2 := hsum.const_mul τ
    rwa [sum_sum_ite_eq i₀ j₀ (fun _ _ ↦ Real.log (Γ i₀ j₀) + 1)] at h2
  have h_dual_v : HasDerivAt
      (fun t ↦ ∑ η, ∑ i, θv η i * ((∑ j, Γ' t i j * U η j) - V η i))
      (∑ η, θv η i₀ * U η j₀) (Γ i₀ j₀) := by
    refine HasDerivAt.fun_sum fun η _ ↦ ?_
    have hi : ∀ i, HasDerivAt (fun t ↦ θv η i * ((∑ j, Γ' t i j * U η j) - V η i))
        (∑ j, if i = i₀ ∧ j = j₀ then θv η i * U η j else 0) (Γ i₀ j₀) := by
      intro i
      have hj : HasDerivAt (fun t ↦ ∑ j : Fin n, Γ' t i j * U η j)
          (∑ j : Fin n, (if i = i₀ ∧ j = j₀ then 1 else 0) * U η j) (Γ i₀ j₀) :=
        HasDerivAt.fun_sum fun j _ ↦ (h_entry i j).mul_const (U η j)
      have hsub := (hj.sub_const (V η i)).const_mul (θv η i)
      have heq : θv η i * (∑ j : Fin n, (if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) * U η j) =
          ∑ j : Fin n, if i = i₀ ∧ j = j₀ then θv η i * U η j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rwa [heq] at hsub
    have hsum : HasDerivAt
        (fun t ↦ ∑ i : Fin m, θv η i * ((∑ j : Fin n, Γ' t i j * U η j) - V η i))
        (∑ i : Fin m, ∑ j : Fin n, if i = i₀ ∧ j = j₀ then θv η i * U η j else 0) (Γ i₀ j₀) :=
      HasDerivAt.fun_sum fun i _ ↦ hi i
    rwa [sum_sum_ite_eq i₀ j₀ (fun i j ↦ θv η i * U η j)] at hsum
  have h_dual_u : HasDerivAt
      (fun t ↦ ∑ η, ∑ j, θu η j * ((∑ i, Γ' t i j) - 1))
      (∑ η, θu η j₀) (Γ i₀ j₀) := by
    refine HasDerivAt.fun_sum fun η _ ↦ ?_
    have hj : ∀ j, HasDerivAt (fun t ↦ θu η j * ((∑ i, Γ' t i j) - 1))
        (∑ i, if j = j₀ ∧ i = i₀ then θu η j else 0) (Γ i₀ j₀) := by
      intro j
      have hi : HasDerivAt (fun t ↦ ∑ i : Fin m, Γ' t i j)
          (∑ i : Fin m, if i = i₀ ∧ j = j₀ then 1 else 0) (Γ i₀ j₀) :=
        HasDerivAt.fun_sum fun i _ ↦ h_entry i j
      have hsub := (hi.sub_const 1).const_mul (θu η j)
      have heq : θu η j * (∑ i : Fin m, if i = i₀ ∧ j = j₀ then (1 : ℝ) else 0) =
          ∑ i : Fin m, if j = j₀ ∧ i = i₀ then θu η j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : i = i₀ <;> by_cases h2 : j = j₀ <;> simp [h1, h2]
      rwa [heq] at hsub
    have hsum : HasDerivAt
        (fun t ↦ ∑ j : Fin n, θu η j * ((∑ i : Fin m, Γ' t i j) - 1))
        (∑ j : Fin n, ∑ i : Fin m, if j = j₀ ∧ i = i₀ then θu η j else 0) (Γ i₀ j₀) :=
      HasDerivAt.fun_sum fun j _ ↦ hj j
    rwa [sum_sum_ite_eq j₀ i₀ (fun j _ ↦ θu η j)] at hsum
  have h_tot := (h_lin.fun_add h_ent).fun_add (h_dual_v.fun_add h_dual_u)
  have h_fn : (fun t ↦ (-∑ i, ∑ j, W i j * Γ' t i j +
        τ * ∑ i, ∑ j, Γ' t i j * Real.log (Γ' t i j)) +
      ((∑ η, ∑ i, θv η i * ((∑ j, Γ' t i j * U η j) - V η i)) +
        ∑ η, ∑ j, θu η j * ((∑ i, Γ' t i j) - 1))) =
      fun t ↦ entropicLagrangian W τ U V (Γ' t) θv θu := by
    ext t
    simp only [entropicLagrangian_def, entropicObj_def, Finset.sum_add_distrib]
  have h_dval : -W i₀ j₀ + τ * (Real.log (Γ i₀ j₀) + 1) +
      ((∑ η, θv η i₀ * U η j₀) + ∑ η, θu η j₀) =
      τ * Real.log (Γ i₀ j₀) + τ - W i₀ j₀ +
        (∑ η, θv η i₀ * U η j₀) + ∑ η, θu η j₀ := by
    ring
  rw [h_fn, h_dval] at h_tot
  exact h_tot

/-- KKT stationarity equivalence: for `0 < τ` and `0 < Γ_{i₀, j₀}`, the entrywise Lagrangian
gradient vanishes if and only if `Γ_{i₀, j₀}` factors in exponential Gibbs form. -/
theorem entropicLagrangian_grad_eq_zero_iff {m n k : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (τ : ℝ)
    (U : Fin k → Fin n → ℝ) (Γ : Matrix (Fin m) (Fin n) ℝ)
    (θv : Fin k → Fin m → ℝ) (θu : Fin k → Fin n → ℝ)
    (i₀ : Fin m) (j₀ : Fin n) (hτ : 0 < τ) (hΓ : 0 < Γ i₀ j₀) :
    (τ * Real.log (Γ i₀ j₀) + τ - W i₀ j₀ +
        (∑ η, θv η i₀ * U η j₀) + ∑ η, θu η j₀ = 0) ↔
      Γ i₀ j₀ =
        Real.exp (-(1 / τ) * ∑ η, θv η i₀ * U η j₀) *
          Real.exp (W i₀ j₀ / τ) *
          Real.exp (-1 - (1 / τ) * ∑ η, θu η j₀) := by
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hexp_eq :
      Real.exp (-(1 / τ) * ∑ η, θv η i₀ * U η j₀) *
          Real.exp (W i₀ j₀ / τ) *
          Real.exp (-1 - (1 / τ) * ∑ η, θu η j₀) =
        Real.exp ((-(∑ η, θv η i₀ * U η j₀) + W i₀ j₀ - τ - ∑ η, θu η j₀) / τ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [hτ_ne]
    ring
  rw [hexp_eq]
  constructor
  · intro hgrad
    have hlog : Real.log (Γ i₀ j₀) =
        (-(∑ η, θv η i₀ * U η j₀) + W i₀ j₀ - τ - ∑ η, θu η j₀) / τ := by
      rw [eq_div_iff hτ_ne]
      linarith
    rw [← hlog, Real.exp_log hΓ]
  · intro hΓ_eq
    have hlog : Real.log (Γ i₀ j₀) =
        (-(∑ η, θv η i₀ * U η j₀) + W i₀ j₀ - τ - ∑ η, θu η j₀) / τ := by
      rw [hΓ_eq, Real.log_exp]
    have hmul : τ * Real.log (Γ i₀ j₀) =
        -(∑ η, θv η i₀ * U η j₀) + W i₀ j₀ - τ - ∑ η, θu η j₀ := by
      rw [hlog, mul_div_cancel₀ _ hτ_ne]
    linarith

/-- When all column marginals are column-independent (`U η j = c`), every positive KKT stationary
matrix factors as `Γ_{i₀, j₀} = a_{i₀} * exp(W_{i₀, j₀} / τ) * b_{j₀}` for strictly positive
scaling vectors `a` and `b`. -/
theorem entropicKKT_diagonal_of_const_col {m n k : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (τ c : ℝ)
    (U : Fin k → Fin n → ℝ) (Γ : Matrix (Fin m) (Fin n) ℝ)
    (θv : Fin k → Fin m → ℝ) (θu : Fin k → Fin n → ℝ)
    (hτ : 0 < τ) (hU : ∀ η j, U η j = c) (hΓ : ∀ i₀ j₀, 0 < Γ i₀ j₀)
    (hstat : ∀ i₀ j₀, τ * Real.log (Γ i₀ j₀) + τ - W i₀ j₀ +
      (∑ η, θv η i₀ * U η j₀) + ∑ η, θu η j₀ = 0) :
    ∃ (a : Fin m → ℝ) (b : Fin n → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
      ∀ i₀ j₀, Γ i₀ j₀ = a i₀ * Real.exp (W i₀ j₀ / τ) * b j₀ := by
  refine ⟨fun i₀ ↦ Real.exp (-(1 / τ) * ∑ η, θv η i₀ * c),
    fun j₀ ↦ Real.exp (-1 - (1 / τ) * ∑ η, θu η j₀),
    fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _, fun i₀ j₀ ↦ ?_⟩
  have h1 := (entropicLagrangian_grad_eq_zero_iff W τ U Γ θv θu i₀ j₀ hτ (hΓ i₀ j₀)).mp
    (hstat i₀ j₀)
  have hsum : ∑ η, θv η i₀ * U η j₀ = ∑ η, θv η i₀ * c :=
    Finset.sum_congr rfl fun η _ ↦ by rw [hU η j₀]
  simpa [hsum] using h1

/-- Temperature-scaled logarithmic score-range bound: for `0 < m`, `0 < τ`, and positive score
bounds `0 < sMin` and `0 < sMax` satisfying `exp(wMin / τ) ≤ sMin` and `sMax ≤ exp(wMax / τ)`,
`log(m / (sMin / sMax)) ≤ log m + (wMax - wMin) / τ`. -/
theorem log_exp_score_range_le {m : ℕ} (hm : 0 < m)
    (τ wMin wMax sMin sMax : ℝ)
    (hτ : 0 < τ) (hsMin : 0 < sMin) (hsMax : 0 < sMax)
    (hsMax_le : sMax ≤ Real.exp (wMax / τ))
    (hsMin_ge : Real.exp (wMin / τ) ≤ sMin) :
    Real.log ((m : ℝ) / (sMin / sMax)) ≤ Real.log m + (wMax - wMin) / τ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hexp_min_pos : 0 < Real.exp (wMin / τ) := Real.exp_pos _
  have hratio_ge : Real.exp (-(wMax - wMin) / τ) ≤ sMin / sMax := by
    have h1 : Real.exp (wMin / τ) / Real.exp (wMax / τ) ≤ Real.exp (wMin / τ) / sMax :=
      div_le_div_of_nonneg_left (le_of_lt hexp_min_pos) hsMax hsMax_le
    have h2 : Real.exp (wMin / τ) / sMax ≤ sMin / sMax :=
      div_le_div_of_nonneg_right hsMin_ge (le_of_lt hsMax)
    have h3 : Real.exp (wMin / τ) / Real.exp (wMax / τ) = Real.exp (-(wMax - wMin) / τ) := by
      rw [← Real.exp_sub]
      congr 1
      field_simp [hτ_ne]
      ring
    linarith
  have hdiv_pos : 0 < (m : ℝ) / (sMin / sMax) := div_pos hm_pos (div_pos hsMin hsMax)
  have hdiv_le : (m : ℝ) / (sMin / sMax) ≤ (m : ℝ) * Real.exp ((wMax - wMin) / τ) := by
    calc
      (m : ℝ) / (sMin / sMax)
          ≤ (m : ℝ) / Real.exp (-(wMax - wMin) / τ) :=
            div_le_div_of_nonneg_left (le_of_lt hm_pos) (Real.exp_pos _) hratio_ge
      _ = (m : ℝ) * Real.exp ((wMax - wMin) / τ) := by
            rw [div_eq_mul_inv, ← Real.exp_neg]
            congr 2
            ring
  calc
    Real.log ((m : ℝ) / (sMin / sMax))
        ≤ Real.log ((m : ℝ) * Real.exp ((wMax - wMin) / τ)) :=
          Real.log_le_log hdiv_pos hdiv_le
    _ = Real.log m + Real.log (Real.exp ((wMax - wMin) / τ)) :=
          Real.log_mul (ne_of_gt hm_pos) (ne_of_gt (Real.exp_pos _))
    _ = Real.log m + (wMax - wMin) / τ := by
          rw [Real.log_exp]

/-- Specialization of `log_exp_score_range_le` to an `m × n` score matrix `S = exp(W / τ)`
whose minimum `sMin` and maximum `sMax` are attained at matrix entries and `wMin ≤ W i j ≤ wMax`. -/
theorem log_exp_score_range_le_of_matrix {m n : ℕ} (hm : 0 < m)
    (W S : Matrix (Fin m) (Fin n) ℝ) (τ wMin wMax sMin sMax : ℝ)
    (hτ : 0 < τ) (hW : ∀ i j, wMin ≤ W i j ∧ W i j ≤ wMax)
    (hS : S = W.map fun w ↦ Real.exp (w / τ))
    (hsMin_mem : ∃ i j, S i j = sMin)
    (hsMax_mem : ∃ i j, S i j = sMax) :
    Real.log ((m : ℝ) / (sMin / sMax)) ≤ Real.log m + (wMax - wMin) / τ := by
  rcases hsMin_mem with ⟨i₀, j₀, hmin⟩
  rcases hsMax_mem with ⟨i₁, j₁, hmax⟩
  have hS_apply : ∀ i j, S i j = Real.exp (W i j / τ) := by
    intro i j
    rw [hS, Matrix.map_apply]
  have hsMin_pos : 0 < sMin := by
    rw [← hmin, hS_apply]
    exact Real.exp_pos _
  have hsMax_pos : 0 < sMax := by
    rw [← hmax, hS_apply]
    exact Real.exp_pos _
  have hsMin_ge : Real.exp (wMin / τ) ≤ sMin := by
    rw [← hmin, hS_apply]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hW i₀ j₀).1 (le_of_lt hτ))
  have hsMax_le : sMax ≤ Real.exp (wMax / τ) := by
    rw [← hmax, hS_apply]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hW i₁ j₁).2 (le_of_lt hτ))
  exact log_exp_score_range_le hm τ wMin wMax sMin sMax hτ hsMin_pos hsMax_pos hsMax_le hsMin_ge

end Papers.arxiv_2407_13917
