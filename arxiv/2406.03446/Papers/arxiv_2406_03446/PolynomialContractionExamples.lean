module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Cristina Maria Pacurar,
   Bessem Samet, "Fixed point results for contractions of polynomial type", arXiv:2406.03446,
   https://arxiv.org/abs/2406.03446, DOI: https://doi.org/10.1515/dema-2025-0098. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03446.PolynomialContraction
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Polynomial Contraction Separating Examples and Non-Vacuity Witnesses

Formalization of Examples `\label{ex2.7}` (Example 2.6) and `\label{ex2.10}` (Example 2.10) together
with concrete intended-domain joint non-vacuity witnesses (`nonvacuity_*`) for every theorem,
proposition, and corollary of Sections 1 and 2 of Mohamed Jleli, Cristina Maria Păcurar, and Bessem
Samet, *Fixed point results for contractions of polynomial type*, `arXiv:2406.03446`
(`main.tex`), proved under standard Lean axioms. All declarations in
this module live in `namespace Papers.«arxiv-2406.03446»`.

## Main declarations

- `fourPointPolyMap`, `fourPointPolyCoeff`, `fourPointPolyDiscrepancy`,
  `isPolynomialContractionWith_fourPointPolyMap`, `not_contractingWith_fourPointPolyMap`,
  `not_triangle_fourPointPolyDiscrepancy`, `nonvacuity_polynomialContraction_continuous`:
  four-point `DiscreteMetric` witness separating polynomial contractions from Banach contractions
  and refuting triangle subadditivity for $d + a_0$ (`\label{ex2.7}`, Example 2.6 & Theorem 2.2).
- `iccQuarterStepMap`, `iccQuarterPolyCoeff`, `isPolynomialContractionWith_iccQuarterStepMap`,
  `isPicardOperator_iccQuarterStepMap`, `not_continuous_iccQuarterStepMap`,
  `nonvacuity_polynomialContraction_isPicardContinuous`: discontinuous Picard-continuous polynomial
  contraction on $[0, 1]$ (`\label{ex2.10}`, Example 2.10 & Theorem 2.9).
- `nonvacuity_isStrictAlmostContraction`, `nonvacuity_isKannanContraction`,
  `nonvacuity_polynomialContraction_zero_of_bdd`, `nonvacuity_constPolynomialContraction`:
  concrete intended-domain joint non-vacuity witnesses on $[0, 1]$ for Theorem 1.2, Kannan's
  theorem, Proposition 2.3 / Corollary 2.4, and Corollary 2.5.

## Source correspondence

- Source file: `main.tex` (Sections 1–2 examples & non-vacuity)
- `\label{T1.2}` & Section 1 Kannan recall (`lines 97–119`):
  `nonvacuity_isStrictAlmostContraction`, `nonvacuity_isKannanContraction`
- `\label{ex2.7}` (Example 2.6, `lines 323–389`, Table `\label{Tb}`): `fourPointPolyMap`,
  `fourPointPolyMap_def`, `fourPointPolyMap_apply`, `fourPointPolyBaseCoeff`,
  `fourPointPolyBaseCoeff_def`, `fourPointPolyBaseCoeff_apply`, `fourPointPolyCoeff`,
  `fourPointPolyCoeff_def`, `fourPointPolyCoeff_zero`, `fourPointPolyCoeff_one`,
  `fourPointPolyDiscrepancy`, `fourPointPolyDiscrepancy_def`, `fourPointPolyDiscrepancy_apply`,
  `fourPointPolyDiscrepancy_apply_le`, `isPolynomialContractionWith_fourPointPolyMap`,
  `continuous_fourPointPolyMap`, `isPicardOperator_fourPointPolyMap`,
  `fixedPoints_fourPointPolyMap`, `not_contractingWith_fourPointPolyMap`,
  `fourPointPolyDiscrepancy_lt_add`, `not_triangle_fourPointPolyDiscrepancy`,
  `exists_polynomialContraction_continuous_not_contractingWith`,
  `nonvacuity_polynomialContraction_continuous`
- `\label{PR2.3}`, `\label{CR2.4}`, `\label{CR2.5}` (`lines 245–312`):
  `iccBddQuarterMap`, `iccBddPolyCoeff`, `nonvacuity_polynomialContraction_zero_of_bdd`,
  `nonvacuity_constPolynomialContraction`
- `\label{ex2.10}` (Example 2.10, `lines 463–523`): `iccQuarterStepMap`, `iccQuarterStepMap_def`,
  `coe_iccQuarterStepMap_apply`, `iccQuarterPolyBaseCoeff`, `iccQuarterPolyBaseCoeff_def`,
  `iccQuarterPolyBaseCoeff_apply`, `iccQuarterPolyCoeff`, `iccQuarterPolyCoeff_def`,
  `iccQuarterPolyCoeff_zero`, `iccQuarterPolyCoeff_one`,
  `isPicardContinuous_iccQuarterStepMap`, `not_continuous_iccQuarterStepMap`,
  `isPolynomialContractionWith_iccQuarterStepMap`, `isPicardOperator_iccQuarterStepMap`,
  `fixedPoints_iccQuarterStepMap`,
  `exists_polynomialContraction_isPicardContinuous_not_continuous_icc`,
  `nonvacuity_polynomialContraction_isPicardContinuous`
-/

public section

namespace Papers.arxiv_2406_03446

open Filter Function Metric Set
open scoped Topology NNReal

section FourPointDiscreteWitness

/-- Self-mapping on the four-point unit discrete metric space `DiscreteMetric (Fin 4)` sending
$0 \mapsto 0$, $1 \mapsto 2$, $2 \mapsto 3$, and $3 \mapsto 0$ (`\label{ex2.7}`, Example 2.6). -/
def fourPointPolyMap (x : DiscreteMetric (Fin 4)) : DiscreteMetric (Fin 4) :=
  DiscreteMetric.ofVal (match x.val with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 0)

/-- Explicit definition of `fourPointPolyMap`. -/
lemma fourPointPolyMap_def :
    fourPointPolyMap = fun x : DiscreteMetric (Fin 4) ↦
      DiscreteMetric.ofVal (match x.val with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 0) := by rfl

/-- Evaluation formula for `fourPointPolyMap`. -/
@[simp, grind =] lemma fourPointPolyMap_apply (x : DiscreteMetric (Fin 4)) :
    fourPointPolyMap x =
      DiscreteMetric.ofVal (match x.val with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 0) := by rfl

/-- Symmetric nonnegative zeroth-order coefficient $a_0$ on `DiscreteMetric (Fin 4)` vanishing on
the diagonal and taking values $a_0(0, 1) = a_0(1, 2) = 3$, $a_0(0, 2) = a_0(2, 3) = 2$,
$a_0(0, 3) = 1$, and $a_0(1, 3) = 6$. -/
def fourPointPolyBaseCoeff (x y : DiscreteMetric (Fin 4)) : ℝ :=
  match x.val, y.val with
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 3 | 0, 2 | 2, 0 | 2, 3 | 3, 2 => 2
  | 0, 3 | 3, 0 => 1 | 1, 3 | 3, 1 => 6 | _, _ => 0

/-- Explicit definition of `fourPointPolyBaseCoeff`. -/
lemma fourPointPolyBaseCoeff_def :
    fourPointPolyBaseCoeff = fun x y : DiscreteMetric (Fin 4) ↦
      match x.val, y.val with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 3 | 0, 2 | 2, 0 | 2, 3 | 3, 2 => 2
      | 0, 3 | 3, 0 => 1 | 1, 3 | 3, 1 => 6 | _, _ => 0 := by rfl

/-- Evaluation formula for `fourPointPolyBaseCoeff`. -/
@[simp, grind =] lemma fourPointPolyBaseCoeff_apply (x y : DiscreteMetric (Fin 4)) :
    fourPointPolyBaseCoeff x y =
      match x.val, y.val with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 3 | 0, 2 | 2, 0 | 2, 3 | 3, 2 => 2
      | 0, 3 | 3, 0 => 1 | 1, 3 | 3, 1 => 6 | _, _ => 0 := by rfl

/-- Degree-$1$ polynomial coefficient family `(fourPointPolyBaseCoeff, 1)` on
`DiscreteMetric (Fin 4)`. -/
def fourPointPolyCoeff : Fin 2 → DiscreteMetric (Fin 4) → DiscreteMetric (Fin 4) → ℝ :=
  Fin.cases fourPointPolyBaseCoeff (fun _ _ _ ↦ 1)

/-- Explicit definition of `fourPointPolyCoeff`. -/
lemma fourPointPolyCoeff_def :
    fourPointPolyCoeff = Fin.cases fourPointPolyBaseCoeff (fun _ _ _ ↦ (1 : ℝ)) := by rfl

/-- Evaluation of `fourPointPolyCoeff` at degree $0$. -/
@[simp, grind =] lemma fourPointPolyCoeff_zero (x y : DiscreteMetric (Fin 4)) :
    fourPointPolyCoeff 0 x y = fourPointPolyBaseCoeff x y := by rfl

/-- Evaluation of `fourPointPolyCoeff` at degree $1$. -/
@[simp, grind =] lemma fourPointPolyCoeff_one (x y : DiscreteMetric (Fin 4)) :
    fourPointPolyCoeff 1 x y = 1 := by rfl

/-- Auxiliary discrepancy $\mathcal{D}(x, y) = d(x, y) + a_0(x, y)$ on `DiscreteMetric (Fin 4)`. -/
noncomputable def fourPointPolyDiscrepancy (x y : DiscreteMetric (Fin 4)) : ℝ :=
  dist x y + fourPointPolyBaseCoeff x y

/-- Explicit definition of `fourPointPolyDiscrepancy`. -/
lemma fourPointPolyDiscrepancy_def :
    fourPointPolyDiscrepancy = fun x y : DiscreteMetric (Fin 4) ↦
      dist x y + fourPointPolyBaseCoeff x y := by rfl

/-- Evaluation formula for `fourPointPolyDiscrepancy`. -/
@[simp, grind =] lemma fourPointPolyDiscrepancy_apply (x y : DiscreteMetric (Fin 4)) :
    fourPointPolyDiscrepancy x y = dist x y + fourPointPolyBaseCoeff x y := by rfl

/-- The discrepancy $\mathcal{D}(x, y) = d(x, y) + a_0(x, y)$ contracts strictly by $3 / 4$ under
`fourPointPolyMap` (Table `\label{Tb}`). -/
theorem fourPointPolyDiscrepancy_apply_le (x y : DiscreteMetric (Fin 4)) :
    fourPointPolyDiscrepancy (fourPointPolyMap x) (fourPointPolyMap y) ≤
      (3 / 4 : ℝ) * fourPointPolyDiscrepancy x y := by
  rcases x with ⟨i⟩; rcases y with ⟨j⟩
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `fourPointPolyMap` is a degree-$1$ polynomial contraction with $\lambda = 3 / 4$ and
coefficients `fourPointPolyCoeff` (`\eqref{claim1}`). -/
theorem isPolynomialContractionWith_fourPointPolyMap :
    IsPolynomialContractionWith 1 (3 / 4) fourPointPolyCoeff fourPointPolyMap := by
  rw [isPolynomialContractionWith_iff]
  refine ⟨le_rfl, by norm_num, by norm_num, ?_, fun x y ↦ ?_⟩
  · intro i x y
    refine Fin.cases ?_ (fun _ ↦ zero_le_one) i
    rcases x with ⟨u⟩; rcases y with ⟨v⟩
    fin_cases u <;> fin_cases v <;>
      norm_num [fourPointPolyCoeff_zero, fourPointPolyBaseCoeff_apply]
  · have hdisc := fourPointPolyDiscrepancy_apply_le x y
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
      fourPointPolyCoeff_zero, fourPointPolyCoeff_one, one_mul]
    simp only [fourPointPolyDiscrepancy_apply] at hdisc
    linarith

/-- `fourPointPolyMap` is continuous on `DiscreteMetric (Fin 4)`. -/
theorem continuous_fourPointPolyMap : Continuous fourPointPolyMap :=
  DiscreteMetric.continuous fourPointPolyMap

/-- `fourPointPolyMap` is a Picard operator on `DiscreteMetric (Fin 4)`. -/
theorem isPicardOperator_fourPointPolyMap : IsPicardOperator fourPointPolyMap :=
  isPolynomialContractionWith_fourPointPolyMap.isPicardOperator_of_continuous
    continuous_fourPointPolyMap ⟨1, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- The unique fixed point of `fourPointPolyMap` is `DiscreteMetric.ofVal 0`. -/
theorem fixedPoints_fourPointPolyMap :
    fixedPoints fourPointPolyMap = {DiscreteMetric.ofVal 0} := by
  have hfix : IsFixedPt fourPointPolyMap (DiscreteMetric.ofVal 0) := by simp [IsFixedPt]
  rw [isPicardOperator_fourPointPolyMap.fixedPoints_eq_singleton,
    isPicardOperator_fourPointPolyMap.eq_fixedPoint_of_isFixedPt hfix]

/-- `fourPointPolyMap` is not a Banach contraction (`ContractingWith K`) for any constant
$K \in \mathbb{R}_{\ge 0}$, since $d(T(0), T(1)) = d(0, 2) = 1 = d(0, 1)$. -/
theorem not_contractingWith_fourPointPolyMap (K : ℝ≥0) :
    ¬ ContractingWith K fourPointPolyMap := by
  intro hK
  have hle := hK.dist_le_mul (DiscreteMetric.ofVal 0) (DiscreteMetric.ofVal 1)
  exact not_le_of_gt hK.1 (by simpa using hle)

/-- Explicit violation of the triangle inequality for `fourPointPolyDiscrepancy`:
$\mathcal{D}(1, 0) + \mathcal{D}(0, 3) = 6 < 7 = \mathcal{D}(1, 3)$. -/
theorem fourPointPolyDiscrepancy_lt_add :
    fourPointPolyDiscrepancy (DiscreteMetric.ofVal 1) (DiscreteMetric.ofVal 0) +
      fourPointPolyDiscrepancy (DiscreteMetric.ofVal 0) (DiscreteMetric.ofVal 3) <
      fourPointPolyDiscrepancy (DiscreteMetric.ofVal 1) (DiscreteMetric.ofVal 3) := by
  simp; norm_num

/-- The auxiliary discrepancy $\mathcal{D}(x, y) = d(x, y) + a_0(x, y)$ fails the triangle
inequality on `DiscreteMetric (Fin 4)` and is therefore not a metric. -/
theorem not_triangle_fourPointPolyDiscrepancy :
    ¬ ∀ x y z : DiscreteMetric (Fin 4),
      fourPointPolyDiscrepancy x z ≤
        fourPointPolyDiscrepancy x y + fourPointPolyDiscrepancy y z := fun htri ↦ by
  linarith [htri (DiscreteMetric.ofVal 1) (DiscreteMetric.ofVal 0) (DiscreteMetric.ofVal 3),
    fourPointPolyDiscrepancy_lt_add]

/-- Joint non-vacuity and Banach-separation witness on `DiscreteMetric (Fin 4)`: all hypotheses of
Theorem 2.2 (`\label{T2.2}`) hold simultaneously for a map that fails `ContractingWith K` for every
$K \ge 0$. -/
theorem exists_polynomialContraction_continuous_not_contractingWith :
    ∃ (k : ℕ) (lam : ℝ)
      (a : Fin (k + 1) → DiscreteMetric (Fin 4) → DiscreteMetric (Fin 4) → ℝ)
      (T : DiscreteMetric (Fin 4) → DiscreteMetric (Fin 4)),
      IsPolynomialContractionWith k lam a T ∧ Continuous T ∧
      (∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
      IsPicardOperator T ∧ ∀ K : ℝ≥0, ¬ ContractingWith K T :=
  ⟨1, 3 / 4, fourPointPolyCoeff, fourPointPolyMap, isPolynomialContractionWith_fourPointPolyMap,
    continuous_fourPointPolyMap, ⟨1, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩,
    isPicardOperator_fourPointPolyMap, not_contractingWith_fourPointPolyMap⟩

/-- Joint non-vacuity witness for Theorem 2.2 (`\label{T2.2}`): `fourPointPolyMap` on
`DiscreteMetric (Fin 4)` satisfies all hypotheses of `isPicardOperator_of_continuous` while failing
to be a Banach contraction. -/
theorem nonvacuity_polynomialContraction_continuous :
    ∃ (k : ℕ) (lam : ℝ)
      (a : Fin (k + 1) → DiscreteMetric (Fin 4) → DiscreteMetric (Fin 4) → ℝ)
      (T : DiscreteMetric (Fin 4) → DiscreteMetric (Fin 4)),
      IsPolynomialContractionWith k lam a T ∧ Continuous T ∧
      (∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
      IsPicardOperator T ∧ (∃! z, IsFixedPt T z) ∧ ∀ K : ℝ≥0, ¬ ContractingWith K T :=
  ⟨1, 3 / 4, fourPointPolyCoeff, fourPointPolyMap, isPolynomialContractionWith_fourPointPolyMap,
    continuous_fourPointPolyMap, ⟨1, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩,
    isPicardOperator_fourPointPolyMap, isPicardOperator_fourPointPolyMap.existsUnique_fixedPt,
    not_contractingWith_fourPointPolyMap⟩

end FourPointDiscreteWitness

section IntervalQuarterWitness

/-- Right-endpoint step mapping on $[0, 1]$ defined by $T(x) = 1 / 4$ for $0 \le x < 1$ and
$T(1) = 0$ (`\label{ex2.10}`, Example 2.10). -/
noncomputable def iccQuarterStepMap : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
  iccRightEndpointStepMap ⟨1 / 4, by norm_num⟩ ⟨0, by norm_num⟩

/-- Explicit definition of `iccQuarterStepMap`. -/
lemma iccQuarterStepMap_def :
    iccQuarterStepMap = iccRightEndpointStepMap ⟨1 / 4, by norm_num⟩ ⟨0, by norm_num⟩ := by rfl

/-- Underlying real evaluation of `iccQuarterStepMap x`. -/
@[simp, grind =] lemma coe_iccQuarterStepMap_apply (x : Set.Icc (0 : ℝ) 1) :
    (iccQuarterStepMap x : ℝ) = if (x : ℝ) < 1 then 1 / 4 else 0 := by
  rw [iccQuarterStepMap_def, iccRightEndpointStepMap_apply]
  split_ifs <;> rfl

/-- Symmetric nonnegative zeroth-order coefficient
$a_0(x, y) = \frac{5}{6}(x|x - \frac{1}{4}| + y|y - \frac{1}{4}|)$ on $[0, 1]$. -/
noncomputable def iccQuarterPolyBaseCoeff (x y : Set.Icc (0 : ℝ) 1) : ℝ :=
  (5 / 6 : ℝ) * ((x : ℝ) * |(x : ℝ) - 1 / 4| + (y : ℝ) * |(y : ℝ) - 1 / 4|)

/-- Explicit definition of `iccQuarterPolyBaseCoeff`. -/
lemma iccQuarterPolyBaseCoeff_def :
    iccQuarterPolyBaseCoeff = fun x y : Set.Icc (0 : ℝ) 1 ↦
      (5 / 6 : ℝ) * ((x : ℝ) * |(x : ℝ) - 1 / 4| + (y : ℝ) * |(y : ℝ) - 1 / 4|) := by rfl

/-- Evaluation formula for `iccQuarterPolyBaseCoeff`. -/
@[simp, grind =] lemma iccQuarterPolyBaseCoeff_apply (x y : Set.Icc (0 : ℝ) 1) :
    iccQuarterPolyBaseCoeff x y =
      (5 / 6 : ℝ) * ((x : ℝ) * |(x : ℝ) - 1 / 4| + (y : ℝ) * |(y : ℝ) - 1 / 4|) := by rfl

/-- Degree-$1$ polynomial coefficient family `(iccQuarterPolyBaseCoeff, 1)` on $[0, 1]$. -/
noncomputable def iccQuarterPolyCoeff : Fin 2 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ :=
  Fin.cases iccQuarterPolyBaseCoeff (fun _ _ _ ↦ 1)

/-- Explicit definition of `iccQuarterPolyCoeff`. -/
lemma iccQuarterPolyCoeff_def :
    iccQuarterPolyCoeff = Fin.cases iccQuarterPolyBaseCoeff (fun _ _ _ ↦ (1 : ℝ)) := by rfl

/-- Evaluation of `iccQuarterPolyCoeff` at degree $0$. -/
@[simp, grind =] lemma iccQuarterPolyCoeff_zero (x y : Set.Icc (0 : ℝ) 1) :
    iccQuarterPolyCoeff 0 x y = iccQuarterPolyBaseCoeff x y := by rfl

/-- Evaluation of `iccQuarterPolyCoeff` at degree $1$. -/
@[simp, grind =] lemma iccQuarterPolyCoeff_one (x y : Set.Icc (0 : ℝ) 1) :
    iccQuarterPolyCoeff 1 x y = 1 := by rfl

/-- `iccQuarterStepMap` is Picard-continuous on $[0, 1]$. -/
theorem isPicardContinuous_iccQuarterStepMap : IsPicardContinuous iccQuarterStepMap := by
  rw [iccQuarterStepMap_def]
  exact isPicardContinuous_iccRightEndpointStepMap (by norm_num)

/-- `iccQuarterStepMap` is not continuous on $[0, 1]$. -/
theorem not_continuous_iccQuarterStepMap : ¬ Continuous iccQuarterStepMap := by
  rw [iccQuarterStepMap_def]
  refine not_continuous_iccRightEndpointStepMap zero_lt_one fun h ↦ ?_
  have hval : (1 / 4 : ℝ) = 0 := congrArg Subtype.val h
  norm_num at hval

private lemma iccQuarterPolyBaseCoeff_nonneg (x y : Set.Icc (0 : ℝ) 1) :
    0 ≤ iccQuarterPolyBaseCoeff x y := by
  rw [iccQuarterPolyBaseCoeff_apply]
  have hx : 0 ≤ (x : ℝ) := x.2.1
  have hy : 0 ≤ (y : ℝ) := y.2.1
  positivity

private lemma iccQuarterStepMap_bound_of_le {x y : Set.Icc (0 : ℝ) 1}
    (hxy : (x : ℝ) ≤ (y : ℝ)) :
    iccQuarterPolyBaseCoeff (iccQuarterStepMap x) (iccQuarterStepMap y) +
      dist (iccQuarterStepMap x) (iccQuarterStepMap y) ≤
      (1 / 2 : ℝ) * (iccQuarterPolyBaseCoeff x y + dist x y) := by
  have hrhs_nonneg : 0 ≤ (1 / 2 : ℝ) * (iccQuarterPolyBaseCoeff x y + dist x y) :=
    mul_nonneg (by norm_num) (add_nonneg (iccQuarterPolyBaseCoeff_nonneg x y) dist_nonneg)
  have hdiag : ∀ {z : Set.Icc (0 : ℝ) 1}, ((z : ℝ) = 1 / 4 ∨ (z : ℝ) = 0) →
      iccQuarterPolyBaseCoeff z z + dist z z = 0 := by
    rintro z (hz | hz) <;> rw [iccQuarterPolyBaseCoeff_apply, dist_self, hz] <;> norm_num
  rcases lt_or_eq_of_le y.2.2 with hy_lt | hy_eq
  · have heq : iccQuarterStepMap x = iccQuarterStepMap y := Subtype.ext <| by
      rw [coe_iccQuarterStepMap_apply, coe_iccQuarterStepMap_apply,
        ite_eq_left (lt_of_le_of_lt hxy hy_lt), ite_eq_left hy_lt]
    rw [heq, hdiag (.inl (by rw [coe_iccQuarterStepMap_apply, ite_eq_left hy_lt]))]
    exact hrhs_nonneg
  · rcases lt_or_eq_of_le x.2.2 with hx_lt | hx_eq
    · have hlhs :
          iccQuarterPolyBaseCoeff (iccQuarterStepMap x) (iccQuarterStepMap y) +
            dist (iccQuarterStepMap x) (iccQuarterStepMap y) = 1 / 4 := by
        rw [iccQuarterPolyBaseCoeff_apply, Subtype.dist_eq, Real.dist_eq,
          coe_iccQuarterStepMap_apply, coe_iccQuarterStepMap_apply,
          ite_eq_left hx_lt, ite_eq_right (by linarith)]
        norm_num
      have hx_term : 0 ≤ (x : ℝ) * |(x : ℝ) - 1 / 4| := mul_nonneg x.2.1 (abs_nonneg _)
      have hd_nonneg : 0 ≤ dist x y := dist_nonneg
      rw [hlhs, iccQuarterPolyBaseCoeff_apply, hy_eq]
      have hy_term : (1 : ℝ) * |(1 : ℝ) - 1 / 4| = 3 / 4 := by norm_num
      linarith
    · have heq : iccQuarterStepMap x = iccQuarterStepMap y :=
        congrArg iccQuarterStepMap (Subtype.ext (hx_eq.trans hy_eq.symm))
      rw [heq, hdiag (.inr (by rw [coe_iccQuarterStepMap_apply, ite_eq_right (by linarith)]))]
      exact hrhs_nonneg

private lemma iccQuarterPolyBaseCoeff_comm (x y : Set.Icc (0 : ℝ) 1) :
    iccQuarterPolyBaseCoeff y x = iccQuarterPolyBaseCoeff x y := by
  simp only [iccQuarterPolyBaseCoeff_apply]; ring

/-- `iccQuarterStepMap` is a degree-$1$ polynomial contraction on $[0, 1]$ with $\lambda = 1 / 2$
and coefficients `iccQuarterPolyCoeff` (`\eqref{claim2}`). -/
theorem isPolynomialContractionWith_iccQuarterStepMap :
    IsPolynomialContractionWith 1 (1 / 2) iccQuarterPolyCoeff iccQuarterStepMap := by
  rw [isPolynomialContractionWith_iff]
  refine ⟨le_rfl, by norm_num, by norm_num,
    fun i x y ↦ Fin.cases (iccQuarterPolyBaseCoeff_nonneg x y) (fun _ ↦ zero_le_one) i,
    fun x y ↦ ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one,
    iccQuarterPolyCoeff_zero, iccQuarterPolyCoeff_one, one_mul]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · exact iccQuarterStepMap_bound_of_le hxy
  · have hsymm := iccQuarterStepMap_bound_of_le hyx
    rwa [iccQuarterPolyBaseCoeff_comm (iccQuarterStepMap x), dist_comm (iccQuarterStepMap y),
      iccQuarterPolyBaseCoeff_comm x, dist_comm y] at hsymm

/-- `iccQuarterStepMap` is a Picard operator on $[0, 1]$, obtained from Theorem 2.9
(`\label{T2.10}`) despite being discontinuous. -/
theorem isPicardOperator_iccQuarterStepMap : IsPicardOperator iccQuarterStepMap :=
  isPolynomialContractionWith_iccQuarterStepMap.isPicardOperator_of_isPicardContinuous
    isPicardContinuous_iccQuarterStepMap ⟨1, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- The unique fixed point of `iccQuarterStepMap` on $[0, 1]$ is $1 / 4$. -/
theorem fixedPoints_iccQuarterStepMap :
    fixedPoints iccQuarterStepMap = {⟨1 / 4, by norm_num⟩} := by
  have hfix : IsFixedPt iccQuarterStepMap ⟨1 / 4, by norm_num⟩ := by
    apply Subtype.ext; rw [coe_iccQuarterStepMap_apply]; norm_num
  rw [isPicardOperator_iccQuarterStepMap.fixedPoints_eq_singleton,
    ← isPicardOperator_iccQuarterStepMap.eq_fixedPoint_of_isFixedPt hfix]

/-- Joint intended-domain non-vacuity and strict-generalization witness on $[0, 1]$:
`iccQuarterStepMap` simultaneously satisfies `IsPolynomialContractionWith`, `IsPicardContinuous`,
the uniform positive lower-bound hypothesis, and `IsPicardOperator`, while failing `Continuous`. -/
theorem exists_polynomialContraction_isPicardContinuous_not_continuous_icc :
    ∃ (k : ℕ) (lam : ℝ) (a : Fin (k + 1) → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      IsPolynomialContractionWith k lam a T ∧ IsPicardContinuous T ∧
      (∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
      IsPicardOperator T ∧ ¬ Continuous T :=
  ⟨1, 1 / 2, iccQuarterPolyCoeff, iccQuarterStepMap,
    isPolynomialContractionWith_iccQuarterStepMap, isPicardContinuous_iccQuarterStepMap,
    ⟨1, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩,
    isPicardOperator_iccQuarterStepMap, not_continuous_iccQuarterStepMap⟩

/-- Joint intended-domain non-vacuity witness for Theorem 2.9 (`\label{T2.10}`) on $[0, 1]$. -/
theorem nonvacuity_polynomialContraction_isPicardContinuous :
    ∃ (k : ℕ) (lam : ℝ) (a : Fin (k + 1) → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      IsPolynomialContractionWith k lam a T ∧ IsPicardContinuous T ∧ ¬ Continuous T ∧
      (∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
      IsPicardOperator T ∧ ∃! z, IsFixedPt T z :=
  ⟨1, 1 / 2, iccQuarterPolyCoeff, iccQuarterStepMap,
    isPolynomialContractionWith_iccQuarterStepMap, isPicardContinuous_iccQuarterStepMap,
    not_continuous_iccQuarterStepMap, ⟨1, le_rfl, 1, zero_lt_one, fun _ _ ↦ by simp⟩,
    isPicardOperator_iccQuarterStepMap, isPicardOperator_iccQuarterStepMap.existsUnique_fixedPt⟩

end IntervalQuarterWitness

section AdditionalSection1And2Nonvacuity

/-- Joint intended-domain non-vacuity witness for Theorem 1.2 (`\label{T1.2}`) and the multiple
fixed-point remark (`main.tex`, lines 112–119) on $[0, 1]$. -/
theorem nonvacuity_isStrictAlmostContraction :
    ∃ T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      IsStrictAlmostContraction T ∧ IsWeaklyPicardOperator T ∧ ¬ IsPicardOperator T := by
  refine ⟨id, isStrictAlmostContraction_iff.mpr
    ⟨1 / 2, 1, by norm_num, by norm_num, by norm_num, fun x y ↦ ?_⟩, ?_, ?_⟩
  · simp only [id_eq, dist_comm y x]; linarith [dist_nonneg (x := x) (y := y)]
  · exact IsWeaklyPicardOperator.of_forall_tendsto fun z₀ ↦
      ⟨z₀, isFixedPt_id z₀, by simp⟩
  · intro hP
    have h0 : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = hP.fixedPoint :=
      hP.eq_fixedPoint_of_isFixedPt rfl
    have h1 : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = hP.fixedPoint :=
      hP.eq_fixedPoint_of_isFixedPt rfl
    have hv : (0 : ℝ) = 1 := congrArg Subtype.val (h0.trans h1.symm)
    norm_num at hv

/-- Joint intended-domain non-vacuity witness for Kannan's contraction theorem and its inclusion in
Berinde almost contractions (`main.tex`, lines 97–101) via the discontinuous map
$T(x) = 0$ ($x < 1$), $T(1) = 1 / 4$ on $[0, 1]$. -/
theorem nonvacuity_isKannanContraction :
    ∃ T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1,
      IsKannanContraction T ∧ IsStrictAlmostContraction T ∧ ¬ Continuous T ∧
      IsPicardOperator T := by
  let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    iccRightEndpointStepMap ⟨0, by norm_num⟩ ⟨1 / 4, by norm_num⟩
  have hKan : IsKannanContraction T := by
    rw [isKannanContraction_iff]
    refine ⟨1 / 3, by norm_num, by norm_num, fun x y ↦ ?_⟩
    simp only [T, Subtype.dist_eq, Real.dist_eq, iccRightEndpointStepMap_apply]
    rcases lt_or_eq_of_le x.2.2 with hx | hx <;> rcases lt_or_eq_of_le y.2.2 with hy | hy
    · rw [ite_eq_left hx, ite_eq_left hy]; norm_num; positivity
    · rw [ite_eq_left hx, hy, ite_eq_right (lt_irrefl (1 : ℝ))]; norm_num
      linarith [abs_nonneg (x : ℝ)]
    · rw [hx, ite_eq_right (lt_irrefl (1 : ℝ)), ite_eq_left hy]; norm_num
      linarith [abs_nonneg (y : ℝ)]
    · rw [hx, hy, ite_eq_right (lt_irrefl (1 : ℝ))]; norm_num
  have hdiscont : ¬ Continuous T :=
    not_continuous_iccRightEndpointStepMap zero_lt_one fun h ↦ by
      have hv := congrArg Subtype.val h; norm_num at hv
  exact ⟨T, hKan, hKan.isStrictAlmostContraction, hdiscont, hKan.isPicardOperator⟩

/-- Contraction $x \mapsto x / 4$ on $[0, 1]$, used to witness Proposition 2.3 and Corollary 2.4
with non-constant bounded coefficients. -/
noncomputable def iccBddQuarterMap (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / 4, by constructor <;> linarith [x.2.1, x.2.2]⟩

/-- Non-constant bounded degree-$2$ coefficient family $(0, 1 + xy, 1)$ on $[0, 1]$. -/
noncomputable def iccBddPolyCoeff : Fin 3 → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ :=
  ![fun _ _ ↦ 0, fun x y ↦ 1 + (x : ℝ) * (y : ℝ), fun _ _ ↦ 1]

/-- Joint intended-domain non-vacuity witness on $[0, 1]$ for Proposition 2.3 (`\label{PR2.3}`) and
Corollary 2.4 (`\label{CR2.4}`) with degree $k = 2$ and genuinely non-constant bounded coefficient
$a_1(x, y) = 1 + xy \in [1, 2]$. -/
theorem nonvacuity_polynomialContraction_zero_of_bdd :
    ∃ (k : ℕ) (lam : ℝ) (a : Fin (k + 1) → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 → ℝ)
      (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      IsPolynomialContractionWith k lam a T ∧
      (∀ x y, a 0 x y = 0) ∧
      (∀ i : Fin (k + 1), 1 ≤ (i : ℕ) → ∃ B > 0, ∀ x y, a i x y ≤ B) ∧
      (∃ j : Fin (k + 1), 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ a j x y) ∧
      (∃ i : Fin (k + 1), ∃ x y u v, a i x y ≠ a i u v) ∧
      Continuous T ∧ IsPicardOperator T := by
  have hpoly : IsPolynomialContractionWith 2 (1 / 2) iccBddPolyCoeff iccBddQuarterMap := by
    rw [isPolynomialContractionWith_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_, fun x y ↦ ?_⟩
    · refine Fin.forall_fin_succ.mpr ⟨fun _ _ ↦ le_rfl, Fin.forall_fin_two.mpr ⟨fun x y ↦ ?_,
        fun _ _ ↦ zero_le_one⟩⟩
      have hx := x.2.1; have hy := y.2.1
      change 0 ≤ 1 + (x : ℝ) * (y : ℝ); positivity
    · rw [Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [iccBddPolyCoeff, iccBddQuarterMap, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_zero, pow_one,
        Subtype.dist_eq, Real.dist_eq]
      have hxy_nonneg : 0 ≤ (x : ℝ) * (y : ℝ) := mul_nonneg x.2.1 y.2.1
      have hd_eq : |(x : ℝ) / 4 - (y : ℝ) / 4| = |(x : ℝ) - (y : ℝ)| / 4 := by
        rw [show (x : ℝ) / 4 - (y : ℝ) / 4 = ((x : ℝ) - (y : ℝ)) / 4 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [hd_eq]
      nlinarith [abs_nonneg ((x : ℝ) - (y : ℝ)), sq_nonneg ((x : ℝ) - (y : ℝ))]
  have ha₀ : ∀ x y, iccBddPolyCoeff 0 x y = 0 := fun _ _ ↦ rfl
  have hB : ∀ i : Fin 3, 1 ≤ (i : ℕ) → ∃ B > 0, ∀ x y, iccBddPolyCoeff i x y ≤ B := by
    refine Fin.forall_fin_succ.mpr ⟨fun h ↦ absurd h (by norm_num),
      Fin.forall_fin_two.mpr ⟨fun _ ↦ ⟨2, by norm_num, fun x y ↦ ?_⟩,
        fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩⟩⟩
    change 1 + (x : ℝ) * (y : ℝ) ≤ 2
    nlinarith [x.2.1, x.2.2, y.2.1, y.2.2]
  have hA : ∃ j : Fin 3, 1 ≤ (j : ℕ) ∧ ∃ A > 0, ∀ x y, A ≤ iccBddPolyCoeff j x y :=
    ⟨2, by norm_num, 1, zero_lt_one, fun _ _ ↦ le_rfl⟩
  refine ⟨2, 1 / 2, iccBddPolyCoeff, iccBddQuarterMap, hpoly, ha₀, hB, hA,
    ⟨1, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩, ?_⟩,
    hpoly.continuous_of_zero_of_bdd ha₀ hB hA, hpoly.isPicardOperator_of_zero_of_bdd ha₀ hB hA⟩
  change (1 + (0 : ℝ) * 0) ≠ (1 + 1 * 1)
  norm_num

/-- Joint intended-domain non-vacuity witness on $[0, 1]$ for Corollary 2.5 (`\label{CR2.5}`) at
degree $k = 2$ with $T(x) = x / 2$, $a_1 = a_2 = 1$, and $\lambda = 1 / 2$. -/
theorem nonvacuity_constPolynomialContraction :
    ∃ (k : ℕ) (lam : ℝ) (a : Fin k → ℝ) (T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      2 ≤ k ∧ IsConstPolynomialContractionWith k lam a T ∧ IsPicardOperator T ∧
      ∃! z, IsFixedPt T z := by
  let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun x ↦ ⟨(x : ℝ) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
  have hT : IsConstPolynomialContractionWith 2 (1 / 2) (fun _ ↦ 1) T := by
    rw [isConstPolynomialContractionWith_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ zero_lt_one, fun x y ↦ ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [T, Fin.val_zero, Fin.val_one, zero_add, pow_one, one_mul, Subtype.dist_eq,
      Real.dist_eq]
    have hd : |(x : ℝ) / 2 - (y : ℝ) / 2| = |(x : ℝ) - (y : ℝ)| / 2 := by
      rw [show (x : ℝ) / 2 - (y : ℝ) / 2 = ((x : ℝ) - (y : ℝ)) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hd]
    nlinarith [abs_nonneg ((x : ℝ) - (y : ℝ)), sq_nonneg ((x : ℝ) - (y : ℝ))]
  exact ⟨2, 1 / 2, fun _ ↦ 1, T, le_rfl, hT, hT.isPicardOperator, hT.existsUnique_fixedPt⟩

end AdditionalSection1And2Nonvacuity

end Papers.arxiv_2406_03446
