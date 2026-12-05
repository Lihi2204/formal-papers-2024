module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina V. Yashina, Alexander G. Tatashev,
   "Synchronous Heterogeneous Exclusion Processes on Open Lattice", arXiv:2411.12419,
   https://arxiv.org/abs/2411.12419v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12419.Ergodicity
public import Papers.arxiv_2411_12419.TwoCellExact

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harmonic-Mean Approximate Approach, Two-Cell Evaluations, and Three-Cell Benchmark

This module formalizes the harmonic-mean single-type approximation for synchronous heterogeneous
exclusion processes on an open lattice with general type-dependent hop and exit probabilities in
standard Lean axioms. We derive the exact closed-form stationary distribution, normalizing
partition sum, stationary cell densities, and particle flow rate for the general $K$-type two-cell
process ($N = 2$) with unequal exit rates $\beta : \mathrm{Fin}\,K \to \mathbb{R}$, establish exact
and approximate rational evaluations and rounding comparisons across all five two-cell parameter
regimes, prove a general symbolic eight-family stationary balance characterization for the
$K$-type three-cell process ($N = 3$), and compute the exact $27$-state and auxiliary $8$-state
stationary distributions, densities, and flow rates for the three-cell benchmark.

## Main declarations

- `Papers.arxiv_2411_12419.twoCellHetWeight`, `twoCellHetDenom`, `twoCellHetDist`,
  `twoCellHetDenom_eq`, `isProbDist_twoCellHetDist`, `twoCellHetDist_vecMul`,
  `stationaryDist_twoCell_eq_twoCellHetDist`,
  `auxStationaryDist_twoCell_eq_singleTypeTwoCellDist`: closed-form stationary distribution of $S$
  and $S^*$ at $N = 2$ for arbitrary $K$ and type-dependent exit rates $\beta$.
- `Papers.arxiv_2411_12419.cellDensity_twoCell_zero`, `cellDensity_twoCell_one`,
  `entryFlowRate_twoCell`, `auxCellDensity_twoCell_zero`, `auxCellDensity_twoCell_one`,
  `auxFlowRate_twoCell`: closed-form rational expressions for exact and approximate stationary cell
  densities and particle flow rates at $N = 2$.
- `Papers.arxiv_2411_12419.twoCell_approx_case1`, `twoCell_approx_case2`,
  `twoCell_approx_case3`, `twoCell_approx_case4`, `twoCell_approx_case5`: exact and approximate
  rational evaluations, strict exact-versus-approximate separation, and decimal rounding bounds for
  the five two-cell, two-type parameter sets with $\beta_1 \ne \beta_2$.
- `Papers.arxiv_2411_12419.threeCellState`, `vecMul_transitionMatrix_threeCell_iff`,
  `threeCellBenchmarkAuxDist`, `threeCellBenchmarkDist`, `threeCell_approx_benchmark`: general-$K$
  symbolic stationary balance characterization at $N = 3$, explicit $8$-state and $27$-state
  stationary probability vectors for $S^*$ and $S$, and exact versus approximate cell densities and
  flow rates at $N = 3, K = 2$.

## Source correspondence

Source file: `sinch.tex` (`arXiv:2411.12419v1`), Section 7
(lines 274–325):

- Harmonic-mean approximate approach associating $S^*$ with parameters
  $p^* = \mathrm{harmonicRate}(a, p)$ and $\beta^* = \mathrm{harmonicRate}(a, \beta)$ to $S$ for
  arbitrary $N$ (lines 276–280): `auxStationaryDist_twoCell_eq_singleTypeTwoCellDist`,
  `auxCellDensity_twoCell_zero`, `auxCellDensity_twoCell_one`, `auxFlowRate_twoCell`.
- Exact stationary solution at $N = 2$ with $\beta_1 \ne \beta_2$ (lines 283–286):
  `twoCellHetWeight`, `twoCellHetDenom`, `twoCellHetDist`,
  `stationaryDist_twoCell_eq_twoCellHetDist`, `cellDensity_twoCell_zero`,
  `cellDensity_twoCell_one`, `entryFlowRate_twoCell`.
- Table 1, Rows 1–5 ($N = 2, K = 2$, lines 291–314): `twoCell_approx_case1` through
  `twoCell_approx_case5`.
- Three-cell benchmark ($N = 3, K = 2$, lines 316–323): `vecMul_transitionMatrix_threeCell_iff`,
  `threeCellBenchmarkAuxDist`, `threeCellBenchmarkDist`, `threeCell_approx_benchmark`.

## Formalization Notes

In `sinch.tex` (`arXiv:2411.12419v1`), Section 7 contains three sets
of numerical discrepancies relative to the unique stationary distributions of `transitionMatrix` and
`auxTransitionMatrix`:

1. Table 1, Row 4 (line 309): the exact stationary density of the second cell is
   $2550072 / 5726773 \approx 0.4453$, whereas the table prints `0.4393` (`twoCell_approx_case4`).
2. Table 1, Row 5 (line 312): at the printed parameter $\beta_1 = 1/25$, the exact first-cell
   density is $11034395 / 12881933 \approx 0.8566$, differing from the printed value `0.5744` by
   more than $1/4$ (`twoCell_approx_case5`).
3. Three-cell benchmark (lines 320–323): for $S$, the exact third-cell density is
   $97380858572 / 202469223383 \approx 0.4810$ rather than printed `0.4764`; for $S^*$ (with
   $p^* = 1/2$, $\beta^* = 1/4$), the exact stationary quantities are $\rho_1^* = 49/124 \approx
   0.3952$, $\rho_2^* = 27/62 \approx 0.4355$, $\rho_3^* = 15/31 \approx 0.4839$, and
   $J^* = 15/124 \approx 0.1210$ rather than printed `0.4012`, `0.4415`, `0.4838`, `0.1198`
   (`threeCell_approx_benchmark`).

See `README.md#formalization-notes` for details.
-/

@[expose] public section

open ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2411_12419

/-! ### 1. General $N = 2$ Closed-Form Stationary Distribution for Unequal Exit Rates -/

private theorem sum_state_two_decomp {K : ℕ} {M : Type*} [AddCommMonoid M] (f : State 2 K → M) :
    (∑ x : State 2 K, f x) =
      f ![0, 0] + (∑ k₂ : Fin K, f ![0, k₂.succ]) + (∑ k₁ : Fin K, f ![k₁.succ, 0]) +
        ∑ k₁ : Fin K, ∑ k₂ : Fin K, f ![k₁.succ, k₂.succ] := by
  let e : (Fin (K + 1) × Fin (K + 1)) ≃ State 2 K :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun x ↦ (x 0, x 1),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun x ↦ (state_two_eq_vec x).symm }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  change (∑ u₀ : Fin (K + 1), ∑ u₁ : Fin (K + 1), f ![u₀, u₁]) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; simp_rw [Fin.sum_univ_succ]
  rw [Finset.sum_add_distrib, ← add_assoc]

private theorem sum_state_two_one_decomp {M : Type*} [AddCommMonoid M] (f : State 2 1 → M) :
    (∑ x : State 2 1, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [sum_state_two_decomp]; simp only [Fin.sum_univ_one]; rfl

private theorem add_sub_mul_pos {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Ioc 0 1) :
    0 < α + β - α * β := by linarith [mul_nonneg hα.1 (sub_nonneg.mpr hβ.2), hβ.1]

/-- Unnormalized stationary weight on `State 2 K` for the two-cell heterogeneous exclusion process
with arrival rate $\alpha$, arrival type weights $a$, hop probabilities $p$, and type-dependent exit
probabilities $\beta$, normalized so that $\{x \mid x_0 = 0\}$ has unit total weight when
$\sum_k a_k = 1$. -/
noncomputable def twoCellHetWeight {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (x : State 2 K) : ℝ :=
  Fin.cases
    (Fin.cases ((1 - α) * ∑ k : Fin K, a k * β k / (α + β k - α * β k))
      (fun k ↦ α * a k / (α + β k - α * β k)) (x 1))
    (fun k₁ ↦ Fin.cases (α * a k₁ / p k₁)
      (fun k₂ ↦ α ^ 2 * a k₁ * a k₂ * (1 - β k₂) / (β k₂ * (α + β k₂ - α * β k₂))) (x 1)) (x 0)

/-- Unfolding formula for `twoCellHetWeight`. -/
theorem twoCellHetWeight_def {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (x : State 2 K) :
    twoCellHetWeight α a p β x =
      Fin.cases
        (Fin.cases ((1 - α) * ∑ k : Fin K, a k * β k / (α + β k - α * β k))
          (fun k ↦ α * a k / (α + β k - α * β k)) (x 1))
        (fun k₁ ↦ Fin.cases (α * a k₁ / p k₁)
          (fun k₂ ↦ α ^ 2 * a k₁ * a k₂ * (1 - β k₂) / (β k₂ * (α + β k₂ - α * β k₂))) (x 1))
        (x 0) := rfl

/-- Evaluation of `twoCellHetWeight` at the empty configuration `![0, 0]`. -/
@[simp, grind =] theorem twoCellHetWeight_zero_zero {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    twoCellHetWeight α a p β ![0, 0] =
      (1 - α) * ∑ k : Fin K, a k * β k / (α + β k - α * β k) := rfl

/-- Evaluation of `twoCellHetWeight` at `![0, k.succ]`. -/
@[simp, grind =] theorem twoCellHetWeight_zero_succ {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k : Fin K) :
    twoCellHetWeight α a p β ![0, k.succ] = α * a k / (α + β k - α * β k) := by
  simp [twoCellHetWeight]

/-- Evaluation of `twoCellHetWeight` at `![k.succ, 0]`. -/
@[simp, grind =] theorem twoCellHetWeight_succ_zero {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k : Fin K) :
    twoCellHetWeight α a p β ![k.succ, 0] = α * a k / p k := by simp [twoCellHetWeight]

/-- Evaluation of `twoCellHetWeight` at `![k₁.succ, k₂.succ]`. -/
@[simp, grind =] theorem twoCellHetWeight_succ_succ {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k₁ k₂ : Fin K) :
    twoCellHetWeight α a p β ![k₁.succ, k₂.succ] =
      α ^ 2 * a k₁ * a k₂ * (1 - β k₂) / (β k₂ * (α + β k₂ - α * β k₂)) := by
  simp [twoCellHetWeight]

/-- Normalizing partition sum $\sum_{x \in \mathrm{State}\,2\,K} \mathrm{twoCellHetWeight}(x)$ of
the general two-cell heterogeneous exclusion process. -/
noncomputable def twoCellHetDenom {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) : ℝ :=
  ∑ x : State 2 K, twoCellHetWeight α a p β x

/-- Unfolding formula for `twoCellHetDenom`. -/
theorem twoCellHetDenom_def {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) :
    twoCellHetDenom α a p β = ∑ x : State 2 K, twoCellHetWeight α a p β x := rfl

/-- Normalized closed-form stationary distribution on `State 2 K` for the two-cell heterogeneous
exclusion process with arbitrary hop rates $p$ and exit rates $\beta$. -/
noncomputable def twoCellHetDist {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (x : State 2 K) : ℝ :=
  twoCellHetWeight α a p β x / twoCellHetDenom α a p β

/-- Unfolding formula for `twoCellHetDist`. -/
theorem twoCellHetDist_def {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ) (x : State 2 K) :
    twoCellHetDist α a p β x = twoCellHetWeight α a p β x / twoCellHetDenom α a p β := rfl

/-- Pointwise evaluation of `twoCellHetDist`. -/
@[simp, grind =] theorem twoCellHetDist_apply {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (x : State 2 K) :
    twoCellHetDist α a p β x = twoCellHetWeight α a p β x / twoCellHetDenom α a p β := rfl

private theorem twoCellHetWeight_nonneg {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) (x : State 2 K) :
    0 ≤ twoCellHetWeight α a p β x := by
  rw [state_two_eq_vec x]
  refine Fin.cases ?_ (fun k₁ ↦ ?_) (x 0)
  · refine Fin.cases ?_ (fun k₂ ↦ ?_) (x 1)
    · rw [twoCellHetWeight_zero_zero]
      exact mul_nonneg (sub_nonneg.mpr hα.2) (Finset.sum_nonneg fun k _ ↦
        div_nonneg (mul_nonneg (ha.nonneg k) (hβ k).1.le) (add_sub_mul_pos hα (hβ k)).le)
    · rw [twoCellHetWeight_zero_succ]
      exact div_nonneg (mul_nonneg hα.1 (ha.nonneg k₂)) (add_sub_mul_pos hα (hβ k₂)).le
  · refine Fin.cases ?_ (fun k₂ ↦ ?_) (x 1)
    · rw [twoCellHetWeight_succ_zero]
      exact div_nonneg (mul_nonneg hα.1 (ha.nonneg k₁)) (hp k₁).1.le
    · rw [twoCellHetWeight_succ_succ]
      exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg α) (ha.nonneg k₁)) (ha.nonneg k₂))
          (sub_nonneg.mpr (hβ k₂).2))
        (mul_nonneg (hβ k₂).1.le (add_sub_mul_pos hα (hβ k₂)).le)

private theorem sum_twoCellHetWeight_vacant0 {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : IsProbDist a) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    twoCellHetWeight α a p β ![0, 0] +
        (∑ k : Fin K, twoCellHetWeight α a p β ![0, k.succ]) = 1 := by
  rw [twoCellHetWeight_zero_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans ha.sum_eq_one
  rw [twoCellHetWeight_zero_succ]
  have hγ : α + β k - α * β k ≠ 0 := (add_sub_mul_pos hα (hβ k)).ne'
  field_simp [hγ]; ring

private theorem sum_twoCellHetWeight_succ_succ {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (ha : IsProbDist a) :
    (∑ k₁ : Fin K, ∑ k₂ : Fin K, twoCellHetWeight α a p β ![k₁.succ, k₂.succ]) =
      ∑ k : Fin K, α ^ 2 * a k * (1 - β k) / (β k * (α + β k - α * β k)) := by
  simp_rw [twoCellHetWeight_succ_succ]
  calc
    (∑ k₁ : Fin K, ∑ k₂ : Fin K,
          α ^ 2 * a k₁ * a k₂ * (1 - β k₂) / (β k₂ * (α + β k₂ - α * β k₂)))
        = (∑ k₁ : Fin K, a k₁) *
            ∑ k₂ : Fin K, α ^ 2 * a k₂ * (1 - β k₂) / (β k₂ * (α + β k₂ - α * β k₂)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
    _ = ∑ k : Fin K, α ^ 2 * a k * (1 - β k) / (β k * (α + β k - α * β k)) := by
          rw [ha.sum_eq_one, one_mul]

/-- Closed-form single-sum expression for `twoCellHetDenom α a p β` whenever $\alpha \in [0, 1]$,
$a$ is a probability distribution, and $\beta_k \in (0, 1]$. -/
theorem twoCellHetDenom_eq {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : IsProbDist a) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    twoCellHetDenom α a p β =
      1 + (∑ k : Fin K, α * a k / p k) +
        ∑ k : Fin K, α ^ 2 * a k * (1 - β k) / (β k * (α + β k - α * β k)) := by
  rw [twoCellHetDenom_def, sum_state_two_decomp,
    sum_twoCellHetWeight_vacant0 hα ha hβ, sum_twoCellHetWeight_succ_succ ha]
  simp_rw [twoCellHetWeight_succ_zero]

/-- `twoCellHetDenom α a p β` is at least $1$, hence strictly positive, whenever
$\alpha \in [0, 1]$, $a$ is a probability distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem twoCellHetDenom_pos {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    0 < twoCellHetDenom α a p β := by
  rw [twoCellHetDenom_eq hα ha hβ]
  have hs1 : 0 ≤ ∑ k : Fin K, α * a k / p k :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (mul_nonneg hα.1 (ha.nonneg k)) (hp k).1.le
  have hs2 : 0 ≤ ∑ k : Fin K, α ^ 2 * a k * (1 - β k) / (β k * (α + β k - α * β k)) :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg α) (ha.nonneg k)) (sub_nonneg.mpr (hβ k).2))
      (mul_nonneg (hβ k).1.le (add_sub_mul_pos hα (hβ k)).le)
  linarith

/-- `twoCellHetDist α a p β` is a probability distribution on `State 2 K` whenever
$\alpha \in [0, 1]$, $a$ is a probability distribution, and $p_k, \beta_k \in (0, 1]$. -/
theorem isProbDist_twoCellHetDist {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    IsProbDist (twoCellHetDist α a p β) := by
  have hZ := twoCellHetDenom_pos hα ha hp hβ
  rw [isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg (twoCellHetWeight_nonneg hα ha hp hβ x) hZ.le, ?_⟩
  simp_rw [twoCellHetDist_apply]; rw [← Finset.sum_div, ← twoCellHetDenom_def, div_self hZ.ne']

private theorem twoCellHetWeight_vecMul {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    twoCellHetWeight α a p β ᵥ* transitionMatrix 2 α a p β = twoCellHetWeight α a p β := by
  rw [vecMul_transitionMatrix_twoCell_iff]
  refine ⟨?_, fun k ↦ ?_, fun k₁ ↦ ?_, fun k₁ k₂ ↦ ?_⟩
  · simp only [twoCellHetWeight_zero_zero, twoCellHetWeight_zero_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
  · simp only [twoCellHetWeight_zero_succ, twoCellHetWeight_succ_zero]
    have hγ : α + β k - α * β k ≠ 0 := (add_sub_mul_pos hα (hβ k)).ne'
    have hpk : p k ≠ 0 := (hp k).1.ne'
    field_simp [hγ, hpk]; ring
  · simp only [twoCellHetWeight_zero_zero, twoCellHetWeight_zero_succ,
      twoCellHetWeight_succ_zero, twoCellHetWeight_succ_succ]
    have hpk₁ : p k₁ ≠ 0 := (hp k₁).1.ne'
    have hlhs : p k₁ * (α * a k₁ / p k₁) = α * a k₁ := by field_simp [hpk₁]
    have hs0 :
        α * a k₁ * ((1 - α) * ∑ k : Fin K, a k * β k / (α + β k - α * β k)) +
          α * a k₁ * (∑ k₂ : Fin K, β k₂ * (α * a k₂ / (α + β k₂ - α * β k₂))) =
        ∑ k₂ : Fin K, α * a k₁ * (a k₂ * β k₂ / (α + β k₂ - α * β k₂)) := by
      have hrew : (∑ k₂ : Fin K, β k₂ * (α * a k₂ / (α + β k₂ - α * β k₂))) =
          α * ∑ k₂ : Fin K, a k₂ * β k₂ / (α + β k₂ - α * β k₂) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
      rw [hrew]
      have hcomb :
          α * a k₁ * ((1 - α) * ∑ k : Fin K, a k * β k / (α + β k - α * β k)) +
            α * a k₁ * (α * ∑ k₂ : Fin K, a k₂ * β k₂ / (α + β k₂ - α * β k₂)) =
          α * a k₁ * ∑ k₂ : Fin K, a k₂ * β k₂ / (α + β k₂ - α * β k₂) := by ring
      rw [hcomb, Finset.mul_sum]
    rw [hlhs, hs0, ← Finset.sum_add_distrib]
    calc
      α * a k₁ = α * a k₁ * ∑ k₂ : Fin K, a k₂ := by rw [ha.sum_eq_one, mul_one]
      _ = ∑ k₂ : Fin K,
            (α * a k₁ * (a k₂ * β k₂ / (α + β k₂ - α * β k₂)) +
              β k₂ * (α ^ 2 * a k₁ * a k₂ * (1 - β k₂) /
                (β k₂ * (α + β k₂ - α * β k₂)))) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
            have hγ : α + β k₂ - α * β k₂ ≠ 0 := (add_sub_mul_pos hα (hβ k₂)).ne'
            have hβk : β k₂ ≠ 0 := (hβ k₂).1.ne'
            field_simp [hγ, hβk]; ring
  · simp only [twoCellHetWeight_succ_succ, twoCellHetWeight_zero_succ]
    have hγ : α + β k₂ - α * β k₂ ≠ 0 := (add_sub_mul_pos hα (hβ k₂)).ne'
    have hβk : β k₂ ≠ 0 := (hβ k₂).1.ne'
    field_simp [hγ, hβk]

/-- `twoCellHetDist α a p β` satisfies the left stationarity equation $\pi Q = \pi$ for
`transitionMatrix 2 α a p β` whenever $\alpha \in [0, 1]$, $a$ is a probability distribution, and
$p_k, \beta_k \in (0, 1]$. -/
theorem twoCellHetDist_vecMul {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Icc 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    twoCellHetDist α a p β ᵥ* transitionMatrix 2 α a p β = twoCellHetDist α a p β := by
  have hw := twoCellHetWeight_vecMul hα ha hp hβ
  ext y
  simp only [Matrix.vecMul, dotProduct, twoCellHetDist_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  exact congrArg (· / twoCellHetDenom α a p β) (congrFun hw y)

/-- For $\alpha \in [0, 1)$, a probability distribution $a$, and $p_k, \beta_k \in (0, 1]$, the
canonical stationary distribution `stationaryDist 2 α a p β` equals `twoCellHetDist α a p β`. -/
theorem stationaryDist_twoCell_eq_twoCellHetDist {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    stationaryDist 2 α a p β = twoCellHetDist α a p β := by
  have hα_cc := Set.Ico_subset_Icc_self hα
  exact (eq_stationaryDist_of_stationary (existsUnique_stationaryDist hα ha hp hβ)
    (isProbDist_twoCellHetDist hα_cc ha hp hβ) (twoCellHetDist_vecMul hα_cc ha hp hβ)).symm

/-- For $\alpha \in [0, 1)$, a probability distribution $a$, and $p_k, \beta_k \in (0, 1]$, the
stationary distribution `auxStationaryDist 2 α a p β` of the harmonic-mean single-type system $S^*$
equals `singleTypeTwoCellDist α (harmonicRate a p) (harmonicRate a β)`. -/
theorem auxStationaryDist_twoCell_eq_singleTypeTwoCellDist {K : ℕ} {α : ℝ}
    {a p β : Fin K → ℝ} (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    auxStationaryDist 2 α a p β =
      singleTypeTwoCellDist α (harmonicRate a p) (harmonicRate a β) := by
  have hα_cc := Set.Ico_subset_Icc_self hα
  have hpS := harmonicRate_mem_Ioc ha hp
  have hβS := harmonicRate_mem_Ioc ha hβ
  have huniq := existsUnique_stationary_singleTypeMatrix_twoCell hα_cc hpS hβS
  rw [singleTypeMatrix_def] at huniq; rw [auxStationaryDist_def]
  exact (eq_stationaryDist_of_stationary huniq (isProbDist_singleTypeTwoCellDist hα_cc hpS hβS)
    (singleTypeTwoCellDist_vecMul α (harmonicRate a p) (harmonicRate a β))).symm

/-- Closed-form stationary particle density of the first cell ($i = 0$) in the general $K$-type
two-cell exclusion process. -/
theorem cellDensity_twoCell_zero {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    cellDensity 2 α a p β 0 = (twoCellHetDenom α a p β - 1) / twoCellHetDenom α a p β := by
  have hα_cc := Set.Ico_subset_Icc_self hα
  rw [cellDensity_def, stationaryDist_twoCell_eq_twoCellHetDist hα ha hp hβ, sum_state_two_decomp]
  simp only [Matrix.cons_val_zero, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const_zero, zero_add,
    twoCellHetDist_apply]
  simp_rw [← Finset.sum_div, ← add_div]; congr 1
  have hZ := sum_state_two_decomp (twoCellHetWeight α a p β)
  rw [← twoCellHetDenom_def, sum_twoCellHetWeight_vacant0 hα_cc ha hβ] at hZ; linarith

/-- Closed-form stationary particle density of the second cell ($i = 1$) in the general $K$-type
two-cell exclusion process. -/
theorem cellDensity_twoCell_one {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    cellDensity 2 α a p β 1 = (∑ k : Fin K, α * a k / β k) / twoCellHetDenom α a p β := by
  have hα_cc := Set.Ico_subset_Icc_self hα
  rw [cellDensity_def, stationaryDist_twoCell_eq_twoCellHetDist hα ha hp hβ, sum_state_two_decomp]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Fin.succ_ne_zero, zero_add,
    add_zero, Finset.sum_const_zero, twoCellHetDist_apply]
  simp_rw [← Finset.sum_div, ← add_div]
  rw [sum_twoCellHetWeight_succ_succ ha, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [twoCellHetWeight_zero_succ]
  have hγ : α + β k - α * β k ≠ 0 := (add_sub_mul_pos hα_cc (hβ k)).ne'
  have hβk : β k ≠ 0 := (hβ k).1.ne'
  field_simp [hγ, hβk]; ring

/-- Closed-form stationary particle flow rate $J = \alpha / Z$ of the general $K$-type two-cell
exclusion process. -/
theorem entryFlowRate_twoCell {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    entryFlowRate 2 α a p β = α / twoCellHetDenom α a p β := by
  have hZ := (twoCellHetDenom_pos (Set.Ico_subset_Icc_self hα) ha hp hβ).ne'
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  rw [entryFlowRate_eq_alpha_mul_one_sub_cellDensity (by omega)
    (existsUnique_stationaryDist hα ha hp hβ), h0, cellDensity_twoCell_zero hα ha hp hβ]
  field_simp [hZ]; ring

/-- Closed-form first-cell stationary density $\rho_1^*$ of the harmonic-mean single-type two-cell
approximation $S^*$. -/
theorem auxCellDensity_twoCell_zero {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    auxCellDensity 2 α a p β 0 =
      (α * harmonicRate a β * (α + harmonicRate a β - α * harmonicRate a β) +
        α ^ 2 * (1 - harmonicRate a β) * harmonicRate a p) /
        singleTypeTwoCellDenom α (harmonicRate a p) (harmonicRate a β) := by
  have haux := auxStationaryDist_twoCell_eq_singleTypeTwoCellDist hα ha hp hβ
  rw [auxStationaryDist_def] at haux
  rw [auxCellDensity_def, cellDensity_def, haux, sum_state_two_one_decomp]
  simp [singleTypeTwoCellDist_one_zero, singleTypeTwoCellDist_one_one, add_div]

/-- Closed-form second-cell stationary density $\rho_2^*$ of the harmonic-mean single-type two-cell
approximation $S^*$. -/
theorem auxCellDensity_twoCell_one {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    auxCellDensity 2 α a p β 1 =
      (α * harmonicRate a β * harmonicRate a p +
        α ^ 2 * (1 - harmonicRate a β) * harmonicRate a p) /
        singleTypeTwoCellDenom α (harmonicRate a p) (harmonicRate a β) := by
  have haux := auxStationaryDist_twoCell_eq_singleTypeTwoCellDist hα ha hp hβ
  rw [auxStationaryDist_def] at haux
  rw [auxCellDensity_def, cellDensity_def, haux, sum_state_two_one_decomp]
  simp [singleTypeTwoCellDist_zero_one, singleTypeTwoCellDist_one_one, add_div]

/-- Closed-form stationary particle flow rate $J^*$ of the harmonic-mean single-type two-cell
approximation $S^*$. -/
theorem auxFlowRate_twoCell {K : ℕ} {α : ℝ} {a p β : Fin K → ℝ}
    (hα : α ∈ Set.Ico 0 1) (ha : IsProbDist a)
    (hp : ∀ k, p k ∈ Set.Ioc 0 1) (hβ : ∀ k, β k ∈ Set.Ioc 0 1) :
    auxFlowRate 2 α a p β = α * (1 - auxCellDensity 2 α a p β 0) := by
  have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
  rw [auxFlowRate_eq_alpha_mul_one_sub_auxCellDensity (by omega)
    (existsUnique_auxStationaryDist hα ha hp hβ), h0]

/-! ### 2. Exact and Approximate Rational Evaluations for Two-Cell, Two-Type Parameter Sets -/

private theorem eval_twoCell_fin2 {α a₀ a₁ p₀ p₁ β₀ β₁ : ℝ}
    (h : α ∈ Set.Ico 0 1 ∧ 0 ≤ a₀ ∧ 0 ≤ a₁ ∧ a₀ + a₁ = 1 ∧
      p₀ ∈ Set.Ioc 0 1 ∧ p₁ ∈ Set.Ioc 0 1 ∧ β₀ ∈ Set.Ioc 0 1 ∧ β₁ ∈ Set.Ioc 0 1) :
    let a : Fin 2 → ℝ := ![a₀, a₁]
    let p : Fin 2 → ℝ := ![p₀, p₁]
    let β : Fin 2 → ℝ := ![β₀, β₁]
    let Z : ℝ := 1 + (α * a₀ / p₀ + α * a₁ / p₁) +
      (α ^ 2 * a₀ * (1 - β₀) / (β₀ * (α + β₀ - α * β₀)) +
        α ^ 2 * a₁ * (1 - β₁) / (β₁ * (α + β₁ - α * β₁)))
    let pS : ℝ := (a₀ / p₀ + a₁ / p₁)⁻¹
    let βS : ℝ := (a₀ / β₀ + a₁ / β₁)⁻¹
    let ZS : ℝ := (1 - α) * βS ^ 2 * pS + α * βS * pS +
      α * βS * (α + βS - α * βS) + α ^ 2 * (1 - βS) * pS
    cellDensity 2 α a p β 0 = (Z - 1) / Z ∧
      cellDensity 2 α a p β 1 = (α * a₀ / β₀ + α * a₁ / β₁) / Z ∧
      entryFlowRate 2 α a p β = α / Z ∧
      auxCellDensity 2 α a p β 0 =
        (α * βS * (α + βS - α * βS) + α ^ 2 * (1 - βS) * pS) / ZS ∧
      auxCellDensity 2 α a p β 1 = (α * βS * pS + α ^ 2 * (1 - βS) * pS) / ZS ∧
      auxFlowRate 2 α a p β =
        α * (1 - (α * βS * (α + βS - α * βS) + α ^ 2 * (1 - βS) * pS) / ZS) := by
  rcases h with ⟨hα, ha₀, ha₁, ha_sum, hp₀, hp₁, hβ₀, hβ₁⟩
  dsimp only
  let a : Fin 2 → ℝ := ![a₀, a₁]
  let p : Fin 2 → ℝ := ![p₀, p₁]
  let β : Fin 2 → ℝ := ![β₀, β₁]
  have ha : IsProbDist a := isProbDist_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> simp [a, ha₀, ha₁],
     by rw [Fin.sum_univ_two]; simpa [a] using ha_sum⟩
  have hp : ∀ k : Fin 2, p k ∈ Set.Ioc 0 1 := fun k ↦ by fin_cases k <;> simpa [p]
  have hβ : ∀ k : Fin 2, β k ∈ Set.Ioc 0 1 := fun k ↦ by fin_cases k <;> simpa [β]
  have hZ : twoCellHetDenom α a p β =
      1 + (α * a₀ / p₀ + α * a₁ / p₁) +
        (α ^ 2 * a₀ * (1 - β₀) / (β₀ * (α + β₀ - α * β₀)) +
          α ^ 2 * a₁ * (1 - β₁) / (β₁ * (α + β₁ - α * β₁))) := by
    rw [twoCellHetDenom_eq (Set.Ico_subset_Icc_self hα) ha hβ, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have hpS : harmonicRate a p = (a₀ / p₀ + a₁ / p₁)⁻¹ := by
    rw [harmonicRate_def, Fin.sum_univ_two]; rfl
  have hβS : harmonicRate a β = (a₀ / β₀ + a₁ / β₁)⁻¹ := by
    rw [harmonicRate_def, Fin.sum_univ_two]; rfl
  have hρ0S := auxCellDensity_twoCell_zero hα ha hp hβ
  rw [hpS, hβS, singleTypeTwoCellDenom_def] at hρ0S
  refine ⟨by rw [cellDensity_twoCell_zero hα ha hp hβ, hZ],
    by rw [cellDensity_twoCell_one hα ha hp hβ, hZ, Fin.sum_univ_two]; rfl,
    by rw [entryFlowRate_twoCell hα ha hp hβ, hZ], hρ0S,
    by rw [auxCellDensity_twoCell_one hα ha hp hβ, hpS, hβS, singleTypeTwoCellDenom_def],
    by rw [auxFlowRate_twoCell hα ha hp hβ, hρ0S]⟩

/-- Exact and approximate stationary cell densities and particle flow rates at $N = 2, K = 2$ for
$\alpha = 2/5$, $a = (3/7, 4/7)$, $p = (3/5, 4/5)$, and $\beta = (3/10, 2/5)$, together with strict
exact-versus-approximate separation and four-decimal rounding bounds. -/
theorem twoCell_approx_case1 :
    let α : ℝ := 2 / 5
    let a : Fin 2 → ℝ := ![3 / 7, 4 / 7]
    let p : Fin 2 → ℝ := ![3 / 5, 4 / 5]
    let β : Fin 2 → ℝ := ![3 / 10, 2 / 5]
    cellDensity 2 α a p β 0 = 431 / 837 ∧ cellDensity 2 α a p β 1 = 464 / 837 ∧
      entryFlowRate 2 α a p β = 812 / 4185 ∧ auxCellDensity 2 α a p β 0 = 452 / 879 ∧
      auxCellDensity 2 α a p β 1 = 488 / 879 ∧ auxFlowRate 2 α a p β = 854 / 4395 ∧
      (cellDensity 2 α a p β 0 ≠ auxCellDensity 2 α a p β 0 ∧
        cellDensity 2 α a p β 1 ≠ auxCellDensity 2 α a p β 1 ∧
        entryFlowRate 2 α a p β ≠ auxFlowRate 2 α a p β) ∧
      |cellDensity 2 α a p β 0 - 5149 / 10000| < 5 / 100000 ∧
      |auxCellDensity 2 α a p β 0 - 5142 / 10000| < 5 / 100000 ∧
      |cellDensity 2 α a p β 1 - 5544 / 10000| < 5 / 100000 ∧
      |auxCellDensity 2 α a p β 1 - 5552 / 10000| < 5 / 100000 ∧
      |entryFlowRate 2 α a p β - 1940 / 10000| < 5 / 100000 ∧
      |auxFlowRate 2 α a p β - 1943 / 10000| < 5 / 100000 := by
  rcases eval_twoCell_fin2 (α := 2 / 5) (a₀ := 3 / 7) (a₁ := 4 / 7)
      (p₀ := 3 / 5) (p₁ := 4 / 5) (β₀ := 3 / 10) (β₁ := 2 / 5)
      (by norm_num [Set.mem_Ico, Set.mem_Ioc]) with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢; rw [h1, h2, h3, h4, h5, h6]; norm_num

/-- Exact and approximate stationary cell densities and particle flow rates at $N = 2, K = 2$ for
$\alpha = 1/5$, $a = (2/5, 3/5)$, $p = (2/5, 3/5)$, and $\beta = (1/5, 3/10)$, together with strict
exact-versus-approximate separation and four-decimal rounding bounds. -/
theorem twoCell_approx_case2 :
    let α : ℝ := 1 / 5
    let a : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let p : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let β : Fin 2 → ℝ := ![1 / 5, 3 / 10]
    cellDensity 2 α a p β 0 = 349 / 844 ∧ cellDensity 2 α a p β 1 = 99 / 211 ∧
      entryFlowRate 2 α a p β = 99 / 844 ∧ auxCellDensity 2 α a p β 0 = 7 / 17 ∧
      auxCellDensity 2 α a p β 1 = 8 / 17 ∧ auxFlowRate 2 α a p β = 2 / 17 ∧
      (cellDensity 2 α a p β 0 ≠ auxCellDensity 2 α a p β 0 ∧
        cellDensity 2 α a p β 1 ≠ auxCellDensity 2 α a p β 1 ∧
        entryFlowRate 2 α a p β ≠ auxFlowRate 2 α a p β) ∧
      |cellDensity 2 α a p β 0 - 4135 / 10000| < 5 / 100000 ∧
      |auxCellDensity 2 α a p β 0 - 4118 / 10000| < 5 / 100000 ∧
      |cellDensity 2 α a p β 1 - 4692 / 10000| < 5 / 100000 ∧
      |auxCellDensity 2 α a p β 1 - 4706 / 10000| < 5 / 100000 ∧
      |entryFlowRate 2 α a p β - 1173 / 10000| < 5 / 100000 ∧
      |auxFlowRate 2 α a p β - 1176 / 10000| < 5 / 100000 := by
  rcases eval_twoCell_fin2 (α := 1 / 5) (a₀ := 2 / 5) (a₁ := 3 / 5)
      (p₀ := 2 / 5) (p₁ := 3 / 5) (β₀ := 1 / 5) (β₁ := 3 / 10)
      (by norm_num [Set.mem_Ico, Set.mem_Ioc]) with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢; rw [h1, h2, h3, h4, h5, h6]; norm_num

/-- Exact and approximate stationary cell densities and particle flow rates at $N = 2, K = 2$ for
$\alpha = 1/5$, $a = (1/3, 2/3)$, $p = (2/5, 4/5)$, and $\beta = (1/5, 2/5)$, together with strict
exact-versus-approximate separation and four-decimal rounding bounds. -/
theorem twoCell_approx_case3 :
    let α : ℝ := 1 / 5
    let a : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    let p : Fin 2 → ℝ := ![2 / 5, 4 / 5]
    let β : Fin 2 → ℝ := ![1 / 5, 2 / 5]
    cellDensity 2 α a p β 0 = 196 / 547 ∧ cellDensity 2 α a p β 1 = 234 / 547 ∧
      entryFlowRate 2 α a p β = 351 / 2735 ∧ auxCellDensity 2 α a p β 0 = 6 / 17 ∧
      auxCellDensity 2 α a p β 1 = 22 / 51 ∧ auxFlowRate 2 α a p β = 11 / 85 ∧
      (cellDensity 2 α a p β 0 ≠ auxCellDensity 2 α a p β 0 ∧
        cellDensity 2 α a p β 1 ≠ auxCellDensity 2 α a p β 1 ∧
        entryFlowRate 2 α a p β ≠ auxFlowRate 2 α a p β) ∧
      |cellDensity 2 α a p β 0 - 3583 / 10000| < 5 / 100000 ∧
      |auxCellDensity 2 α a p β 0 - 3529 / 10000| < 5 / 100000 ∧
      |cellDensity 2 α a p β 1 - 4278 / 10000| < 5 / 100000 ∧
      |auxCellDensity 2 α a p β 1 - 4314 / 10000| < 5 / 100000 ∧
      |entryFlowRate 2 α a p β - 1283 / 10000| < 5 / 100000 ∧
      |auxFlowRate 2 α a p β - 1294 / 10000| < 5 / 100000 := by
  rcases eval_twoCell_fin2 (α := 1 / 5) (a₀ := 1 / 3) (a₁ := 2 / 3)
      (p₀ := 2 / 5) (p₁ := 4 / 5) (β₀ := 1 / 5) (β₁ := 2 / 5)
      (by norm_num [Set.mem_Ico, Set.mem_Ioc]) with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢; rw [h1, h2, h3, h4, h5, h6]; norm_num

/-- Exact and approximate stationary cell densities and particle flow rates at $N = 2, K = 2$ for
$\alpha = 8/25$, $a = (3/4, 1/4)$, $p = (12/25, 18/25)$, and $\beta = (9/25, 11/25)$, establishing
four-decimal rounding to $0.4453$ for `cellDensity 2 α a p β 1 = 2550072 / 5726773` and separation
by more than $5/1000$ from $0.4393$. -/
theorem twoCell_approx_case4 :
    let α : ℝ := 8 / 25
    let a : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let p : Fin 2 → ℝ := ![12 / 25, 18 / 25]
    let β : Fin 2 → ℝ := ![9 / 25, 11 / 25]
    cellDensity 2 α a p β 0 = 2721331 / 5726773 ∧
      cellDensity 2 α a p β 1 = 2550072 / 5726773 ∧
      entryFlowRate 2 α a p β = 24043536 / 143169325 ∧
      auxCellDensity 2 α a p β 0 = 225829 / 475507 ∧
      auxCellDensity 2 α a p β 1 = 211848 / 475507 ∧
      auxFlowRate 2 α a p β = 1997424 / 11887675 ∧
      (cellDensity 2 α a p β 0 ≠ auxCellDensity 2 α a p β 0 ∧
        cellDensity 2 α a p β 1 ≠ auxCellDensity 2 α a p β 1 ∧
        entryFlowRate 2 α a p β ≠ auxFlowRate 2 α a p β) ∧
      |cellDensity 2 α a p β 0 - 4752 / 10000| < 5 / 100000 ∧
      |auxCellDensity 2 α a p β 0 - 4749 / 10000| < 5 / 100000 ∧
      |cellDensity 2 α a p β 1 - 4453 / 10000| < 5 / 100000 ∧
      |cellDensity 2 α a p β 1 - 4393 / 10000| > 5 / 1000 ∧
      |auxCellDensity 2 α a p β 1 - 4455 / 10000| < 5 / 100000 ∧
      |entryFlowRate 2 α a p β - 1679 / 10000| < 5 / 100000 ∧
      |auxFlowRate 2 α a p β - 1680 / 10000| < 5 / 100000 := by
  rcases eval_twoCell_fin2 (α := 8 / 25) (a₀ := 3 / 4) (a₁ := 1 / 4)
      (p₀ := 12 / 25) (p₁ := 18 / 25) (β₀ := 9 / 25) (β₁ := 11 / 25)
      (by norm_num [Set.mem_Ico, Set.mem_Ioc]) with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢; rw [h1, h2, h3, h4, h5, h6]; norm_num

/-- Exact and approximate stationary cell densities and particle flow rates at $N = 2, K = 2$ for
$\alpha = 8/25$, $a = (3/4, 1/4)$, $p = (12/25, 18/25)$, and $\beta = (1/25, 11/25)$, establishing
`cellDensity 2 α a p β 0 = 11034395 / 12881933` and separation by more than $1/4$ from $0.5744$. -/
theorem twoCell_approx_case5 :
    let α : ℝ := 8 / 25
    let a : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let p : Fin 2 → ℝ := ![12 / 25, 18 / 25]
    let β : Fin 2 → ℝ := ![1 / 25, 11 / 25]
    cellDensity 2 α a p β 0 = 11034395 / 12881933 ∧
      cellDensity 2 α a p β 1 = 11421144 / 12881933 ∧
      entryFlowRate 2 α a p β = 14780304 / 322048325 ∧
      auxCellDensity 2 α a p β 0 = 43165 / 50491 ∧
      auxCellDensity 2 α a p β 1 = 45288 / 50491 ∧
      auxFlowRate 2 α a p β = 58608 / 1262275 ∧
      (cellDensity 2 α a p β 0 ≠ auxCellDensity 2 α a p β 0 ∧
        cellDensity 2 α a p β 1 ≠ auxCellDensity 2 α a p β 1 ∧
        entryFlowRate 2 α a p β ≠ auxFlowRate 2 α a p β) ∧
      |cellDensity 2 α a p β 0 - 5744 / 10000| > 1 / 4 := by
  rcases eval_twoCell_fin2 (α := 8 / 25) (a₀ := 3 / 4) (a₁ := 1 / 4)
      (p₀ := 12 / 25) (p₁ := 18 / 25) (β₀ := 1 / 25) (β₁ := 11 / 25)
      (by norm_num [Set.mem_Ico, Set.mem_Ioc]) with ⟨h1, h2, h3, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢; rw [h1, h2, h3, h4, h5, h6]; norm_num

/-! ### 3. Three-Cell Stationary Balance System and Exact-vs-Approximate Benchmark -/

/-- Three-cell configuration `![v₀, v₁, v₂]` on `State 3 K` with cell values `v₀, v₁, v₂`. -/
def threeCellState {K : ℕ} (v₀ v₁ v₂ : Fin (K + 1)) : State 3 K := ![v₀, v₁, v₂]

/-- Unfolding formula for `threeCellState`. -/
theorem threeCellState_def {K : ℕ} (v₀ v₁ v₂ : Fin (K + 1)) :
    threeCellState v₀ v₁ v₂ = ![v₀, v₁, v₂] := rfl

/-- Evaluation of `threeCellState v₀ v₁ v₂` as the three-entry vector `![v₀, v₁, v₂]`. -/
@[simp, grind =] theorem threeCellState_eq_vec {K : ℕ} (v₀ v₁ v₂ : Fin (K + 1)) :
    threeCellState v₀ v₁ v₂ = ![v₀, v₁, v₂] := rfl

/-- Every three-cell configuration `x : State 3 K` equals `![x 0, x 1, x 2]`. -/
theorem state_three_eq_vec {K : ℕ} (x : State 3 K) : x = ![x 0, x 1, x 2] := by
  ext i; fin_cases i <;> rfl

private def threeCellEquiv (K : ℕ) : (Fin (K + 1) × Fin (K + 1) × Fin (K + 1)) ≃ State 3 K where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv := fun ⟨_, _, _⟩ ↦ by simp
  right_inv x := (state_three_eq_vec x).symm

private theorem sum_state_three_eq_triple_sum {K : ℕ} {M : Type*} [AddCommMonoid M]
    (f : State 3 K → M) :
    (∑ x : State 3 K, f x) =
      ∑ u₀ : Fin (K + 1), ∑ u₁ : Fin (K + 1), ∑ u₂ : Fin (K + 1), f ![u₀, u₁, u₂] := by
  rw [← Equiv.sum_comp (threeCellEquiv K), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private theorem sum_state_three_pair {K : ℕ} (f : State 3 K → ℝ) :
    (∑ x : State 3 K, f x) =
      (∑ u₂ : Fin (K + 1), f ![0, 0, u₂]) +
        (∑ k₂ : Fin K, ∑ u₂ : Fin (K + 1), f ![0, k₂.succ, u₂]) +
        (∑ k₁ : Fin K, ∑ u₂ : Fin (K + 1), f ![k₁.succ, 0, u₂]) +
        ∑ k₁ : Fin K, ∑ k₂ : Fin K, ∑ u₂ : Fin (K + 1), f ![k₁.succ, k₂.succ, u₂] := by
  rw [sum_state_three_eq_triple_sum, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h3 : (∑ k₁ : Fin K, ∑ u₁ : Fin (K + 1), ∑ u₂ : Fin (K + 1), f ![k₁.succ, u₁, u₂]) =
      (∑ k₁ : Fin K, ∑ u₂ : Fin (K + 1), f ![k₁.succ, 0, u₂]) +
        ∑ k₁ : Fin K, ∑ k₂ : Fin K, ∑ u₂ : Fin (K + 1), f ![k₁.succ, k₂.succ, u₂] := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ Fin.sum_univ_succ _
  rw [h3]; ring

private theorem zero_eq_succ_three_iff {K : ℕ} (k : Fin K) :
    ((0 : Fin (K + 1)) = k.succ) ↔ False := iff_false_intro (Fin.succ_ne_zero k).symm

attribute [local simp] zero_eq_succ_three_iff

private theorem vec_three_eq_iff {K : ℕ} {u₀ u₁ u₂ v₀ v₁ v₂ : Fin (K + 1)} :
    (![u₀, u₁, u₂] : State 3 K) = ![v₀, v₁, v₂] ↔ u₀ = v₀ ∧ u₁ = v₁ ∧ u₂ = v₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, ?_⟩; rintro ⟨rfl, rfl, rfl⟩; rfl

private def stepChoiceThreeEquiv (K : ℕ) : (Fin (K + 1) × Bool × Bool × Bool) ≃ StepChoice 3 K where
  toFun t := (t.1, ![t.2.1, t.2.2.1], t.2.2.2)
  invFun c := (c.1, c.2.1 0, c.2.1 1, c.2.2)
  left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext (by ext i; fin_cases i <;> rfl) rfl)

private theorem sum_stepChoice_three {K : ℕ} (g : StepChoice 3 K → ℝ) :
    ∑ c : StepChoice 3 K, g c =
      ∑ arr : Fin (K + 1), ∑ h₀ : Bool, ∑ h₁ : Bool, ∑ e : Bool, g (arr, ![h₀, h₁], e) := by
  rw [← Equiv.sum_comp (stepChoiceThreeEquiv K), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private theorem nextState_three_eq {K : ℕ} (u₀ u₁ u₂ arr : Fin (K + 1)) (h₀ h₁ e : Bool) :
    nextState (![u₀, u₁, u₂] : State 3 K) (arr, ![h₀, h₁], e) =
      ![if u₀ = 0 then arr else if u₁ = 0 ∧ h₀ = true then 0 else u₀,
        if u₁ = 0 then (if h₀ = true then u₀ else 0) else if u₂ = 0 ∧ h₁ = true then 0 else u₁,
        if u₂ = 0 then (if h₁ = true then u₁ else 0) else if e = true then 0 else u₂] := by
  ext j; fin_cases j <;> simp [nextState_apply]

private theorem choiceWeight_three_eq {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (u₀ u₁ u₂ arr : Fin (K + 1)) (h₀ h₁ e : Bool) :
    choiceWeight α a p β (![u₀, u₁, u₂] : State 3 K) (arr, ![h₀, h₁], e) =
      (if u₀ = 0 then Fin.cases (1 - α) (fun k ↦ α * a k) arr else if arr = 0 then 1 else 0) *
      ((if u₁ = 0 then Fin.cases (if h₀ then 0 else 1) (fun k ↦ if h₀ then p k else 1 - p k) u₀
        else if h₀ then 0 else 1) *
       (if u₂ = 0 then Fin.cases (if h₁ then 0 else 1) (fun k ↦ if h₁ then p k else 1 - p k) u₁
        else if h₁ then 0 else 1)) *
      Fin.cases (if e then 0 else 1) (fun k ↦ if e then β k else 1 - β k) u₂ := by
  rw [choiceWeight_def, Fin.prod_univ_two, arrivalWeight_def, hopWeight_def, hopWeight_def,
    exitWeight_def]; rfl

private def exitTransFactor {K : ℕ} (β : Fin K → ℝ) (u₂ v₂ : Fin (K + 1)) : ℝ :=
  Fin.cases (if v₂ = 0 then 1 else 0)
    (fun k₃ ↦ if v₂ = 0 then β k₃ else if v₂ = k₃.succ then 1 - β k₃ else 0) u₂

@[simp] private theorem exitTransFactor_zero {K : ℕ} (β : Fin K → ℝ) (v₂ : Fin (K + 1)) :
    exitTransFactor β 0 v₂ = if v₂ = 0 then 1 else 0 := rfl

@[simp] private theorem exitTransFactor_succ {K : ℕ} (β : Fin K → ℝ) (k₃ : Fin K)
    (v₂ : Fin (K + 1)) :
    exitTransFactor β k₃.succ v₂ =
      if v₂ = 0 then β k₃ else if v₂ = k₃.succ then 1 - β k₃ else 0 := rfl

private def rightPairFactor {K : ℕ} (p β : Fin K → ℝ) (k₂ : Fin K)
    (u₂ v₁ v₂ : Fin (K + 1)) : ℝ :=
  Fin.cases
    (if v₁ = k₂.succ ∧ v₂ = 0 then 1 - p k₂ else if v₁ = 0 ∧ v₂ = k₂.succ then p k₂ else 0)
    (fun k₃ ↦ if v₁ = k₂.succ then
      if v₂ = 0 then β k₃ else if v₂ = k₃.succ then 1 - β k₃ else 0 else 0) u₂

@[simp] private theorem rightPairFactor_zero {K : ℕ} (p β : Fin K → ℝ) (k₂ : Fin K)
    (v₁ v₂ : Fin (K + 1)) :
    rightPairFactor p β k₂ 0 v₁ v₂ =
      if v₁ = k₂.succ ∧ v₂ = 0 then 1 - p k₂
      else if v₁ = 0 ∧ v₂ = k₂.succ then p k₂ else 0 := rfl

@[simp] private theorem rightPairFactor_succ {K : ℕ} (p β : Fin K → ℝ) (k₂ k₃ : Fin K)
    (v₁ v₂ : Fin (K + 1)) :
    rightPairFactor p β k₂ k₃.succ v₁ v₂ =
      if v₁ = k₂.succ then if v₂ = 0 then β k₃ else if v₂ = k₃.succ then 1 - β k₃ else 0
      else 0 := rfl

private theorem transitionMatrix_threeCell_zero_zero {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (u₂ v₀ v₁ v₂ : Fin (K + 1)) :
    transitionMatrix 3 α a p β ![0, 0, u₂] ![v₀, v₁, v₂] =
      (Fin.cases (1 - α) (fun k₁ ↦ α * a k₁) v₀) *
        (if v₁ = 0 then exitTransFactor β u₂ v₂ else 0) := by
  rw [transitionMatrix_apply, sum_stepChoice_three]
  simp_rw [Fintype.sum_bool, nextState_three_eq, choiceWeight_three_eq, vec_three_eq_iff]
  refine Fin.cases ?_ (fun k₃ ↦ ?_) u₂ <;> by_cases hv₁ : v₁ = 0
  · subst hv₁; by_cases hv₂ : v₂ = 0
    · subst hv₂; simp
    · simp [hv₂, Ne.symm hv₂]
  · simp [hv₁, Ne.symm hv₁]
  · subst hv₁; by_cases hv₂0 : v₂ = 0
    · subst hv₂0; simp
    · by_cases hv₂k : v₂ = k₃.succ
      · subst hv₂k; simp
      · simp [hv₂0, Ne.symm hv₂0, hv₂k, Ne.symm hv₂k]
  · simp [hv₁, Ne.symm hv₁]

private theorem transitionMatrix_threeCell_zero_succ {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k₂ : Fin K) (u₂ v₀ v₁ v₂ : Fin (K + 1)) :
    transitionMatrix 3 α a p β ![0, k₂.succ, u₂] ![v₀, v₁, v₂] =
      (Fin.cases (1 - α) (fun k₁ ↦ α * a k₁) v₀) * rightPairFactor p β k₂ u₂ v₁ v₂ := by
  rw [transitionMatrix_apply, sum_stepChoice_three]
  simp_rw [Fintype.sum_bool, nextState_three_eq, choiceWeight_three_eq, vec_three_eq_iff]
  refine Fin.cases ?_ (fun k₃ ↦ ?_) u₂
  · by_cases hstay : v₁ = k₂.succ ∧ v₂ = 0
    · rcases hstay with ⟨rfl, rfl⟩; simp
    · by_cases hhop : v₁ = 0 ∧ v₂ = k₂.succ
      · rcases hhop with ⟨rfl, rfl⟩; simp
      · have h1 : ¬ ((0 : Fin (K + 1)) = v₁ ∧ k₂.succ = v₂) :=
          fun ⟨h0, hk⟩ ↦ hhop ⟨h0.symm, hk.symm⟩
        have h2 : ¬ (k₂.succ = v₁ ∧ (0 : Fin (K + 1)) = v₂) :=
          fun ⟨hk, h0⟩ ↦ hstay ⟨hk.symm, h0.symm⟩
        simp [hstay, hhop, h1, h2]
  · by_cases hv₁ : v₁ = k₂.succ
    · subst hv₁; by_cases hv₂0 : v₂ = 0
      · subst hv₂0; simp
      · by_cases hv₂k : v₂ = k₃.succ
        · subst hv₂k; simp
        · simp [hv₂0, Ne.symm hv₂0, hv₂k, Ne.symm hv₂k]
    · simp [hv₁, Ne.symm hv₁]

private theorem transitionMatrix_threeCell_succ_zero {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k₁ : Fin K) (u₂ v₀ v₁ v₂ : Fin (K + 1)) :
    transitionMatrix 3 α a p β ![k₁.succ, 0, u₂] ![v₀, v₁, v₂] =
      (if v₀ = k₁.succ ∧ v₁ = 0 then 1 - p k₁
       else if v₀ = 0 ∧ v₁ = k₁.succ then p k₁ else 0) * exitTransFactor β u₂ v₂ := by
  rw [transitionMatrix_apply, sum_stepChoice_three]
  simp_rw [Fintype.sum_bool, nextState_three_eq, choiceWeight_three_eq, vec_three_eq_iff]
  rw [Fin.sum_univ_succ]; refine Fin.cases ?_ (fun k₃ ↦ ?_) u₂
  · by_cases hv₂ : v₂ = 0
    · subst hv₂; by_cases hstay : v₀ = k₁.succ ∧ v₁ = 0
      · rcases hstay with ⟨rfl, rfl⟩; simp
      · by_cases hhop : v₀ = 0 ∧ v₁ = k₁.succ
        · rcases hhop with ⟨rfl, rfl⟩; simp
        · have h1 : ¬ ((0 : Fin (K + 1)) = v₀ ∧ k₁.succ = v₁) :=
            fun ⟨h0, hk⟩ ↦ hhop ⟨h0.symm, hk.symm⟩
          have h2 : ¬ (k₁.succ = v₀ ∧ (0 : Fin (K + 1)) = v₁) :=
            fun ⟨hk, h0⟩ ↦ hstay ⟨hk.symm, h0.symm⟩
          simp [hstay, hhop, h1, h2]
    · simp [hv₂, Ne.symm hv₂]
  · by_cases hstay : v₀ = k₁.succ ∧ v₁ = 0
    · rcases hstay with ⟨rfl, rfl⟩; by_cases hv₂0 : v₂ = 0
      · subst hv₂0; simp
      · by_cases hv₂k : v₂ = k₃.succ
        · subst hv₂k; simp
        · simp [hv₂0, Ne.symm hv₂0, hv₂k, Ne.symm hv₂k]
    · by_cases hhop : v₀ = 0 ∧ v₁ = k₁.succ
      · rcases hhop with ⟨rfl, rfl⟩; by_cases hv₂0 : v₂ = 0
        · subst hv₂0; simp
        · by_cases hv₂k : v₂ = k₃.succ
          · subst hv₂k; simp
          · simp [hv₂0, Ne.symm hv₂0, hv₂k, Ne.symm hv₂k]
      · have h1a : ∀ P : Prop, ¬ ((0 : Fin (K + 1)) = v₀ ∧ k₁.succ = v₁ ∧ P) :=
          fun _ ⟨h0, hk, _⟩ ↦ hhop ⟨h0.symm, hk.symm⟩
        have h2a : ∀ P : Prop, ¬ (k₁.succ = v₀ ∧ (0 : Fin (K + 1)) = v₁ ∧ P) :=
          fun _ ⟨hk, h0, _⟩ ↦ hstay ⟨hk.symm, h0.symm⟩
        simp [hstay, hhop, h1a, h2a]

private theorem transitionMatrix_threeCell_succ_succ {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (k₁ k₂ : Fin K) (u₂ v₀ v₁ v₂ : Fin (K + 1)) :
    transitionMatrix 3 α a p β ![k₁.succ, k₂.succ, u₂] ![v₀, v₁, v₂] =
      if v₀ = k₁.succ then rightPairFactor p β k₂ u₂ v₁ v₂ else 0 := by
  rw [transitionMatrix_apply, sum_stepChoice_three]
  simp_rw [Fintype.sum_bool, nextState_three_eq, choiceWeight_three_eq, vec_three_eq_iff]
  rw [Fin.sum_univ_succ]; by_cases hv₀ : v₀ = k₁.succ
  · subst hv₀; refine Fin.cases ?_ (fun k₃ ↦ ?_) u₂
    · by_cases hstay : v₁ = k₂.succ ∧ v₂ = 0
      · rcases hstay with ⟨rfl, rfl⟩; simp
      · by_cases hhop : v₁ = 0 ∧ v₂ = k₂.succ
        · rcases hhop with ⟨rfl, rfl⟩; simp
        · have h1 : ¬ ((0 : Fin (K + 1)) = v₁ ∧ k₂.succ = v₂) :=
            fun ⟨h0, hk⟩ ↦ hhop ⟨h0.symm, hk.symm⟩
          have h2 : ¬ (k₂.succ = v₁ ∧ (0 : Fin (K + 1)) = v₂) :=
            fun ⟨hk, h0⟩ ↦ hstay ⟨hk.symm, h0.symm⟩
          simp [hstay, hhop, h1, h2]
    · by_cases hv₁ : v₁ = k₂.succ
      · subst hv₁; by_cases hv₂0 : v₂ = 0
        · subst hv₂0; simp
        · by_cases hv₂k : v₂ = k₃.succ
          · subst hv₂k; simp
          · simp [hv₂0, Ne.symm hv₂0, hv₂k, Ne.symm hv₂k]
      · simp [hv₁, Ne.symm hv₁]
  · refine Fin.cases ?_ (fun k₃ ↦ ?_) u₂ <;> simp [hv₀, Ne.symm hv₀]

private noncomputable def exitPush {K : ℕ} (β : Fin K → ℝ) (g : Fin (K + 1) → ℝ)
    (v₂ : Fin (K + 1)) : ℝ :=
  Fin.cases (g 0 + ∑ k₃ : Fin K, β k₃ * g k₃.succ) (fun k₃ ↦ (1 - β k₃) * g k₃.succ) v₂

private noncomputable def rightPush {K : ℕ} (p β : Fin K → ℝ)
    (h : Fin K → Fin (K + 1) → ℝ) (v₁ v₂ : Fin (K + 1)) : ℝ :=
  Fin.cases (Fin.cases 0 (fun k₃ ↦ p k₃ * h k₃ 0) v₂)
    (fun k₂ ↦ Fin.cases ((1 - p k₂) * h k₂ 0 + ∑ k₃ : Fin K, β k₃ * h k₂ k₃.succ)
      (fun k₃ ↦ (1 - β k₃) * h k₂ k₃.succ) v₂) v₁

private theorem sum_mul_exitTransFactor {K : ℕ} (β : Fin K → ℝ) (g : Fin (K + 1) → ℝ)
    (v₂ : Fin (K + 1)) :
    (∑ u₂ : Fin (K + 1), g u₂ * exitTransFactor β u₂ v₂) = exitPush β g v₂ := by
  rw [Fin.sum_univ_succ, exitPush]; refine Fin.cases ?_ (fun k₃ ↦ ?_) v₂
  · simp only [exitTransFactor_zero, exitTransFactor_succ, ↓reduceIte, Fin.cases_zero, mul_one]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hsum : (∑ k : Fin K, g k.succ * exitTransFactor β k.succ k₃.succ) =
        (1 - β k₃) * g k₃.succ := by
      rw [Finset.sum_eq_single k₃]
      exacts [by simp; ring, fun _ _ hk ↦ by simp [Ne.symm hk],
        fun h ↦ absurd (Finset.mem_univ k₃) h]
    rw [hsum]; simp

private theorem sum_mul_rightPairFactor {K : ℕ} (p β : Fin K → ℝ)
    (h : Fin K → Fin (K + 1) → ℝ) (v₁ v₂ : Fin (K + 1)) :
    (∑ k₂ : Fin K, ∑ u₂ : Fin (K + 1), h k₂ u₂ * rightPairFactor p β k₂ u₂ v₁ v₂) =
      rightPush p β h v₁ v₂ := by
  simp_rw [Fin.sum_univ_succ]; rw [rightPush]; refine Fin.cases ?_ (fun k₂ ↦ ?_) v₁
  · refine Fin.cases (by simp) (fun k₃ ↦ ?_) v₂
    simp only [Fin.cases_zero, Fin.cases_succ]; rw [Finset.sum_eq_single k₃]
    · have ht : (∑ k : Fin K, h k₃ k.succ * rightPairFactor p β k₃ k.succ 0 k₃.succ) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [ht]; simp; ring
    · intro k _ hk
      have ht : (∑ k' : Fin K, h k k'.succ * rightPairFactor p β k k'.succ 0 k₃.succ) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [ht]; simp [Ne.symm hk]
    · intro habs; exact absurd (Finset.mem_univ k₃) habs
  · simp only [Fin.cases_succ]; rw [Finset.sum_eq_single k₂]
    · refine Fin.cases ?_ (fun k₃ ↦ ?_) v₂
      · simp only [rightPairFactor_zero, rightPairFactor_succ, ↓reduceIte, and_true, Fin.cases_zero]
        congr 1; exacts [by ring, Finset.sum_congr rfl fun _ _ ↦ by ring]
      · have ht : (∑ k : Fin K, h k₂ k.succ * rightPairFactor p β k₂ k.succ k₂.succ k₃.succ) =
            (1 - β k₃) * h k₂ k₃.succ := by
          rw [Finset.sum_eq_single k₃]
          exacts [by simp; ring, fun _ _ hk ↦ by simp [Ne.symm hk],
            fun habs ↦ absurd (Finset.mem_univ k₃) habs]
        rw [ht]; simp
    · intro k _ hk
      have hne : k₂.succ ≠ k.succ := fun h' ↦ hk (Fin.succ_inj.mp h').symm
      have h0 : rightPairFactor p β k 0 k₂.succ v₂ = 0 := by simp [hne]
      have hs : ∀ k₃ : Fin K, rightPairFactor p β k k₃.succ k₂.succ v₂ = 0 := fun _ ↦ by simp [hne]
      simp_rw [h0, hs, mul_zero, Finset.sum_const_zero, add_zero]
    · intro habs; exact absurd (Finset.mem_univ k₂) habs

private theorem sum_hopZeroFactor_mul {K : ℕ} (p : Fin K → ℝ) (E : Fin K → ℝ)
    (v₀ v₁ : Fin (K + 1)) :
    (∑ k₁ : Fin K,
      (if v₀ = k₁.succ ∧ v₁ = 0 then 1 - p k₁
       else if v₀ = 0 ∧ v₁ = k₁.succ then p k₁ else 0) * E k₁) =
      Fin.cases (Fin.cases 0 (fun k₂ ↦ p k₂ * E k₂) v₁)
        (fun k₁ ↦ Fin.cases ((1 - p k₁) * E k₁) (fun _ ↦ 0) v₁) v₀ := by
  refine Fin.cases ?_ (fun k₁ ↦ ?_) v₀
  · refine Fin.cases (by simp) (fun k₂ ↦ ?_) v₁
    simp only [Fin.cases_zero, Fin.cases_succ]; rw [Finset.sum_eq_single k₂]
    exacts [by simp, fun _ _ hk ↦ by simp [Ne.symm hk],
      fun habs ↦ absurd (Finset.mem_univ k₂) habs]
  · refine Fin.cases ?_ (fun _ ↦ by simp) v₁
    simp only [Fin.cases_succ, Fin.cases_zero]; rw [Finset.sum_eq_single k₁]
    exacts [by simp, fun _ _ hk ↦ by simp [Ne.symm hk],
      fun habs ↦ absurd (Finset.mem_univ k₁) habs]

private theorem vecMul_threeCell_eq {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (π : State 3 K → ℝ) (v₀ v₁ v₂ : Fin (K + 1)) :
    (π ᵥ* transitionMatrix 3 α a p β) ![v₀, v₁, v₂] =
      (Fin.cases (1 - α) (fun k₁ ↦ α * a k₁) v₀) *
          Fin.cases (exitPush β (fun u₂ ↦ π ![0, 0, u₂]) v₂) (fun _ ↦ 0) v₁ +
        (Fin.cases (1 - α) (fun k₁ ↦ α * a k₁) v₀) *
          rightPush p β (fun k₂ u₂ ↦ π ![0, k₂.succ, u₂]) v₁ v₂ +
        Fin.cases (Fin.cases 0 (fun k₂ ↦ p k₂ * exitPush β (fun u₂ ↦ π ![k₂.succ, 0, u₂]) v₂) v₁)
          (fun k₁ ↦ Fin.cases ((1 - p k₁) * exitPush β (fun u₂ ↦ π ![k₁.succ, 0, u₂]) v₂)
            (fun _ ↦ 0) v₁) v₀ +
        Fin.cases 0 (fun k₁ ↦ rightPush p β (fun k₂ u₂ ↦ π ![k₁.succ, k₂.succ, u₂]) v₁ v₂) v₀ := by
  simp only [Matrix.vecMul, dotProduct]; rw [sum_state_three_pair]
  simp only [transitionMatrix_threeCell_zero_zero, transitionMatrix_threeCell_zero_succ,
    transitionMatrix_threeCell_succ_zero, transitionMatrix_threeCell_succ_succ]
  let arr : ℝ := Fin.cases (1 - α) (fun k₁ ↦ α * a k₁) v₀
  have hb1 :
      (∑ u₂ : Fin (K + 1), π ![0, 0, u₂] * (arr * if v₁ = 0 then exitTransFactor β u₂ v₂ else 0)) =
      arr * Fin.cases (exitPush β (fun u₂ ↦ π ![0, 0, u₂]) v₂) (fun _ ↦ 0) v₁ := by
    refine Fin.cases ?_ (fun _ ↦ by simp) v₁
    simp only [↓reduceIte, Fin.cases_zero]
    rw [← sum_mul_exitTransFactor β (fun u₂ ↦ π ![0, 0, u₂]) v₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb2 :
      (∑ k₂ : Fin K, ∑ u₂ : Fin (K + 1),
        π ![0, k₂.succ, u₂] * (arr * rightPairFactor p β k₂ u₂ v₁ v₂)) =
      arr * (∑ k₂ : Fin K, ∑ u₂ : Fin (K + 1),
        π ![0, k₂.succ, u₂] * rightPairFactor p β k₂ u₂ v₁ v₂) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb3 : (∑ k₁ : Fin K, ∑ u₂ : Fin (K + 1), π ![k₁.succ, 0, u₂] *
        ((if v₀ = k₁.succ ∧ v₁ = 0 then 1 - p k₁ else if v₀ = 0 ∧ v₁ = k₁.succ then p k₁ else 0) *
          exitTransFactor β u₂ v₂)) =
      ∑ k₁ : Fin K,
        (if v₀ = k₁.succ ∧ v₁ = 0 then 1 - p k₁ else if v₀ = 0 ∧ v₁ = k₁.succ then p k₁ else 0) *
          (∑ u₂ : Fin (K + 1), π ![k₁.succ, 0, u₂] * exitTransFactor β u₂ v₂) := by
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hb4 : (∑ k₁ : Fin K, ∑ k₂ : Fin K, ∑ u₂ : Fin (K + 1),
        π ![k₁.succ, k₂.succ, u₂] * if v₀ = k₁.succ then rightPairFactor p β k₂ u₂ v₁ v₂ else 0) =
      Fin.cases 0 (fun k₁ ↦ ∑ k₂ : Fin K, ∑ u₂ : Fin (K + 1),
        π ![k₁.succ, k₂.succ, u₂] * rightPairFactor p β k₂ u₂ v₁ v₂) v₀ := by
    refine Fin.cases (by simp) (fun k₁ ↦ ?_) v₀
    simp only [Fin.succ_inj, Fin.cases_succ]; rw [Finset.sum_eq_single k₁]
    exacts [by simp,
      fun _ _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk],
      fun habs ↦ absurd (Finset.mem_univ k₁) habs]
  rw [hb1, hb2, sum_mul_rightPairFactor, hb3]; simp_rw [sum_mul_exitTransFactor]
  rw [sum_hopZeroFactor_mul, hb4]; congr 1
  refine Fin.cases rfl (fun k₁ ↦ ?_) v₀
  simp only [Fin.cases_succ]; exact sum_mul_rightPairFactor p β _ v₁ v₂

/-- Exact eight-family characterization of stationarity $\pi Q = \pi$ on `State 3 K` for arbitrary
number of particle types $K$, arrival rate $\alpha$, arrival weights $a$, hop rates $p$, and exit
rates $\beta$. -/
theorem vecMul_transitionMatrix_threeCell_iff {K : ℕ} (α : ℝ) (a p β : Fin K → ℝ)
    (π : State 3 K → ℝ) :
    π ᵥ* transitionMatrix 3 α a p β = π ↔
      ((1 - α) * π ![0, 0, 0] + (1 - α) * (∑ k₃ : Fin K, β k₃ * π ![0, 0, k₃.succ]) =
        π ![0, 0, 0]) ∧
      (∀ k₃ : Fin K,
        (1 - α) * (1 - β k₃) * π ![0, 0, k₃.succ] + (1 - α) * p k₃ * π ![0, k₃.succ, 0] =
          π ![0, 0, k₃.succ]) ∧
      (∀ k₂ : Fin K,
        (1 - α) * (1 - p k₂) * π ![0, k₂.succ, 0] +
          (1 - α) * (∑ k₃ : Fin K, β k₃ * π ![0, k₂.succ, k₃.succ]) + p k₂ * π ![k₂.succ, 0, 0] +
          (∑ k₃ : Fin K, p k₂ * β k₃ * π ![k₂.succ, 0, k₃.succ]) = π ![0, k₂.succ, 0]) ∧
      (∀ k₂ k₃ : Fin K,
        (1 - α) * (1 - β k₃) * π ![0, k₂.succ, k₃.succ] +
          p k₂ * (1 - β k₃) * π ![k₂.succ, 0, k₃.succ] = π ![0, k₂.succ, k₃.succ]) ∧
      (∀ k₁ : Fin K,
        α * a k₁ * π ![0, 0, 0] + α * a k₁ * (∑ k₃ : Fin K, β k₃ * π ![0, 0, k₃.succ]) +
          (1 - p k₁) * π ![k₁.succ, 0, 0] +
          (∑ k₃ : Fin K, (1 - p k₁) * β k₃ * π ![k₁.succ, 0, k₃.succ]) = π ![k₁.succ, 0, 0]) ∧
      (∀ k₁ k₃ : Fin K,
        α * a k₁ * (1 - β k₃) * π ![0, 0, k₃.succ] + α * a k₁ * p k₃ * π ![0, k₃.succ, 0] +
          (1 - p k₁) * (1 - β k₃) * π ![k₁.succ, 0, k₃.succ] + p k₃ * π ![k₁.succ, k₃.succ, 0] =
          π ![k₁.succ, 0, k₃.succ]) ∧
      (∀ k₁ k₂ : Fin K,
        α * a k₁ * (1 - p k₂) * π ![0, k₂.succ, 0] +
          α * a k₁ * (∑ k₃ : Fin K, β k₃ * π ![0, k₂.succ, k₃.succ]) +
          (1 - p k₂) * π ![k₁.succ, k₂.succ, 0] +
          (∑ k₃ : Fin K, β k₃ * π ![k₁.succ, k₂.succ, k₃.succ]) = π ![k₁.succ, k₂.succ, 0]) ∧
      (∀ k₁ k₂ k₃ : Fin K,
        α * a k₁ * (1 - β k₃) * π ![0, k₂.succ, k₃.succ] +
          (1 - β k₃) * π ![k₁.succ, k₂.succ, k₃.succ] = π ![k₁.succ, k₂.succ, k₃.succ]) := by
  constructor
  · intro h
    refine ⟨?_, fun k₃ ↦ ?_, fun k₂ ↦ ?_, fun k₂ k₃ ↦ ?_,
      fun k₁ ↦ ?_, fun k₁ k₃ ↦ ?_, fun k₁ k₂ ↦ ?_, fun k₁ k₂ k₃ ↦ ?_⟩
    · refine Eq.trans ?_ (congrFun h ![0, 0, 0])
      rw [vecMul_threeCell_eq]; simp only [exitPush, rightPush, Fin.cases_zero]; ring
    · refine Eq.trans ?_ (congrFun h ![0, 0, k₃.succ])
      rw [vecMul_threeCell_eq]; simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ]
      ring
    · refine Eq.trans ?_ (congrFun h ![0, k₂.succ, 0]); rw [vecMul_threeCell_eq]
      simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ, mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc]; ring
    · refine Eq.trans ?_ (congrFun h ![0, k₂.succ, k₃.succ])
      rw [vecMul_threeCell_eq]; simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ]
      ring
    · refine Eq.trans ?_ (congrFun h ![k₁.succ, 0, 0]); rw [vecMul_threeCell_eq]
      simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ, mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc]; ring
    · refine Eq.trans ?_ (congrFun h ![k₁.succ, 0, k₃.succ])
      rw [vecMul_threeCell_eq]; simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ]
      ring
    · refine Eq.trans ?_ (congrFun h ![k₁.succ, k₂.succ, 0])
      rw [vecMul_threeCell_eq]; simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ]
      ring
    · refine Eq.trans ?_ (congrFun h ![k₁.succ, k₂.succ, k₃.succ])
      rw [vecMul_threeCell_eq]; simp only [rightPush, Fin.cases_succ]; ring
  · rintro ⟨h000, h00s, h0s0, h0ss, hs00, hs0s, hss0, hsss⟩
    ext y; rw [state_three_eq_vec y]
    refine Fin.cases ?_ (fun k₁ ↦ ?_) (y 0)
    · refine Fin.cases ?_ (fun k₂ ↦ ?_) (y 1)
      · refine Fin.cases ?_ (fun k₃ ↦ ?_) (y 2)
        · rw [vecMul_threeCell_eq, ← h000]; simp only [exitPush, rightPush, Fin.cases_zero]; ring
        · rw [vecMul_threeCell_eq, ← h00s k₃]
          simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ]; ring
      · refine Fin.cases ?_ (fun k₃ ↦ ?_) (y 2)
        · rw [vecMul_threeCell_eq, ← h0s0 k₂]
          simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ, mul_add, Finset.mul_sum]
          simp_rw [← mul_assoc]; ring
        · rw [vecMul_threeCell_eq, ← h0ss k₂ k₃]
          simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ]; ring
    · refine Fin.cases ?_ (fun k₂ ↦ ?_) (y 1)
      · refine Fin.cases ?_ (fun k₃ ↦ ?_) (y 2)
        · rw [vecMul_threeCell_eq, ← hs00 k₁]
          simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ, mul_add, Finset.mul_sum]
          simp_rw [← mul_assoc]; ring
        · rw [vecMul_threeCell_eq, ← hs0s k₁ k₃]
          simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ]; ring
      · refine Fin.cases ?_ (fun k₃ ↦ ?_) (y 2)
        · rw [vecMul_threeCell_eq, ← hss0 k₁ k₂]
          simp only [exitPush, rightPush, Fin.cases_zero, Fin.cases_succ]; ring
        · rw [vecMul_threeCell_eq, ← hsss k₁ k₂ k₃]; simp only [rightPush, Fin.cases_succ]; ring

/-- Explicit eight-state stationary probability distribution of the auxiliary single-type
three-cell exclusion process $S^*$ at $\alpha = 1/5$, $p^* = 1/2$, and $\beta^* = 1/4$. -/
noncomputable def threeCellBenchmarkAuxDist (x : State 3 1) : ℝ :=
  (![![![5 / 31, 5 / 31], ![5 / 31, 15 / 124]],
     ![![7 / 62, 4 / 31], ![5 / 62, 9 / 124]]] : Fin 2 → Fin 2 → Fin 2 → ℝ) (x 0) (x 1) (x 2)

/-- Unfolding formula for `threeCellBenchmarkAuxDist`. -/
theorem threeCellBenchmarkAuxDist_def (x : State 3 1) :
    threeCellBenchmarkAuxDist x =
      (![![![5 / 31, 5 / 31], ![5 / 31, 15 / 124]],
         ![![7 / 62, 4 / 31], ![5 / 62, 9 / 124]]] :
        Fin 2 → Fin 2 → Fin 2 → ℝ) (x 0) (x 1) (x 2) := rfl

/-- Explicit $27$-state stationary probability distribution of the three-cell, two-type exclusion
process $S$ ($N = 3, K = 2$) at $\alpha = 1/5$, $a = (2/5, 3/5)$, $p = (2/5, 3/5)$, and
$\beta = (1/5, 3/10)$. -/
noncomputable def threeCellBenchmarkDist (x : State 3 2) : ℝ :=
  (![![![4726866260 / 28924174769, 13647881200 / 202469223383, 18474799050 / 202469223383],
       ![15353866350 / 202469223383, 684591904 / 28924174769, 568319064 / 28924174769],
       ![33870464925 / 404938446766, 1177900776 / 28924174769, 2060156607 / 57848349538]],
     ![![12702543695 / 202469223383, 770165892 / 28924174769, 6251509704 / 202469223383],
       ![17982696586 / 1012346116915, 5476735232 / 723104369225, 378879376 / 103300624175],
       ![14819964361 / 1012346116915, 9423206208 / 723104369225, 686718869 / 103300624175]],
     ![![10607328010 / 202469223383, 883425582 / 28924174769, 7553907559 / 202469223383],
       ![26974044879 / 1012346116915, 8215102848 / 723104369225, 568319064 / 103300624175],
       ![44459893083 / 2024692233830, 14134809312 / 723104369225, 2060156607 / 206601248350]]] :
    Fin 3 → Fin 3 → Fin 3 → ℝ) (x 0) (x 1) (x 2)

/-- Unfolding formula for `threeCellBenchmarkDist`. -/
theorem threeCellBenchmarkDist_def (x : State 3 2) :
    threeCellBenchmarkDist x =
      (![![![4726866260 / 28924174769, 13647881200 / 202469223383, 18474799050 / 202469223383],
           ![15353866350 / 202469223383, 684591904 / 28924174769, 568319064 / 28924174769],
           ![33870464925 / 404938446766, 1177900776 / 28924174769, 2060156607 / 57848349538]],
         ![![12702543695 / 202469223383, 770165892 / 28924174769, 6251509704 / 202469223383],
           ![17982696586 / 1012346116915, 5476735232 / 723104369225, 378879376 / 103300624175],
           ![14819964361 / 1012346116915, 9423206208 / 723104369225, 686718869 / 103300624175]],
         ![![10607328010 / 202469223383, 883425582 / 28924174769, 7553907559 / 202469223383],
           ![26974044879 / 1012346116915, 8215102848 / 723104369225, 568319064 / 103300624175],
           ![44459893083 / 2024692233830, 14134809312 / 723104369225,
             2060156607 / 206601248350]]] :
        Fin 3 → Fin 3 → Fin 3 → ℝ) (x 0) (x 1) (x 2) := rfl

private theorem sum_state_three_one (f : State 3 1 → ℝ) :
    (∑ x : State 3 1, f x) = ∑ u₀ : Fin 2, ∑ u₁ : Fin 2, ∑ u₂ : Fin 2, f ![u₀, u₁, u₂] :=
  sum_state_three_eq_triple_sum f

private theorem sum_state_three_two (f : State 3 2 → ℝ) :
    (∑ x : State 3 2, f x) = ∑ u₀ : Fin 3, ∑ u₁ : Fin 3, ∑ u₂ : Fin 3, f ![u₀, u₁, u₂] :=
  sum_state_three_eq_triple_sum f

private theorem isProbDist_threeCellBenchmarkAuxDist : IsProbDist threeCellBenchmarkAuxDist := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · rw [threeCellBenchmarkAuxDist_def]; generalize x 0 = u₀, x 1 = u₁, x 2 = u₂
    fin_cases u₀ <;> fin_cases u₁ <;> fin_cases u₂ <;> norm_num
  · rw [sum_state_three_one]
    simp only [Fin.sum_univ_two, threeCellBenchmarkAuxDist_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private theorem threeCellBenchmarkAuxDist_vecMul :
    threeCellBenchmarkAuxDist ᵥ*
      transitionMatrix 3 (1 / 5) (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) =
      threeCellBenchmarkAuxDist := by
  rw [vecMul_transitionMatrix_threeCell_iff]
  simp only [Fin.sum_univ_one, Fin.forall_fin_one, threeCellBenchmarkAuxDist_def, Fin.isValue,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private theorem isProbDist_threeCellBenchmarkDist : IsProbDist threeCellBenchmarkDist := by
  rw [isProbDist_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · rw [threeCellBenchmarkDist_def]; generalize x 0 = u₀, x 1 = u₁, x 2 = u₂
    fin_cases u₀ <;> fin_cases u₁ <;> fin_cases u₂ <;> norm_num
  · rw [sum_state_three_two]
    simp only [Fin.sum_univ_three, threeCellBenchmarkDist_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num

private theorem threeCellBenchmarkDist_vecMul :
    threeCellBenchmarkDist ᵥ*
      transitionMatrix 3 (1 / 5) (![2 / 5, 3 / 5] : Fin 2 → ℝ)
        ![2 / 5, 3 / 5] ![1 / 5, 3 / 10] = threeCellBenchmarkDist := by
  rw [vecMul_transitionMatrix_threeCell_iff]
  simp only [Fin.sum_univ_two, Fin.forall_fin_two, threeCellBenchmarkDist_def, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; norm_num

/-- Exact and approximate stationary distributions, cell densities, particle flow rates, and
decimal rounding comparisons for the three-cell, two-type benchmark ($N = 3, K = 2$) at
$\alpha = 1/5$, $a = (2/5, 3/5)$, $p = (2/5, 3/5)$, and $\beta = (1/5, 3/10)$. -/
theorem threeCell_approx_benchmark :
    let α : ℝ := 1 / 5
    let a : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let p : Fin 2 → ℝ := ![2 / 5, 3 / 5]
    let β : Fin 2 → ℝ := ![1 / 5, 3 / 10]
    harmonicRate a p = 1 / 2 ∧ harmonicRate a β = 1 / 4 ∧
      stationaryDist 3 α a p β = threeCellBenchmarkDist ∧
      auxStationaryDist 3 α a p β = threeCellBenchmarkAuxDist ∧
      cellDensity 3 α a p β 0 = 80743150168 / 202469223383 ∧
      cellDensity 3 α a p β 1 = 88568050027 / 202469223383 ∧
      cellDensity 3 α a p β 2 = 97380858572 / 202469223383 ∧
      entryFlowRate 3 α a p β = 24345214643 / 202469223383 ∧
      auxCellDensity 3 α a p β 0 = 49 / 124 ∧ auxCellDensity 3 α a p β 1 = 27 / 62 ∧
      auxCellDensity 3 α a p β 2 = 15 / 31 ∧ auxFlowRate 3 α a p β = 15 / 124 ∧
      (cellDensity 3 α a p β 0 ≠ auxCellDensity 3 α a p β 0 ∧
        cellDensity 3 α a p β 1 ≠ auxCellDensity 3 α a p β 1 ∧
        cellDensity 3 α a p β 2 ≠ auxCellDensity 3 α a p β 2 ∧
        entryFlowRate 3 α a p β ≠ auxFlowRate 3 α a p β) ∧
      |cellDensity 3 α a p β 0 - 3988 / 10000| < 5 / 100000 ∧
      |cellDensity 3 α a p β 1 - 4374 / 10000| < 5 / 100000 ∧
      |cellDensity 3 α a p β 2 - 4764 / 10000| > 4 / 1000 ∧
      |cellDensity 3 α a p β 2 - 4810 / 10000| < 5 / 100000 ∧
      |entryFlowRate 3 α a p β - 1202 / 10000| < 5 / 100000 ∧
      |auxCellDensity 3 α a p β 0 - 4012 / 10000| > 6 / 1000 ∧
      |auxCellDensity 3 α a p β 1 - 4415 / 10000| > 6 / 1000 ∧
      |auxCellDensity 3 α a p β 2 - 4839 / 10000| < 5 / 100000 ∧
      |auxFlowRate 3 α a p β - 1198 / 10000| > 1 / 1000 := by
  dsimp only
  let α : ℝ := 1 / 5
  let a : Fin 2 → ℝ := ![2 / 5, 3 / 5]
  let p : Fin 2 → ℝ := ![2 / 5, 3 / 5]
  let β : Fin 2 → ℝ := ![1 / 5, 3 / 10]
  have hα : α ∈ Set.Ico 0 1 := by constructor <;> norm_num [α]
  have ha : IsProbDist a := isProbDist_iff.mpr
    ⟨fun k ↦ by fin_cases k <;> norm_num [a], by rw [Fin.sum_univ_two]; norm_num [a]⟩
  have hp : ∀ k : Fin 2, p k ∈ Set.Ioc 0 1 :=
    fun k ↦ by fin_cases k <;> constructor <;> norm_num [p]
  have hβ : ∀ k : Fin 2, β k ∈ Set.Ioc 0 1 :=
    fun k ↦ by fin_cases k <;> constructor <;> norm_num [β]
  have hpS : harmonicRate a p = 1 / 2 := by rw [harmonicRate_def, Fin.sum_univ_two]; norm_num [a, p]
  have hβS : harmonicRate a β = 1 / 4 := by rw [harmonicRate_def, Fin.sum_univ_two]; norm_num [a, β]
  have huniq := existsUnique_stationaryDist (N := 3) hα ha hp hβ
  have hstat_eq : stationaryDist 3 α a p β = threeCellBenchmarkDist :=
    (eq_stationaryDist_of_stationary huniq isProbDist_threeCellBenchmarkDist
      threeCellBenchmarkDist_vecMul).symm
  have huniq_aux_raw := existsUnique_stationaryDist (N := 3) hα isProbDist_const_one
    (p := fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (β := fun _ : Fin 1 ↦ (1 / 4 : ℝ))
    (fun _ ↦ by constructor <;> norm_num) (fun _ ↦ by constructor <;> norm_num)
  have haux_raw :
      stationaryDist 3 α (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) =
        threeCellBenchmarkAuxDist :=
    (eq_stationaryDist_of_stationary huniq_aux_raw isProbDist_threeCellBenchmarkAuxDist
      threeCellBenchmarkAuxDist_vecMul).symm
  have haux_eq : auxStationaryDist 3 α a p β = threeCellBenchmarkAuxDist := by
    rw [auxStationaryDist_def, hpS, hβS, haux_raw]
  have hρ_sum : ∀ i : Fin 3, cellDensity 3 α a p β i =
      ∑ u₀ : Fin 3, ∑ u₁ : Fin 3, ∑ u₂ : Fin 3,
        if (![u₀, u₁, u₂] : State 3 2) i = 0 then 0 else threeCellBenchmarkDist ![u₀, u₁, u₂] :=
    fun i ↦ by rw [cellDensity_def, hstat_eq, sum_state_three_two]
  have hρS_sum : ∀ i : Fin 3, auxCellDensity 3 α a p β i =
      ∑ u₀ : Fin 2, ∑ u₁ : Fin 2, ∑ u₂ : Fin 2,
        if (![u₀, u₁, u₂] : State 3 1) i = 0 then 0 else threeCellBenchmarkAuxDist ![u₀, u₁, u₂] :=
    fun i ↦ by rw [auxCellDensity_def, hpS, hβS, cellDensity_def, haux_raw, sum_state_three_one]
  have hρ0 : cellDensity 3 α a p β 0 = 80743150168 / 202469223383 := by
    rw [hρ_sum 0]; simp only [Fin.sum_univ_three, threeCellBenchmarkDist_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hρ1 : cellDensity 3 α a p β 1 = 88568050027 / 202469223383 := by
    rw [hρ_sum 1]; simp only [Fin.sum_univ_three, threeCellBenchmarkDist_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have hρ2 : cellDensity 3 α a p β 2 = 97380858572 / 202469223383 := by
    rw [hρ_sum 2]; simp only [Fin.sum_univ_three, threeCellBenchmarkDist_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num
  have h0_3 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have hJ : entryFlowRate 3 α a p β = 24345214643 / 202469223383 := by
    rw [entryFlowRate_eq_alpha_mul_one_sub_cellDensity (by omega) huniq, h0_3, hρ0]; norm_num [α]
  have hρ0S : auxCellDensity 3 α a p β 0 = 49 / 124 := by
    rw [hρS_sum 0]; simp only [Fin.sum_univ_two, threeCellBenchmarkAuxDist_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hρ1S : auxCellDensity 3 α a p β 1 = 27 / 62 := by
    rw [hρS_sum 1]; simp only [Fin.sum_univ_two, threeCellBenchmarkAuxDist_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hρ2S : auxCellDensity 3 α a p β 2 = 15 / 31 := by
    rw [hρS_sum 2]; simp only [Fin.sum_univ_two, threeCellBenchmarkAuxDist_def, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have hJS : auxFlowRate 3 α a p β = 15 / 124 := by
    rw [auxFlowRate_eq_alpha_mul_one_sub_auxCellDensity (by omega)
      (existsUnique_auxStationaryDist hα ha hp hβ), h0_3, hρ0S]; norm_num [α]
  refine ⟨hpS, hβS, hstat_eq, haux_eq, hρ0, hρ1, hρ2, hJ, hρ0S, hρ1S, hρ2S, hJS, ?_⟩
  rw [hρ0, hρ1, hρ2, hJ, hρ0S, hρ1S, hρ2S, hJS]; norm_num

end Papers.arxiv_2411_12419
