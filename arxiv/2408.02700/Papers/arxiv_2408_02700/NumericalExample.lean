module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Irina Georgescu, "Inventory problems and the parametric measure m_λ", arXiv:2408.02700,
https://arxiv.org/abs/2408.02700. Original paper copyright (c) 2024 Irina Georgescu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2408_02700/README.md. -/

public import Papers.arxiv_2408_02700.InventoryOptimization

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Ten-Item Numerical Inventory Model and Exact Bounds (`arXiv:2408.02700`, Section 6)

This module formalizes Section 6 (`ll. 540–658`) of Irina Georgescu, *Inventory problems and the
parametric measure $m_\lambda$* (`arXiv:2408.02700`,
`manuscript.tex`), covering:

1. The $11 \times 10$ historical demand dataset (`exampleDemandDataset`, `ll. 558–586`), sample
   percentile spread formula Eq. (6.1) (`vercherTrapezoidalParams`, `sampleType7Percentile11`,
   `vercherSampleTrapezoidal11`, `l. 596`), and the printed 10 trapezoidal demand quadruples
   $A_i = (a_i, b_i, \alpha_i, \beta_i)$ (`exampleDemandA`, `exampleDemandB`,
   `exampleDemandAlpha`, `exampleDemandBeta`, `ll. 600–618`), together with exact cellwise
   Type-7 sample-percentile agreement vs. discrepancies (`exampleVercherPercentile_discrepancy`)
   and impossibility of any uniform convex order-statistic weights reproducing all 10 printed
   $b_i$ or $b_i + \beta_i$ values (`not_exists_convexWeights_exampleDemand`,
   `README.md#formalization-notes`, Item 8),
   plus domain well-posedness ($0 < a_i - \alpha_i$, $a_i < b_i$, $0 < \alpha_i$, $0 < \beta_i$).
2. The complete 10-item inventory model (`exampleRevenue`, `exampleFixedCost`, `exampleHoldingCost`,
   `ll. 624–650`), its constructive realization on the 10-dimensional product possibility space
   `Fin 10 → ℝ` (`examplePossibilityMeasure`, `exampleDemandFamily`), global optimality at
   $\lambda \in \{1/3, 1/2, 2/3\}$, and strict monotonic decrease across $\lambda = 1/3 < 1/2 < 2/3$
   for all 10 items (Remark 6.1, `ll. 655–658`).
3. Certified two-decimal-place enclosures for all 30 optimal order quantities $x_i^*(\lambda)$
   (`exampleOptOrder_enclosure`, `exampleItem1Credibilistic_discrepancy`): 29 of the 30 entries in
   Table 3 (`ll. 629–647`) equal the exact two-decimal truncation $\lfloor 100 x_i^*(\lambda)
   \rfloor / 100$, while for Item 1 at $\lambda = 1/2$ the exact value satisfies
   $669.76 < x_1^*(1/2) < 669.77$ rather than the printed `668.76` (`README.md#formalization-notes`,
   Item 9).

## Main declarations

- `Papers.arxiv_2408_02700.exampleDemandDataset`, `ProbabilityTheory.exampleSortedSample`,
  `Papers.arxiv_2408_02700.vercherTrapezoidalParams`, `ProbabilityTheory.sampleType7Percentile11`,
  `Papers.arxiv_2408_02700.vercherSampleTrapezoidal11`: the $11 \times 10$ demand table, sorted
  columns,
  uniform Type-7 sample percentile operator, and Vercher et al. percentile-to-trapezoid map
  Eq. (6.1).
- `Papers.arxiv_2408_02700.exampleDemandA`, `ProbabilityTheory.exampleDemandB`,
  `Papers.arxiv_2408_02700.exampleDemandAlpha`, `ProbabilityTheory.exampleDemandBeta`,
  `Papers.arxiv_2408_02700.exampleRevenue`, `ProbabilityTheory.exampleFixedCost`,
  `Papers.arxiv_2408_02700.exampleHoldingCost`: Section 6 model parameters (`ll. 600–650`).
- `Papers.arxiv_2408_02700.exampleDemand_valid`,
  `Papers.arxiv_2408_02700.exampleVercherPercentile_discrepancy`,
  `Papers.arxiv_2408_02700.not_exists_convexWeights_exampleDemand`: domain positivity, exact
  Type-7
  percentile agreement and discrepancies for $A_1, \dots, A_{10}$, and impossibility of uniform
  convex order-statistic weights matching all 10 printed $b_i$ or $b_i + \beta_i$ values.
- `Papers.arxiv_2408_02700.examplePossibilityMeasure`,
  `Papers.arxiv_2408_02700.exampleDemandFamily`,
  `Papers.arxiv_2408_02700.exampleInventoryModel_optimal`,
  `Papers.arxiv_2408_02700.exampleOptOrder_strict_decrease`: constructive 10-item realization,
  global
  optimality, and Remark 6.1 strict decrease $x_i^*(2/3) < x_i^*(1/2) < x_i^*(1/3)$.
- `Papers.arxiv_2408_02700.exampleTableTruncatedFloor`,
  `Papers.arxiv_2408_02700.exampleOptOrder_enclosure`,
  `Papers.arxiv_2408_02700.exampleItem1Credibilistic_discrepancy`: certified $0.01$-width rational
  bounds
  on all 30 entries of Table 3 and disproof of the printed `668.76` value for Item 1 ($\lambda =
  1/2$).

## Source correspondence

All line references refer to `manuscript.tex` (`arXiv:2408.02700`):

- Section 6, $11 \times 10$ demand table (`ll. 558–586`), Eq. (6.1) (`l. 596`), and trapezoidal
  demand tables $A_1, \dots, A_{10}$ (`ll. 600–618`):
  `exampleDemandDataset`, `exampleSortedSample`, `vercherTrapezoidalParams`,
  `sampleType7Percentile11`, `vercherSampleTrapezoidal11`,
  `exampleDemandA`, `exampleDemandB`, `exampleDemandAlpha`, `exampleDemandBeta`,
  `exampleDemand_valid`, `exampleVercherPercentile_discrepancy`,
  `not_exists_convexWeights_exampleDemand`.
- Section 6, 10-item optimization table (`ll. 624–650`) and Remark 6.1 (`ll. 655–658`):
  `exampleRevenue`, `exampleFixedCost`, `exampleHoldingCost`,
  `examplePossibilityMeasure`, `exampleDemandFamily`,
  `exampleInventoryModel_optimal`, `exampleOptOrder_strict_decrease`,
  `exampleTablePrinted`, `exampleTableTruncatedFloor`,
  `exampleOptOrder_enclosure`, `exampleItem1Credibilistic_discrepancy`.

## Formalization Notes

See `README.md#formalization-notes` (Items 8 and 9) for the sample-percentile calculation
inconsistencies in the $A_1, \dots, A_{10}$ tables (`ll. 600–618`) and the arithmetic digit
discrepancy in Table 3 (`l. 629`, Item 1, $\lambda = 1/2$: printed `668.76` vs. exact
$669.7694\dots \in (669.76, 669.77)$).
-/

@[expose] public section

namespace Papers.arxiv_2408_02700

open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology

section NumericalModelData

/-- The $11 \times 10$ historical demand dataset from Section 6 (`manuscript.tex`, ll. 558–586),
indexed by observation row `r : Fin 11` and item `i : Fin 10`. -/
def exampleDemandDataset : Fin 11 → Fin 10 → ℕ
  | 0 => ![35, 20, 30, 25, 28, 33, 18, 18, 31, 20]
  | 1 => ![30, 30, 50, 25, 32, 37, 27, 28, 33, 27]
  | 2 => ![15, 35, 28, 36, 25, 20, 33, 17, 25, 31]
  | 3 => ![25, 35, 40, 35, 35, 40, 35, 20, 30, 37]
  | 4 => ![25, 28, 25, 32, 50, 37, 28, 19, 35, 35]
  | 5 => ![28, 25, 42, 27, 45, 28, 28, 37, 35, 37]
  | 6 => ![31, 27, 36, 35, 43, 35, 35, 27, 22, 35]
  | 7 => ![30, 24, 39, 28, 27, 35, 24, 37, 27, 25]
  | 8 => ![44, 33, 44, 28, 32, 22, 39, 30, 29, 25]
  | 9 => ![37, 34, 37, 44, 44, 32, 47, 36, 28, 37]
  | 10 => ![23, 17, 22, 33, 32, 29, 31, 31, 45, 19]

/-- Nondecreasingly sorted sample values of column `i : Fin 10` of `exampleDemandDataset`. -/
def exampleSortedSample : Fin 10 → Fin 11 → ℕ
  | 0 => ![15, 23, 25, 25, 28, 30, 30, 31, 35, 37, 44]
  | 1 => ![17, 20, 24, 25, 27, 28, 30, 33, 34, 35, 35]
  | 2 => ![22, 25, 28, 30, 36, 37, 39, 40, 42, 44, 50]
  | 3 => ![25, 25, 27, 28, 28, 32, 33, 35, 35, 36, 44]
  | 4 => ![25, 27, 28, 32, 32, 32, 35, 43, 44, 45, 50]
  | 5 => ![20, 22, 28, 29, 32, 33, 35, 35, 37, 37, 40]
  | 6 => ![18, 24, 27, 28, 28, 31, 33, 35, 35, 39, 47]
  | 7 => ![17, 18, 19, 20, 27, 28, 30, 31, 36, 37, 37]
  | 8 => ![22, 25, 27, 28, 29, 30, 31, 33, 35, 35, 45]
  | 9 => ![19, 20, 25, 25, 27, 31, 35, 35, 37, 37, 37]

/-- Each `exampleSortedSample i` is monotonically nondecreasing and has the exact same multiset of
11 observations as column `i` of `exampleDemandDataset`. -/
theorem exampleSortedSample_perm_and_mono (i : Fin 10) :
    Monotone (exampleSortedSample i) ∧
      List.Perm (List.ofFn fun r : Fin 11 ↦ exampleDemandDataset r i)
        (List.ofFn fun k : Fin 11 ↦ exampleSortedSample i k) := by
  fin_cases i <;> exact ⟨by decide, by decide⟩

/-- Vercher et al. percentile-to-spread map Eq. (6.1) (`manuscript.tex`, l. 596), mapping sample
percentiles `(P₅, P₄₀, P₆₀, P₉₅)` to `(a, b, α, β) = (P₄₀, P₆₀, P₄₀ - P₅, P₉₅ - P₆₀)`. -/
def vercherTrapezoidalParams (p5 p40 p60 p95 : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p40, p60, p40 - p5, p95 - p60)

/-- Definitional unfolding of `vercherTrapezoidalParams`. -/
@[simp, grind =]
lemma vercherTrapezoidalParams_apply (p5 p40 p60 p95 : ℝ) :
    vercherTrapezoidalParams p5 p40 p60 p95 = (p40, p60, p40 - p5, p95 - p60) := rfl

/-- Standard Hyndman–Fan Type-7 linear-interpolation $p$-th sample percentile (`p ∈ [0, 100]`) of a
sorted 11-observation sample `s : Fin 11 → ℝ` (`h = (11 - 1) * p / 100 = p / 10`, interpolating
between order statistics `⌊h⌋` and `⌊h⌋ + 1`). At `p = 5, 40, 60, 95`, this evaluates uniformly to
`(s 0 + s 1) / 2`, `s 4`, `s 6`, and `(s 9 + s 10) / 2`. -/
noncomputable def sampleType7Percentile11 (s : Fin 11 → ℝ) (p : ℝ) : ℝ :=
  let h := p / 10
  if h ≤ 0 then s 0
  else if 10 ≤ h then s 10
  else
    let k : ℕ := ⌊h⌋₊
    let γ : ℝ := h - k
    if hk : k + 1 < 11 then
      (1 - γ) * s ⟨k, by omega⟩ + γ * s ⟨k + 1, hk⟩
    else s 10

/-- Definitional unfolding of `sampleType7Percentile11`. -/
lemma sampleType7Percentile11_def (s : Fin 11 → ℝ) (p : ℝ) :
    sampleType7Percentile11 s p =
      let h := p / 10
      if h ≤ 0 then s 0
      else if 10 ≤ h then s 10
      else
        let k : ℕ := ⌊h⌋₊
        let γ : ℝ := h - k
        if hk : k + 1 < 11 then
          (1 - γ) * s ⟨k, by omega⟩ + γ * s ⟨k + 1, hk⟩
        else s 10 := rfl

/-- Uniform Vercher et al. trapezoidal parameter tuple Eq. (6.1) (`manuscript.tex`, l. 596) applied
to a sorted 11-observation sample `s : Fin 11 → ℝ` via `sampleType7Percentile11` at
`p = 5, 40, 60, 95`. -/
noncomputable def vercherSampleTrapezoidal11 (s : Fin 11 → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  vercherTrapezoidalParams
    (sampleType7Percentile11 s 5)
    (sampleType7Percentile11 s 40)
    (sampleType7Percentile11 s 60)
    (sampleType7Percentile11 s 95)

/-- Explicit evaluation of `sampleType7Percentile11` at `p = 5, 40, 60, 95`. -/
theorem sampleType7Percentile11_benchmarks (s : Fin 11 → ℝ) :
    sampleType7Percentile11 s 5 = (s 0 + s 1) / 2 ∧
      sampleType7Percentile11 s 40 = s 4 ∧
      sampleType7Percentile11 s 60 = s 6 ∧
      sampleType7Percentile11 s 95 = (s 9 + s 10) / 2 := by
  have h05 : ⌊(5 : ℝ) / 10⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  have h40 : ⌊(40 : ℝ) / 10⌋₊ = 4 := by
    rw [show (40 : ℝ) / 10 = (4 : ℕ) by norm_num, Nat.floor_natCast]
  have h60 : ⌊(60 : ℝ) / 10⌋₊ = 6 := by
    rw [show (60 : ℝ) / 10 = (6 : ℕ) by norm_num, Nat.floor_natCast]
  have h95 : ⌊(95 : ℝ) / 10⌋₊ = 9 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [sampleType7Percentile11_def, h05]
    norm_num
    ring
  · simp only [sampleType7Percentile11_def, h40]
    norm_num
  · simp only [sampleType7Percentile11_def, h60]
    norm_num
  · simp only [sampleType7Percentile11_def, h95]
    norm_num
    ring

/-- Core left endpoint $a_i$ of the printed 10 trapezoidal demands $A_1, \dots, A_{10}$
(`manuscript.tex`, ll. 601–618). -/
def exampleDemandA (i : Fin 10) : ℝ :=
  (![28, 27, 36, 28, 32, 32, 28, 27, 29, 27] : Fin 10 → ℝ) i

/-- Core right endpoint $b_i$ of the printed 10 trapezoidal demands $A_1, \dots, A_{10}$
(`manuscript.tex`, ll. 601–618). -/
def exampleDemandB (i : Fin 10) : ℝ :=
  (![30, 30, 39, 32, 35, 35, 33, 30, 31, 35] : Fin 10 → ℝ) i

/-- Left spread $\alpha_i$ of the printed 10 trapezoidal demands $A_1, \dots, A_{10}$
(`manuscript.tex`, ll. 601–618). -/
noncomputable def exampleDemandAlpha (i : Fin 10) : ℝ :=
  (![9, 17 / 2, 25 / 2, 3, 6, 11, 7, 19 / 2, 11 / 2, 15 / 2] : Fin 10 → ℝ) i

/-- Right spread $\beta_i$ of the printed 10 trapezoidal demands $A_1, \dots, A_{10}$
(`manuscript.tex`, ll. 601–618). -/
noncomputable def exampleDemandBeta (i : Fin 10) : ℝ :=
  (![21 / 2, 5, 5, 4, 10, 2, 6, 7, 4, 2] : Fin 10 → ℝ) i

/-- Unit revenue $d_i$ (`manuscript.tex`, ll. 627–647; note l. 652 swaps the prose labels of
columns 2 and 3, while the table header `$d_i$ & $c_i$ & $h_i$` and values match Eqs. 5.11–5.13). -/
def exampleRevenue (i : Fin 10) : ℝ :=
  (![12, 11, 14, 10, 11, 10, 12, 15, 13, 13] : Fin 10 → ℝ) i

/-- Unit fixed cost $c_i$ (`manuscript.tex`, ll. 627–647). -/
def exampleFixedCost (i : Fin 10) : ℝ :=
  (![2, 1, 3, 4, 5, 3, 2, 1, 3, 4] : Fin 10 → ℝ) i

/-- Unit holding cost $h_i$ (`manuscript.tex`, ll. 627–647). -/
noncomputable def exampleHoldingCost (i : Fin 10) : ℝ :=
  (![1 / 2, 3 / 5, 1 / 2, 4 / 5, 9 / 10, 9 / 10, 1 / 2, 3 / 5, 7 / 10, 9 / 10] : Fin 10 → ℝ) i

/-- Comparison of the uniform Type-7 Vercher sample-percentile map `vercherSampleTrapezoidal11`
against the printed $A_1, \dots, A_{10}$ tables (`manuscript.tex`, ll. 596–618;
`README.md#formalization-notes`,
Item 8):
1. `a_i` ($P_{40}$) and `α_i` ($P_{40} - P_5$) agree across all 10 items.
2. `b_i` ($P_{60}$) agrees for all 9 items `i ≠ 3`, while for Item 4 (`i = 3`) Type-7 gives `33`
   (`s 6`) vs. printed `32` (`s 5`).
3. `β_i` ($P_{95} - P_{60}$) agrees for Items 1, 2, 8, 10 (`i ∈ {0, 1, 7, 9}`), where Item 1 uses
   `(37 + 44) / 2 - 30 = 10.5` and Items 2, 8, 10 satisfy `s 9 = s 10`, while for the remaining 6
   items `i ∈ {2, 3, 4, 5, 6, 8}` the printed table uses the uninterpolated 10th order statistic
   `s 9` (`b_i + β_i = s 9`) rather than `(s 9 + s 10) / 2`. -/
theorem exampleVercherPercentile_discrepancy :
    (∀ i : Fin 10,
      let s := fun k : Fin 11 ↦ (exampleSortedSample i k : ℝ)
      (vercherSampleTrapezoidal11 s).1 = exampleDemandA i ∧
        (vercherSampleTrapezoidal11 s).2.2.1 = exampleDemandAlpha i) ∧
    (∀ i : Fin 10,
      let s := fun k : Fin 11 ↦ (exampleSortedSample i k : ℝ)
      ((vercherSampleTrapezoidal11 s).2.1 = exampleDemandB i ↔ i ≠ 3)) ∧
    (∀ i : Fin 10,
      let s := fun k : Fin 11 ↦ (exampleSortedSample i k : ℝ)
      (vercherSampleTrapezoidal11 s =
          (exampleDemandA i, exampleDemandB i, exampleDemandAlpha i, exampleDemandBeta i) ↔
        i = 0 ∨ i = 1 ∨ i = 7 ∨ i = 9)) := by
  have hb := sampleType7Percentile11_benchmarks
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [vercherSampleTrapezoidal11, vercherTrapezoidalParams]
    rw [(hb _).1, (hb _).2.1]
    fin_cases i <;>
      simp [exampleSortedSample, exampleDemandA, exampleDemandAlpha] <;>
      norm_num
  · dsimp only [vercherSampleTrapezoidal11, vercherTrapezoidalParams]
    rw [(hb _).2.2.1]
    fin_cases i <;>
      simp [exampleSortedSample, exampleDemandB]
  · dsimp only [vercherSampleTrapezoidal11, vercherTrapezoidalParams]
    rw [(hb _).1, (hb _).2.1, (hb _).2.2.1, (hb _).2.2.2]
    fin_cases i <;>
      simp [exampleSortedSample, exampleDemandA, exampleDemandB, exampleDemandAlpha,
        exampleDemandBeta] <;>
      norm_num

/-- Impossibility of any uniform convex order-statistic percentile rule reproducing the printed
$A_1, \dots, A_{10}$ tables (`manuscript.tex`, ll. 596–618; `README.md#formalization-notes`, Item
8): there exists no
nonnegative weight vector `w : Fin 11 → ℝ` with `∑ k, w k = 1` that simultaneously produces either
(a) `exampleDemandB i` ($P_{60}$) across all 10 items (witnessed by Item 4 vs. Item 10), or
(b) `exampleDemandB i + exampleDemandBeta i` ($P_{95}$) across all 10 items (witnessed by Item 1
vs. Item 3). -/
theorem not_exists_convexWeights_exampleDemand :
    (¬ ∃ w : Fin 11 → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      ∀ i : Fin 10, ∑ k : Fin 11, w k * (exampleSortedSample i k : ℝ) = exampleDemandB i) ∧
    (¬ ∃ w : Fin 11 → ℝ, (∀ k, 0 ≤ w k) ∧ (∑ k, w k = 1) ∧
      ∀ i : Fin 10, ∑ k : Fin 11, w k * (exampleSortedSample i k : ℝ) =
        exampleDemandB i + exampleDemandBeta i) := by
  constructor
  · rintro ⟨w, hw_nn, hw_sum, hw_eq⟩
    have h3 := hw_eq 3
    have h9 := hw_eq 9
    have hlin : ∑ k : Fin 11, w k *
        ((exampleSortedSample 3 k : ℝ) - (exampleSortedSample 9 k : ℝ) + 2) =
        exampleDemandB 3 - exampleDemandB 9 + 2 * ∑ k : Fin 11, w k := by
      have hexp : ∀ k : Fin 11,
          w k * ((exampleSortedSample 3 k : ℝ) - (exampleSortedSample 9 k : ℝ) + 2) =
          w k * (exampleSortedSample 3 k : ℝ) - w k * (exampleSortedSample 9 k : ℝ) +
            2 * w k := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    have hnonneg : 0 ≤ ∑ k : Fin 11, w k *
        ((exampleSortedSample 3 k : ℝ) - (exampleSortedSample 9 k : ℝ) + 2) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k) (by
        fin_cases k <;> simp [exampleSortedSample] <;> norm_num)
    have hrhs : exampleDemandB 3 - exampleDemandB 9 + 2 * ∑ k : Fin 11, w k = -1 := by
      rw [hw_sum]; simp [exampleDemandB]; norm_num
    linarith
  · rintro ⟨w, hw_nn, hw_sum, hw_eq⟩
    have h0 := hw_eq 0
    have h2 := hw_eq 2
    have hlin : ∑ k : Fin 11, w k *
        (-5 * (exampleSortedSample 0 k : ℝ) + 3 * (exampleSortedSample 2 k : ℝ) + 70) =
        -5 * (exampleDemandB 0 + exampleDemandBeta 0) +
          3 * (exampleDemandB 2 + exampleDemandBeta 2) + 70 * ∑ k : Fin 11, w k := by
      have hexp : ∀ k : Fin 11,
          w k * (-5 * (exampleSortedSample 0 k : ℝ) + 3 * (exampleSortedSample 2 k : ℝ) + 70) =
          -5 * (w k * (exampleSortedSample 0 k : ℝ)) +
            3 * (w k * (exampleSortedSample 2 k : ℝ)) + 70 * w k := fun _ ↦ by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hnonneg : 0 ≤ ∑ k : Fin 11, w k *
        (-5 * (exampleSortedSample 0 k : ℝ) + 3 * (exampleSortedSample 2 k : ℝ) + 70) :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k) (by
        fin_cases k <;> simp [exampleSortedSample] <;> norm_num)
    have hrhs : -5 * (exampleDemandB 0 + exampleDemandBeta 0) +
        3 * (exampleDemandB 2 + exampleDemandBeta 2) + 70 * ∑ k : Fin 11, w k = -1 / 2 := by
      rw [hw_sum]; simp [exampleDemandB, exampleDemandBeta]; norm_num
    linarith

/-- All 10 items in Section 6 satisfy strict positivity of revenues, fixed costs, holding costs,
lower support endpoints $a_i - \alpha_i > 0$, core widths $a_i < b_i$, and side spreads
$\alpha_i > 0$, $\beta_i > 0$. -/
theorem exampleDemand_valid (i : Fin 10) :
    0 < exampleRevenue i ∧ 0 ≤ exampleFixedCost i ∧ 0 < exampleHoldingCost i ∧
      0 < exampleDemandA i - exampleDemandAlpha i ∧ exampleDemandA i < exampleDemandB i ∧
      0 < exampleDemandAlpha i ∧ 0 < exampleDemandBeta i := by
  fin_cases i <;>
    simp [exampleRevenue, exampleFixedCost, exampleHoldingCost,
      exampleDemandA, exampleDemandB, exampleDemandAlpha, exampleDemandBeta] <;>
    norm_num

/-- Canonical 10-item product possibility measure on `Fin 10 → ℝ` for the Section 6 numerical
model. -/
noncomputable def examplePossibilityMeasure : CompletePossibilityMeasure (Fin 10 → ℝ) :=
  trapezoidalProductMeasure (fun i ↦ exampleDemandA i - exampleDemandAlpha i)
    exampleDemandA exampleDemandB (fun i ↦ exampleDemandB i + exampleDemandBeta i)
    (fun i ↦ (exampleDemand_valid i).2.2.2.2.1.le)

/-- Clamped positive trapezoidal demand vector `D : Fin 10 → (Fin 10 → ℝ) → ℝ` for the Section 6
numerical model. -/
noncomputable def exampleDemandFamily : Fin 10 → (Fin 10 → ℝ) → ℝ :=
  clampedTrapezoidalFamily (fun i ↦ exampleDemandA i - exampleDemandAlpha i)

private lemma isPossibilityDistribution_exampleDemandFamily (i : Fin 10) :
    IsPossibilityDistribution examplePossibilityMeasure (exampleDemandFamily i)
      (FuzzySet.generalTrapezoidalMembership (exampleDemandA i - exampleDemandAlpha i)
        (exampleDemandA i) (exampleDemandB i) (exampleDemandB i + exampleDemandBeta i)) :=
  isPossibilityDistribution_clampedTrapezoidalFamily
    (fun j ↦ (exampleDemand_valid j).2.2.2.1)
    (fun j ↦ by linarith [(exampleDemand_valid j).2.2.2.2.2.1])
    (fun j ↦ (exampleDemand_valid j).2.2.2.2.1.le) i

/-- Global optimality of `trapezoidalOptOrder` for the 10-item numerical inventory model across all
$\lambda \in [0, 1]$ (specializing in particular to $\lambda \in \{1/3, 1/2, 2/3\}$ in Table 3). -/
theorem exampleInventoryModel_optimal {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    let xStar := fun i : Fin 10 ↦ trapezoidalOptOrder lam (exampleRevenue i) (exampleHoldingCost i)
      (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i)
    inventoryOptOrder examplePossibilityMeasure lam exampleRevenue exampleHoldingCost
        exampleDemandFamily = xStar ∧
      IsMaxOn (reducedInventoryObjective examplePossibilityMeasure lam exampleRevenue
        exampleFixedCost exampleHoldingCost exampleDemandFamily) {x | ∀ i, 0 ≤ x i} xStar := by
  obtain ⟨heq, -, hmax, -⟩ := inventoryOptOrder_eq_trapezoidalOptOrder examplePossibilityMeasure
    h0 h1 exampleRevenue exampleFixedCost exampleHoldingCost exampleDemandA exampleDemandB
    exampleDemandAlpha exampleDemandBeta
    (fun i ↦ (exampleDemand_valid i).1.le)
    (fun i ↦ (exampleDemand_valid i).2.2.1)
    (fun i ↦ (exampleDemand_valid i).2.2.2.1)
    (fun i ↦ (exampleDemand_valid i).2.2.2.2.1.le)
    (fun i ↦ (exampleDemand_valid i).2.2.2.2.2.1)
    (fun i ↦ (exampleDemand_valid i).2.2.2.2.2.2)
    isPossibilityDistribution_exampleDemandFamily
  exact ⟨heq, hmax⟩

/-- Remark 6.1 (`manuscript.tex`, ll. 655–658): for every item $i \in \{1, \dots, 10\}$, the
optimal order quantities strictly decrease as $\lambda$ increases across $1/3 < 1/2 < 2/3$:
`x_i^*(2/3) < x_i^*(1/2) < x_i^*(1/3)`. -/
theorem exampleOptOrder_strict_decrease (i : Fin 10) :
    trapezoidalOptOrder (2 / 3) (exampleRevenue i) (exampleHoldingCost i)
        (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i) <
      trapezoidalOptOrder (1 / 2) (exampleRevenue i) (exampleHoldingCost i)
        (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i) ∧
    trapezoidalOptOrder (1 / 2) (exampleRevenue i) (exampleHoldingCost i)
        (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i) <
      trapezoidalOptOrder (1 / 3) (exampleRevenue i) (exampleHoldingCost i)
        (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i) := by
  have hvalid := exampleDemand_valid
  have hnc : ∀ j : Fin 10,
      exampleDemandA j - exampleDemandAlpha j < exampleDemandB j + exampleDemandBeta j := fun j ↦ by
    have hv := hvalid j
    linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2]
  have hopt_eq : ∀ {lam : ℝ}, 0 ≤ lam → lam ≤ 1 →
      inventoryOptOrder examplePossibilityMeasure lam exampleRevenue exampleHoldingCost
        exampleDemandFamily i =
      trapezoidalOptOrder lam (exampleRevenue i) (exampleHoldingCost i)
        (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i) := by
    intro lam h0 h1
    exact congr_fun (exampleInventoryModel_optimal h0 h1).1 i
  rw [← hopt_eq (by norm_num) (by norm_num), ← hopt_eq (by norm_num) (by norm_num),
    ← hopt_eq (by norm_num) (by norm_num)]
  refine ⟨inventoryOptOrder_trapezoidal_strictAnti_param examplePossibilityMeasure
      (by norm_num) (by norm_num) (by norm_num) exampleRevenue exampleHoldingCost _ _ _ _
      (fun j ↦ (hvalid j).1) (fun j ↦ (hvalid j).2.2.1) (fun j ↦ (hvalid j).2.2.2.1)
      (fun j ↦ by linarith [(hvalid j).2.2.2.2.2.1]) (fun j ↦ (hvalid j).2.2.2.2.1.le)
      (fun j ↦ by linarith [(hvalid j).2.2.2.2.2.2]) hnc
      isPossibilityDistribution_exampleDemandFamily i,
    inventoryOptOrder_trapezoidal_strictAnti_param examplePossibilityMeasure
      (by norm_num) (by norm_num) (by norm_num) exampleRevenue exampleHoldingCost _ _ _ _
      (fun j ↦ (hvalid j).1) (fun j ↦ (hvalid j).2.2.1) (fun j ↦ (hvalid j).2.2.2.1)
      (fun j ↦ by linarith [(hvalid j).2.2.2.2.2.1]) (fun j ↦ (hvalid j).2.2.2.2.1.le)
      (fun j ↦ by linarith [(hvalid j).2.2.2.2.2.2]) hnc
      isPossibilityDistribution_exampleDemandFamily i⟩

end NumericalModelData

section CertifiedTableEnclosures

/-- Five-term odd artanh partial sum approximating $\ln r$ via $t = (r - 1) / (r + 1)$:
$2 (t + t^3 / 3 + t^5 / 5 + t^7 / 7 + t^9 / 9)$. -/
private noncomputable def artanhLogLower (r : ℝ) : ℝ :=
  let t := (r - 1) / (r + 1)
  2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)

/-- Geometric-remainder upper bound on $\ln r$ via $t = (r - 1) / (r + 1)$:
`artanhLogLower r + (2 / 11) * t^11 / (1 - t^2)`. -/
private noncomputable def artanhLogUpper (r : ℝ) : ℝ :=
  let t := (r - 1) / (r + 1)
  artanhLogLower r + (2 / 11) * t ^ 11 / (1 - t ^ 2)

/-- Rigorous lower and upper bounds on `Real.log r` for every `1 < r`:
`0 < artanhLogLower r ≤ Real.log r ≤ artanhLogUpper r`. -/
private lemma artanhLog_bounds {r : ℝ} (hr : 1 < r) :
    0 < artanhLogLower r ∧ artanhLogLower r ≤ Real.log r ∧ Real.log r ≤ artanhLogUpper r := by
  let a : ℝ := r - 1
  have ha : 0 < a := sub_pos.mpr hr
  let t : ℝ := a / (a + 2)
  have ht_eq : t = (r - 1) / (r + 1) := by dsimp [t, a]; ring
  have ht_pos : 0 < t := div_pos ha (by linarith)
  have ht_lt : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht_sq_lt : t ^ 2 < 1 := by nlinarith
  have h1a : 1 + a = r := by dsimp [a]; ring
  let f : ℕ → ℝ := fun k ↦ (2 : ℝ) * (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k + 1)
  have hf_nonneg : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp [f]; positivity
  have hsum : HasSum f (Real.log r) := by
    rw [← h1a]
    exact Real.hasSum_log_one_add ha.le
  have htail : HasSum (fun k ↦ f (k + 5)) (Real.log r - ∑ i ∈ Finset.range 5, f i) := by
    refine (hasSum_nat_add_iff 5).mpr ?_
    simpa only [sub_add_cancel] using hsum
  have hinit_eq : ∑ i ∈ Finset.range 5, f i = artanhLogLower r := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [f, artanhLogLower]
    rw [← ht_eq]
    norm_num
    ring
  have hlow_pos : 0 < artanhLogLower r := by
    dsimp [artanhLogLower]
    rw [← ht_eq]
    positivity
  have htail_nonneg : 0 ≤ Real.log r - ∑ i ∈ Finset.range 5, f i :=
    htail.nonneg fun k ↦ hf_nonneg (k + 5)
  let g : ℕ → ℝ := fun k ↦ ((2 / 11 : ℝ) * t ^ 11) * (t ^ 2) ^ k
  have hgeom : HasSum g (((2 / 11 : ℝ) * t ^ 11) * (1 - t ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg t) ht_sq_lt).mul_left _
  have hdom : ∀ k : ℕ, f (k + 5) ≤ g k := fun k ↦ by
    dsimp [f, g]
    have hexp : 2 * (k + 5) + 1 = 11 + 2 * k := by omega
    have hpow : t ^ (2 * (k + 5) + 1) = t ^ 11 * (t ^ 2) ^ k := by
      rw [hexp, pow_add, pow_mul]
    have hden : 1 / (2 * ((k + 5 : ℕ) : ℝ) + 1) ≤ (1 / 11 : ℝ) := by
      push_cast
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [hpow]
    calc (2 : ℝ) * (1 / (2 * ((k + 5 : ℕ) : ℝ) + 1)) * (t ^ 11 * (t ^ 2) ^ k)
        ≤ 2 * (1 / 11) * (t ^ 11 * (t ^ 2) ^ k) := by gcongr
      _ = (2 / 11) * t ^ 11 * (t ^ 2) ^ k := by ring
  have htail_le : Real.log r - ∑ i ∈ Finset.range 5, f i ≤
      ((2 / 11 : ℝ) * t ^ 11) * (1 - t ^ 2)⁻¹ :=
    hasSum_le hdom htail hgeom
  refine ⟨hlow_pos, by linarith, ?_⟩
  have hup_eq : artanhLogUpper r =
      artanhLogLower r + ((2 / 11 : ℝ) * t ^ 11) * (1 - t ^ 2)⁻¹ := by
    dsimp [artanhLogUpper]
    rw [← ht_eq, div_eq_mul_inv]
  linarith

/-- Sandwich lemma reducing rational interval bounds `L < trapezoidalOptOrder ... < U` to pure
rational inequalities via `artanhLogLower` and `artanhLogUpper`. -/
private lemma trapezoidalOptOrder_mem_Ioo_of_artanh {lam d h a b α β L U : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hd : 0 < d) (hh : 0 < h)
    (haα : 0 < a - α) (hab : a ≤ b) (hα : 0 < α) (hβ : 0 < β)
    (hL : L * (h * ((lam / α) * artanhLogUpper (a / (a - α)) +
      ((1 - lam) / β) * artanhLogUpper ((b + β) / b))) < d)
    (hU : d < U * (h * ((lam / α) * artanhLogLower (a / (a - α)) +
      ((1 - lam) / β) * artanhLogLower ((b + β) / b)))) :
    L < trapezoidalOptOrder lam d h a b α β ∧ trapezoidalOptOrder lam d h a b α β < U := by
  have hb : 0 < b := (by linarith : 0 < a).trans_le hab
  have hr1 : 1 < a / (a - α) := (one_lt_div haα).mpr (by linarith)
  have hr2 : 1 < (b + β) / b := (one_lt_div hb).mpr (by linarith)
  obtain ⟨hl1_pos, hl1_lo, hl1_hi⟩ := artanhLog_bounds hr1
  obtain ⟨hl2_pos, hl2_lo, hl2_hi⟩ := artanhLog_bounds hr2
  set E := (lam / α) * Real.log (a / (a - α)) + ((1 - lam) / β) * Real.log ((b + β) / b)
  set E_lo := (lam / α) * artanhLogLower (a / (a - α)) +
    ((1 - lam) / β) * artanhLogLower ((b + β) / b)
  set E_hi := (lam / α) * artanhLogUpper (a / (a - α)) +
    ((1 - lam) / β) * artanhLogUpper ((b + β) / b)
  have hE_lo_pos : 0 < E_lo := by
    by_cases hlam_pos : 0 < lam
    · have : 0 < (lam / α) * artanhLogLower (a / (a - α)) := by positivity
      have : 0 ≤ ((1 - lam) / β) * artanhLogLower ((b + β) / b) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hlam1) hβ.le) hl2_pos.le
      linarith
    · have hlam_eq : lam = 0 := le_antisymm (not_lt.mp hlam_pos) hlam0
      have h1pos : 0 < 1 - lam := by linarith
      have : 0 ≤ (lam / α) * artanhLogLower (a / (a - α)) :=
        mul_nonneg (div_nonneg hlam0 hα.le) hl1_pos.le
      have : 0 < ((1 - lam) / β) * artanhLogLower ((b + β) / b) := by positivity
      linarith
  have hE_lo_le : E_lo ≤ E :=
    add_le_add (mul_le_mul_of_nonneg_left hl1_lo (div_nonneg hlam0 hα.le))
      (mul_le_mul_of_nonneg_left hl2_lo (div_nonneg (sub_nonneg.mpr hlam1) hβ.le))
  have hE_le_hi : E ≤ E_hi :=
    add_le_add (mul_le_mul_of_nonneg_left hl1_hi (div_nonneg hlam0 hα.le))
      (mul_le_mul_of_nonneg_left hl2_hi (div_nonneg (sub_nonneg.mpr hlam1) hβ.le))
  have hE_pos : 0 < E := hE_lo_pos.trans_le hE_lo_le
  have hhE_pos : 0 < h * E := mul_pos hh hE_pos
  rw [trapezoidalOptOrder_def]
  change L < d / (h * E) ∧ d / (h * E) < U
  refine ⟨(lt_div_iff₀ hhE_pos).mpr ?_, (div_lt_iff₀ hhE_pos).mpr ?_⟩
  · by_cases hL0 : L ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hL0 hhE_pos.le).trans_lt hd
    · push Not at hL0
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_le_hi hh.le)
        hL0.le).trans_lt hL
  · have hU_pos : 0 < U := pos_of_mul_pos_left (hd.trans hU) (mul_pos hh hE_lo_pos).le
    exact hU.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_lo_le hh.le)
      hU_pos.le)

/-- Printed two-decimal values in the last three columns ($\lambda \in \{1/3, 1/2, 2/3\}$) of
Table 3 (`manuscript.tex`, ll. 629–647). -/
noncomputable def exampleTablePrinted : Fin 10 → Fin 3 → ℝ
  | 0 => ![71821 / 100, 66876 / 100, 62744 / 100]
  | 1 => ![51819 / 100, 48688 / 100, 45914 / 100]
  | 2 => ![101975 / 100, 96142 / 100, 90940 / 100]
  | 3 => ![38792 / 100, 37190 / 100, 35714 / 100]
  | 4 => ![43203 / 100, 40919 / 100, 38864 / 100]
  | 5 => ![35513 / 100, 33630 / 100, 31937 / 100]
  | 6 => ![74393 / 100, 69625 / 100, 65432 / 100]
  | 7 => ![71045 / 100, 66132 / 100, 61854 / 100]
  | 8 => ![56324 / 100, 54163 / 100, 52161 / 100]
  | 9 => ![43788 / 100, 40588 / 100, 37824 / 100]

/-- Repaired two-decimal floor values $\lfloor 100 x_i^*(\lambda_j) \rfloor / 100$ for Table 3:
coincides with `exampleTablePrinted i j` at all 29 entries `(i, j) ≠ (0, 1)`, and equals `669.76`
(rather than `668.76`) at `(0, 1)` (Item 1, $\lambda = 1/2$). -/
noncomputable def exampleTableTruncatedFloor (i : Fin 10) (j : Fin 3) : ℝ :=
  if i = 0 ∧ j = 1 then 66976 / 100 else exampleTablePrinted i j

/-- Three benchmark parameter values $\lambda_0 = 1/3$, $\lambda_1 = 1/2$, $\lambda_2 = 2/3$ in
Section 6 (`ll. 526–536, 627`). -/
noncomputable def exampleLambda (j : Fin 3) : ℝ :=
  (![1 / 3, 1 / 2, 2 / 3] : Fin 3 → ℝ) j

/-- Certified two-decimal-place enclosure for all 30 entries `(i, j) : Fin 10 × Fin 3` of Table 3:
`exampleTableTruncatedFloor i j < x_i^*(λ_j) < exampleTableTruncatedFloor i j + 1 / 100`. -/
theorem exampleOptOrder_enclosure (i : Fin 10) (j : Fin 3) :
    let x := trapezoidalOptOrder (exampleLambda j) (exampleRevenue i) (exampleHoldingCost i)
      (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i)
    exampleTableTruncatedFloor i j < x ∧ x < exampleTableTruncatedFloor i j + 1 / 100 := by
  have hv := exampleDemand_valid i
  have hlam : 0 ≤ exampleLambda j ∧ exampleLambda j ≤ 1 := by
    fin_cases j <;> simp [exampleLambda] <;> norm_num
  fin_cases i <;> fin_cases j <;>
    exact trapezoidalOptOrder_mem_Ioo_of_artanh hlam.1 hlam.2
      hv.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1.le hv.2.2.2.2.2.1 hv.2.2.2.2.2.2
      (by
        simp only [exampleTableTruncatedFloor, exampleTablePrinted, exampleLambda, exampleRevenue,
          exampleHoldingCost, exampleDemandA, exampleDemandB, exampleDemandAlpha,
          exampleDemandBeta, artanhLogUpper, artanhLogLower]
        norm_num)
      (by
        simp only [exampleTableTruncatedFloor, exampleTablePrinted, exampleLambda, exampleRevenue,
          exampleHoldingCost, exampleDemandA, exampleDemandB, exampleDemandAlpha,
          exampleDemandBeta, artanhLogLower]
        norm_num)

/-- Arithmetic discrepancy in Table 3, Row 1, Column $\lambda = 1/2$ (`manuscript.tex`, l. 629;
`README.md#formalization-notes`, Item 9): for Item 1 ($d_1 = 12$, $h_1 = 0.5$,
$A_1 = (28, 30, 9, 10.5)$) at
$\lambda = 1/2$, the exact optimal order quantity Eq. (5.12) satisfies
`669.76 < x_1^*(1/2) < 669.77`, so $|x_1^*(1/2) - 668.76| > 1$ (confirming a `1`-unit hundreds/ones
digit slip in the printed entry `668.76`, whereas all other 29 entries match
`exampleTablePrinted i j` to two decimal places). -/
theorem exampleItem1Credibilistic_discrepancy :
    let x1Half := trapezoidalOptOrder (1 / 2) (exampleRevenue 0) (exampleHoldingCost 0)
      (exampleDemandA 0) (exampleDemandB 0) (exampleDemandAlpha 0) (exampleDemandBeta 0)
    (66976 / 100 : ℝ) < x1Half ∧ x1Half < 66977 / 100 ∧
      1 < x1Half - exampleTablePrinted 0 1 ∧
      ∀ (i : Fin 10) (j : Fin 3), ¬(i = 0 ∧ j = 1) →
        exampleTablePrinted i j <
          trapezoidalOptOrder (exampleLambda j) (exampleRevenue i) (exampleHoldingCost i)
            (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i) ∧
        trapezoidalOptOrder (exampleLambda j) (exampleRevenue i) (exampleHoldingCost i)
            (exampleDemandA i) (exampleDemandB i) (exampleDemandAlpha i) (exampleDemandBeta i) <
          exampleTablePrinted i j + 1 / 100 := by
  dsimp only
  have h01 := exampleOptOrder_enclosure 0 1
  simp only [exampleLambda, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
    exampleTableTruncatedFloor, and_self, ↓reduceIte] at h01
  have hp01 : exampleTablePrinted 0 1 = 66876 / 100 := by
    simp [exampleTablePrinted]
  refine ⟨h01.1, by linarith [h01.2], by linarith [h01.1, hp01], fun i j hij ↦ ?_⟩
  have hij_enc := exampleOptOrder_enclosure i j
  simpa only [exampleTableTruncatedFloor, hij, ↓reduceIte] using hij_enc

end CertifiedTableEnclosures

end Papers.arxiv_2408_02700
