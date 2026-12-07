module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romulo L. Cruz-Simbron (Romulo Leoncio Cruz
Simbron), "On the inverse Möbius transformation and unrestricted partitions", arXiv:2402.07952v2,
https://arxiv.org/abs/2402.07952v2. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Extremal Partition Generating Series via Fine's Product Formula

This module formalizes the partition multiplicity formulas, formal power series convergence and
invertibility guards on `ℂ⟦X⟧`, subset-restricted and extremal-part generating functions via Fine's
infinite product identity (`Nat.Partition.hasProd_genFun`), and the three bivariate weighted
partition generating-series identities for an arbitrary complex sequence `a : ℕ → ℂ` and parameters
`t u : ℂ`:

- **Multiplicity formulas and benchmark partition**:
  Multiplicity-sum representations for `π.parts.card` and `π.numDistinctParts`, together with the
  concrete partition `1 + 2 + 3 + 2 + 1 = 9` (`Papers.arxiv_2402_07952.partitionNineExample`) and
  its part multiplicities and extremal statistics.
- **Convergence and invertibility guards in `ℂ⟦X⟧`**:
  Multipliability and unit constant-coefficient guards for shifted infinite Euler products and
  finite `TauCeti.qPochhammer` factors in `ℂ⟦X⟧` equipped with `PowerSeries.WithPiTopology`, along
  with `Summable` witnesses for every infinite series appearing in the main identities.
- **Subset-restricted and extremal generating series**:
  Specialization of `Nat.Partition.hasProd_genFun` to subset-restricted weights
  `Papers.arxiv_2402_07952.subsetWeightChar`, yielding the fixed-smallest-part, fixed-largest-part,
  and range-restricted generating series identities by taking set differences of intervals in `ℕ`.
- **Weighted extremal-part generating series**:
  Formal power series identities and `PowerSeries.coeff` corollaries weighting unrestricted
  partitions by `t ^ π.parts.card * u ^ π.numDistinctParts` against `a π.smallestPart`,
  `a π.largestPart`, and
  `∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j)`.

## Main declarations

- `Papers.arxiv_2402_07952.sum_toFinset_count_eq_card_parts`,
  `Papers.arxiv_2402_07952.sum_toFinset_one_eq_numDistinctParts`,
  `Papers.arxiv_2402_07952.partitionNineExample`,
  `Papers.arxiv_2402_07952.partitionNineExample_def`,
  `Papers.arxiv_2402_07952.parts_partitionNineExample`,
  `Papers.arxiv_2402_07952.partitionNineExample_stats`:
  multiplicity-sum formulas and concrete partition benchmark of `9`.
- `Papers.arxiv_2402_07952.multipliable_one_sub_const_mul_X_pow`,
  `Papers.arxiv_2402_07952.constantCoeff_tprod_one_sub_const_mul_X_pow`,
  `Papers.arxiv_2402_07952.constantCoeff_tprod_one_sub_const_mul_X_pow_ne_zero`,
  `Papers.arxiv_2402_07952.constantCoeff_qPochhammer_const_mul_X_pow`,
  `Papers.arxiv_2402_07952.constantCoeff_qPochhammer_const_mul_X_pow_ne_zero`,
  `Papers.arxiv_2402_07952.summable_pnat_mul_X_pow`,
  `Papers.arxiv_2402_07952.summable_pnat_X_pow_mul_C`,
  `Papers.arxiv_2402_07952.summable_smallestPart_lhs`,
  `Papers.arxiv_2402_07952.summable_smallestPart_rhs`,
  `Papers.arxiv_2402_07952.summable_largestPart_lhs`,
  `Papers.arxiv_2402_07952.summable_largestPart_rhs`,
  `Papers.arxiv_2402_07952.summable_largestPart_sub_smallestPart_inner`,
  `Papers.arxiv_2402_07952.summable_largestPart_sub_smallestPart_lhs`,
  `Papers.arxiv_2402_07952.summable_largestPart_sub_smallestPart_rhs`:
  infinite-product, formal-inverse, and infinite-sum guards in `ℂ⟦X⟧`.
- `Papers.arxiv_2402_07952.subsetWeightChar`, `Papers.arxiv_2402_07952.subsetWeightChar_def`,
  `Papers.arxiv_2402_07952.prod_toFinsupp_subsetWeightChar`,
  `Papers.arxiv_2402_07952.eulerFactor_subsetWeightChar`,
  `Papers.arxiv_2402_07952.hasProd_subsetWeightChar`,
  `Papers.arxiv_2402_07952.smallestPart_eq_powerSeries`,
  `Papers.arxiv_2402_07952.largestPart_eq_powerSeries`,
  `Papers.arxiv_2402_07952.largestPart_eq_and_smallestPart_ge_powerSeries`:
  Fine's product formula for subset-restricted weights and extremal-part generating functions.
- `Papers.arxiv_2402_07952.tsum_smallestPart_powerSeries`,
  `Papers.arxiv_2402_07952.coeff_tsum_smallestPart`,
  `Papers.arxiv_2402_07952.tsum_largestPart_powerSeries`,
  `Papers.arxiv_2402_07952.coeff_tsum_largestPart`,
  `Papers.arxiv_2402_07952.tsum_largestPart_sub_smallestPart_powerSeries`,
  `Papers.arxiv_2402_07952.coeff_tsum_largestPart_sub_smallestPart`:
  weighted partition generating-series identities and coefficient extractions.

## Source correspondence

Source preprint: `arXiv:2402.07952v2` (`p_mobius_paper.tex`):

- Section 1, Equations (1.1)–(1.2) and example `1 + 2 + 3 + 2 + 1 = 9` (lines 88–105):
  `Papers.arxiv_2402_07952.sum_toFinset_count_eq_card_parts`,
  `Papers.arxiv_2402_07952.sum_toFinset_one_eq_numDistinctParts`,
  `Papers.arxiv_2402_07952.partitionNineExample`,
  `Papers.arxiv_2402_07952.partitionNineExample_stats`.
- Section 2, Theorem 1, Equation (2.1) (lines 113–119):
  `Papers.arxiv_2402_07952.tsum_smallestPart_powerSeries`,
  `Papers.arxiv_2402_07952.coeff_tsum_smallestPart`,
  `Papers.arxiv_2402_07952.summable_smallestPart_lhs`,
  `Papers.arxiv_2402_07952.summable_smallestPart_rhs`.
- Section 2, Theorem 2, Equation (2.2) (lines 122–128):
  `Papers.arxiv_2402_07952.tsum_largestPart_powerSeries`,
  `Papers.arxiv_2402_07952.coeff_tsum_largestPart`,
  `Papers.arxiv_2402_07952.summable_largestPart_lhs`,
  `Papers.arxiv_2402_07952.summable_largestPart_rhs`.
- Section 2, Theorem 3, Equation (2.3) (lines 130–136):
  `Papers.arxiv_2402_07952.tsum_largestPart_sub_smallestPart_powerSeries`,
  `Papers.arxiv_2402_07952.coeff_tsum_largestPart_sub_smallestPart`,
  `Papers.arxiv_2402_07952.summable_largestPart_sub_smallestPart_inner`,
  `Papers.arxiv_2402_07952.summable_largestPart_sub_smallestPart_lhs`,
  `Papers.arxiv_2402_07952.summable_largestPart_sub_smallestPart_rhs`.
- Section 3, Proofs of Theorems 1–3 via Fine's Theorem (lines 207–457):
  `Papers.arxiv_2402_07952.subsetWeightChar`,
  `Papers.arxiv_2402_07952.prod_toFinsupp_subsetWeightChar`,
  `Papers.arxiv_2402_07952.eulerFactor_subsetWeightChar`,
  `Papers.arxiv_2402_07952.hasProd_subsetWeightChar`,
  `Papers.arxiv_2402_07952.smallestPart_eq_powerSeries`,
  `Papers.arxiv_2402_07952.largestPart_eq_powerSeries`,
  `Papers.arxiv_2402_07952.largestPart_eq_and_smallestPart_ge_powerSeries`.
-/

public section

open scoped Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2402_07952

open Nat.Partition PowerSeries

/-! ### Section 1: Multiplicity Formulas and Concrete Partition Benchmark -/

/-- The total number of parts of a partition `π` equals the sum of part multiplicities over its
support `π.parts.toFinset`. -/
theorem sum_toFinset_count_eq_card_parts {n : ℕ} (π : n.Partition) :
    (∑ j ∈ π.parts.toFinset, π.parts.count j) = π.parts.card :=
  Multiset.toFinset_sum_count_eq π.parts

/-- Summing `1` over the support `π.parts.toFinset` of parts occurring with positive multiplicity
gives `π.numDistinctParts`. -/
theorem sum_toFinset_one_eq_numDistinctParts {n : ℕ} (π : n.Partition) :
    (∑ _j ∈ π.parts.toFinset, 1) = π.numDistinctParts := by
  rw [numDistinctParts_def, Finset.sum_const, smul_eq_mul, mul_one]

/-- The partition `1 + 2 + 3 + 2 + 1 = 9` of `9`, having multiplicity sequence `(2, 2, 1, 0, ...)`.
-/
@[expose] def partitionNineExample : (9 : ℕ).Partition :=
  ofSums 9 {1, 2, 3, 2, 1} (by decide)

/-- Definitional unfolding of `Papers.arxiv_2402_07952.partitionNineExample`. -/
theorem partitionNineExample_def :
    partitionNineExample = ofSums 9 {1, 2, 3, 2, 1} (by decide) :=
  rfl

@[simp, grind =]
theorem parts_partitionNineExample : partitionNineExample.parts = {1, 2, 3, 2, 1} := by
  decide

/-- Part multiplicities, total parts, number of distinct part sizes, smallest part, and largest
part of `Papers.arxiv_2402_07952.partitionNineExample` (`1 + 2 + 3 + 2 + 1 = 9`). -/
theorem partitionNineExample_stats :
    partitionNineExample.parts.count 1 = 2 ∧
      partitionNineExample.parts.count 2 = 2 ∧
      partitionNineExample.parts.count 3 = 1 ∧
      (∀ j ≥ 4, partitionNineExample.parts.count j = 0) ∧
      partitionNineExample.parts.card = 5 ∧
      partitionNineExample.numDistinctParts = 3 ∧
      partitionNineExample.smallestPart = 1 ∧
      partitionNineExample.largestPart = 3 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, ?_, ?_, ?_⟩
  · intro j hj
    rw [parts_partitionNineExample, Multiset.count_eq_zero]
    intro hmem
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    omega
  · rw [numDistinctParts_def, parts_partitionNineExample]
    decide
  · rw [smallestPart_def, parts_partitionNineExample]
    decide
  · rw [largestPart_def, parts_partitionNineExample]
    decide

/-! ### Section 2: Convergence and Invertibility Guards in `ℂ⟦X⟧` -/

private theorem lt_order_mul_X_pow (φ : ℂ⟦X⟧) {n d : ℕ} (hnd : n < d) :
    (n : ℕ∞) < (φ * (X : ℂ⟦X⟧) ^ d).order := by
  have h1 : (n : ℕ∞) < (d : ℕ∞) := mod_cast hnd
  have h2 : (d : ℕ∞) ≤ φ.order + ((X : ℂ⟦X⟧) ^ d).order := by
    rw [order_X_pow]
    exact le_add_self
  exact h1.trans_le (h2.trans (le_order_mul φ ((X : ℂ⟦X⟧) ^ d)))

private theorem summable_mul_X_pow_add (g : ℕ → ℂ⟦X⟧) (m : ℕ) :
    Summable fun k : ℕ ↦ g k * (X : ℂ⟦X⟧) ^ (m + k) := by
  apply WithPiTopology.summable_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦
    Filter.eventually_atTop.mpr ⟨n + 1, fun k hk ↦ ?_⟩
  exact lt_order_mul_X_pow (g k) (by omega)

private theorem tsum_mul_right_powerSeries (φ : ℂ⟦X⟧) {f : ℕ → ℂ⟦X⟧} (hf : Summable f) :
    (∑' k : ℕ, f k * φ) = (∑' k : ℕ, f k) * φ :=
  (hf.hasSum.map (AddMonoidHom.mulRight φ) (continuous_id.mul continuous_const)).tsum_eq

/-- For any `c : ℂ` and `m ≥ 1`, the shifted Euler factors `1 - C c * X ^ m * X ^ k` are
multipliable in `ℂ⟦X⟧` under the coefficientwise product topology. -/
theorem multipliable_one_sub_const_mul_X_pow (c : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    Multipliable fun k : ℕ ↦ (1 : ℂ⟦X⟧) - C c * X ^ m * X ^ k := by
  simp_rw [sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n ↦
    Filter.eventually_atTop.mpr ⟨n, fun k hk ↦ ?_⟩
  rw [order_neg, mul_assoc, ← pow_add]
  exact lt_order_mul_X_pow (C c) (by omega)

/-- For any `c : ℂ` and `m ≥ 1`, the infinite product `∏' k, (1 - C c * X ^ m * X ^ k)` in `ℂ⟦X⟧`
has constant coefficient `1`. -/
theorem constantCoeff_tprod_one_sub_const_mul_X_pow (c : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    constantCoeff (∏' k : ℕ, ((1 : ℂ⟦X⟧) - C c * X ^ m * X ^ k)) = 1 := by
  rw [(multipliable_one_sub_const_mul_X_pow c hm).map_tprod _
    (WithPiTopology.continuous_constantCoeff ℂ)]
  have hm0 : m ≠ 0 := by omega
  simp [hm0]

/-- For any `c : ℂ` and `m ≥ 1`, the infinite product `∏' k, (1 - C c * X ^ m * X ^ k)` in `ℂ⟦X⟧`
has nonzero constant coefficient and is therefore a formal power series unit. -/
theorem constantCoeff_tprod_one_sub_const_mul_X_pow_ne_zero (c : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    constantCoeff (∏' k : ℕ, ((1 : ℂ⟦X⟧) - C c * X ^ m * X ^ k)) ≠ 0 := by
  rw [constantCoeff_tprod_one_sub_const_mul_X_pow c hm]
  exact one_ne_zero

/-- For any `c : ℂ`, `m ≥ 1`, and length `l : ℕ`, the finite $q$-Pochhammer symbol
`TauCeti.qPochhammer (C c * X ^ m) X l` in `ℂ⟦X⟧` has constant coefficient `1`. -/
theorem constantCoeff_qPochhammer_const_mul_X_pow (c : ℂ) {m : ℕ} (hm : 1 ≤ m) (l : ℕ) :
    constantCoeff (TauCeti.qPochhammer (C c * (X : ℂ⟦X⟧) ^ m) (X : ℂ⟦X⟧) l) = 1 := by
  rw [TauCeti.map_qPochhammer (constantCoeff (R := ℂ))]
  have hm0 : m ≠ 0 := by omega
  simp [hm0]

/-- For any `c : ℂ`, `m ≥ 1`, and length `l : ℕ`, the finite $q$-Pochhammer symbol
`TauCeti.qPochhammer (C c * X ^ m) X l` in `ℂ⟦X⟧` has nonzero constant coefficient and is therefore
a formal power series unit. -/
theorem constantCoeff_qPochhammer_const_mul_X_pow_ne_zero (c : ℂ) {m : ℕ} (hm : 1 ≤ m) (l : ℕ) :
    constantCoeff (TauCeti.qPochhammer (C c * (X : ℂ⟦X⟧) ^ m) (X : ℂ⟦X⟧) l) ≠ 0 := by
  rw [constantCoeff_qPochhammer_const_mul_X_pow c hm l]
  exact one_ne_zero

/-- Any `ℕ+`-indexed family in `ℂ⟦X⟧` of the form `g n * X ^ n` is summable in the product
topology because the order of its `n`-th term is at least `n`. -/
theorem summable_pnat_mul_X_pow (g : ℕ → ℂ⟦X⟧) :
    Summable fun n : ℕ+ ↦ g n * (X : ℂ⟦X⟧) ^ (n : ℕ) := by
  rw [summable_pnat_iff_summable_succ (f := fun m ↦ g m * (X : ℂ⟦X⟧) ^ m)]
  simpa only [add_comm _ 1] using summable_mul_X_pow_add (fun k ↦ g (k + 1)) 1

/-- Any `ℕ+`-indexed monomial series `X ^ n * C (b n)` in `ℂ⟦X⟧` is summable in the product
topology. -/
theorem summable_pnat_X_pow_mul_C (b : ℕ → ℂ) :
    Summable fun n : ℕ+ ↦ (X : ℂ⟦X⟧) ^ (n : ℕ) * C (b n) := by
  simpa only [mul_comm (C _)] using summable_pnat_mul_X_pow fun n ↦ C (b n)

/-- Summability in `ℂ⟦X⟧` of the left-hand series of the smallest-part generating identity for
arbitrary `a : ℕ → ℂ` and `t u : ℂ`. -/
theorem summable_smallestPart_lhs (a : ℕ → ℂ) (t u : ℂ) :
    Summable fun n : ℕ+ ↦
      C (a n) *
        (C (t * u) *
          (∏' k : ℕ, (1 - C ((1 - u) * t) * X ^ ((n : ℕ) + 1) * X ^ k)) *
          (∏' k : ℕ, (1 - C t * X ^ (n : ℕ) * X ^ k))⁻¹) *
        (X : ℂ⟦X⟧) ^ (n : ℕ) :=
  summable_pnat_mul_X_pow fun m ↦
    C (a m) *
      (C (t * u) *
        (∏' k : ℕ, (1 - C ((1 - u) * t) * X ^ (m + 1) * X ^ k)) *
        (∏' k : ℕ, (1 - C t * X ^ m * X ^ k))⁻¹)

/-- Summability in `ℂ⟦X⟧` of the right-hand series of the smallest-part generating identity for
arbitrary `a : ℕ → ℂ` and `t u : ℂ`. -/
theorem summable_smallestPart_rhs (a : ℕ → ℂ) (t u : ℂ) :
    Summable fun n : ℕ+ ↦
      (X : ℂ⟦X⟧) ^ (n : ℕ) *
        C (∑ π : (n : ℕ).Partition,
          t ^ π.parts.card * u ^ π.numDistinctParts * a π.smallestPart) :=
  summable_pnat_X_pow_mul_C fun m ↦
    ∑ π : m.Partition, t ^ π.parts.card * u ^ π.numDistinctParts * a π.smallestPart

/-- Summability in `ℂ⟦X⟧` of the left-hand series of the largest-part generating identity for
arbitrary `a : ℕ → ℂ` and `t u : ℂ`. -/
theorem summable_largestPart_lhs (a : ℕ → ℂ) (t u : ℂ) :
    Summable fun n : ℕ+ ↦
      C (a n) *
        (C (t * u) *
          TauCeti.qPochhammer (C ((1 - u) * t) * X) X ((n : ℕ) - 1) *
          (TauCeti.qPochhammer (C t * X) X (n : ℕ))⁻¹) *
        (X : ℂ⟦X⟧) ^ (n : ℕ) :=
  summable_pnat_mul_X_pow fun m ↦
    C (a m) *
      (C (t * u) *
        TauCeti.qPochhammer (C ((1 - u) * t) * X) X (m - 1) *
        (TauCeti.qPochhammer (C t * X) X m)⁻¹)

/-- Summability in `ℂ⟦X⟧` of the right-hand series of the largest-part generating identity for
arbitrary `a : ℕ → ℂ` and `t u : ℂ`. -/
theorem summable_largestPart_rhs (a : ℕ → ℂ) (t u : ℂ) :
    Summable fun n : ℕ+ ↦
      (X : ℂ⟦X⟧) ^ (n : ℕ) *
        C (∑ π : (n : ℕ).Partition,
          t ^ π.parts.card * u ^ π.numDistinctParts * a π.largestPart) :=
  summable_pnat_X_pow_mul_C fun m ↦
    ∑ π : m.Partition, t ^ π.parts.card * u ^ π.numDistinctParts * a π.largestPart

/-- Summability in `ℂ⟦X⟧` of the inner `ℕ`-indexed `i`-series in the joint extremal-part
generating identity for arbitrary `t u : ℂ` and `m : ℕ`. -/
theorem summable_largestPart_sub_smallestPart_inner (t u : ℂ) (m : ℕ) :
    Summable fun i : ℕ ↦
      C (t * u) *
        TauCeti.qPochhammer (C ((1 - u) * t) * X ^ (i + 1)) X (m - 1) *
        (TauCeti.qPochhammer (C t * X ^ (i + 1)) X m)⁻¹ *
        (X : ℂ⟦X⟧) ^ (m + i) :=
  summable_mul_X_pow_add
    (fun i ↦
      C (t * u) *
        TauCeti.qPochhammer (C ((1 - u) * t) * X ^ (i + 1)) X (m - 1) *
        (TauCeti.qPochhammer (C t * X ^ (i + 1)) X m)⁻¹)
    m

/-- Summability in `ℂ⟦X⟧` of the outer `ℕ+`-indexed left-hand series in the joint extremal-part
generating identity for arbitrary `a : ℕ → ℂ` and `t u : ℂ`. -/
theorem summable_largestPart_sub_smallestPart_lhs (a : ℕ → ℂ) (t u : ℂ) :
    Summable fun n : ℕ+ ↦
      C (a n) *
        ∑' i : ℕ,
          C (t * u) *
            TauCeti.qPochhammer (C ((1 - u) * t) * X ^ (i + 1)) X ((n : ℕ) - 1) *
            (TauCeti.qPochhammer (C t * X ^ (i + 1)) X (n : ℕ))⁻¹ *
            (X : ℂ⟦X⟧) ^ ((n : ℕ) + i) := by
  have hfactor : ∀ n : ℕ+,
      (C (a n) *
        ∑' i : ℕ,
          C (t * u) *
            TauCeti.qPochhammer (C ((1 - u) * t) * X ^ (i + 1)) X ((n : ℕ) - 1) *
            (TauCeti.qPochhammer (C t * X ^ (i + 1)) X (n : ℕ))⁻¹ *
            (X : ℂ⟦X⟧) ^ ((n : ℕ) + i)) =
      (C (a n) *
        ∑' i : ℕ,
          C (t * u) *
            TauCeti.qPochhammer (C ((1 - u) * t) * X ^ (i + 1)) X ((n : ℕ) - 1) *
            (TauCeti.qPochhammer (C t * X ^ (i + 1)) X (n : ℕ))⁻¹ *
            (X : ℂ⟦X⟧) ^ i) *
        (X : ℂ⟦X⟧) ^ (n : ℕ) := by
    intro n
    have hsum : Summable fun i : ℕ ↦
        C (t * u) *
          TauCeti.qPochhammer (C ((1 - u) * t) * X ^ (i + 1)) X ((n : ℕ) - 1) *
          (TauCeti.qPochhammer (C t * X ^ (i + 1)) X (n : ℕ))⁻¹ *
          (X : ℂ⟦X⟧) ^ i := by
      simpa only [zero_add] using
        summable_mul_X_pow_add
          (fun i ↦
            C (t * u) *
              TauCeti.qPochhammer (C ((1 - u) * t) * X ^ (i + 1)) X ((n : ℕ) - 1) *
              (TauCeti.qPochhammer (C t * X ^ (i + 1)) X (n : ℕ))⁻¹)
          0
    rw [mul_assoc, ← tsum_mul_right_powerSeries ((X : ℂ⟦X⟧) ^ (n : ℕ)) hsum]
    congr 1
    refine tsum_congr fun i ↦ ?_
    rw [add_comm (n : ℕ) i, pow_add]
    ring
  simp_rw [hfactor]
  exact summable_pnat_mul_X_pow fun m ↦
    C (a m) *
      ∑' i : ℕ,
        C (t * u) *
          TauCeti.qPochhammer (C ((1 - u) * t) * X ^ (i + 1)) X (m - 1) *
          (TauCeti.qPochhammer (C t * X ^ (i + 1)) X m)⁻¹ *
          (X : ℂ⟦X⟧) ^ i

/-- Summability in `ℂ⟦X⟧` of the right-hand series in the joint extremal-part generating identity
for arbitrary `a : ℕ → ℂ` and `t u : ℂ`. -/
theorem summable_largestPart_sub_smallestPart_rhs (a : ℕ → ℂ) (t u : ℂ) :
    Summable fun n : ℕ+ ↦
      (X : ℂ⟦X⟧) ^ (n : ℕ) *
        C (∑ π : (n : ℕ).Partition,
          t ^ π.parts.card * u ^ π.numDistinctParts *
            ∑ j ∈ Finset.Icc 1 π.smallestPart,
              a (π.largestPart - π.smallestPart + j)) :=
  summable_pnat_X_pow_mul_C fun m ↦
    ∑ π : m.Partition,
      t ^ π.parts.card * u ^ π.numDistinctParts *
        ∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j)

/-! ### Section 3: Subset-Restricted and Extremal Generating Series via Fine's Formula -/

private theorem summable_pnat_X_pow_mul_C' (b : ℕ+ → ℂ) :
    Summable fun m : ℕ+ ↦ (PowerSeries.X : ℂ⟦X⟧) ^ (m : ℕ) * PowerSeries.C (b m) := by
  refine (summable_pnat_X_pow_mul_C
    fun k ↦ if hk : 0 < k then b ⟨k, hk⟩ else 0).congr fun m ↦ ?_
  simp only [m.pos, dite_true]
  rfl

private theorem coeff_tsum_pnat_X_pow_mul_C_zero (b : ℕ+ → ℂ) :
    PowerSeries.coeff 0
      (∑' m : ℕ+, (PowerSeries.X : ℂ⟦X⟧) ^ (m : ℕ) * PowerSeries.C (b m)) = 0 := by
  rw [(summable_pnat_X_pow_mul_C' b).map_tsum _
    (PowerSeries.WithPiTopology.continuous_coeff ℂ 0)]
  have hterm : ∀ m : ℕ+,
      PowerSeries.coeff 0 ((PowerSeries.X : ℂ⟦X⟧) ^ (m : ℕ) * PowerSeries.C (b m)) = 0 := by
    intro m
    rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      ite_eq_right m.ne_zero.symm, mul_zero]
  simp only [hterm, tsum_zero]

private theorem coeff_tsum_pnat_X_pow_mul_C_pos (b : ℕ+ → ℂ) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n
      (∑' m : ℕ+, (PowerSeries.X : ℂ⟦X⟧) ^ (m : ℕ) * PowerSeries.C (b m)) = b ⟨n, hn⟩ := by
  rw [(summable_pnat_X_pow_mul_C' b).map_tsum _
    (PowerSeries.WithPiTopology.continuous_coeff ℂ n)]
  let m₀ : ℕ+ := ⟨n, hn⟩
  rw [tsum_eq_single m₀]
  · rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    simp [m₀]
  · intro m hm
    have hne : n ≠ (m : ℕ) := fun h ↦ hm (PNat.eq h.symm)
    rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]

private theorem eq_tsum_pnat_X_pow_mul_C {f : ℂ⟦X⟧} (h0 : PowerSeries.coeff 0 f = 0) :
    f = ∑' n : ℕ+,
      (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) * PowerSeries.C (PowerSeries.coeff (n : ℕ) f) := by
  ext d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [h0, coeff_tsum_pnat_X_pow_mul_C_zero]
  · rw [coeff_tsum_pnat_X_pow_mul_C_pos _ hd]
    rfl

/-- Character `f(j, k)` equal to `t ^ k * u` when `j ∈ S` and `0` otherwise, used in Fine's
partition generating function `Nat.Partition.genFun` to restrict parts to `S`. -/
@[expose] noncomputable def subsetWeightChar (S : Set ℕ) (t u : ℂ) (j k : ℕ) : ℂ :=
  S.indicator (fun _ ↦ t ^ k * u) j

/-- Definitional unfolding of `Papers.arxiv_2402_07952.subsetWeightChar`. -/
theorem subsetWeightChar_def (S : Set ℕ) (t u : ℂ) (j k : ℕ) :
    subsetWeightChar S t u j k = S.indicator (fun _ ↦ t ^ k * u) j :=
  rfl

@[simp, grind =]
theorem subsetWeightChar_of_mem {S : Set ℕ} {j : ℕ} (hj : j ∈ S) (t u : ℂ) (k : ℕ) :
    subsetWeightChar S t u j k = t ^ k * u := by
  rw [subsetWeightChar_def, Set.indicator_of_mem hj]

@[simp, grind =]
theorem subsetWeightChar_of_notMem {S : Set ℕ} {j : ℕ} (hj : j ∉ S) (t u : ℂ) (k : ℕ) :
    subsetWeightChar S t u j k = 0 := by
  rw [subsetWeightChar_def, Set.indicator_of_notMem hj]

/-- When all parts of `p` belong to `S`, the Fine weight product of `subsetWeightChar S t u`
evaluates to `t ^ p.parts.card * u ^ p.numDistinctParts`. -/
theorem prod_toFinsupp_subsetWeightChar_of_forall_mem {S : Set ℕ} {n : ℕ} {p : n.Partition}
    (hp : ∀ j ∈ p.parts, j ∈ S) (t u : ℂ) :
    p.parts.toFinsupp.prod (subsetWeightChar S t u) =
      t ^ p.parts.card * u ^ p.numDistinctParts := by
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  have hcongr :
      ∏ j ∈ p.parts.toFinset, subsetWeightChar S t u j (p.parts.toFinsupp j) =
        ∏ j ∈ p.parts.toFinset, (t ^ p.parts.count j * u) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Multiset.toFinsupp_apply, subsetWeightChar_of_mem (hp j (Multiset.mem_toFinset.mp hj))]
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    sum_toFinset_count_eq_card_parts]
  have hu : (∏ _j ∈ p.parts.toFinset, u) = u ^ p.numDistinctParts := by
    rw [Finset.prod_const, ← sum_toFinset_one_eq_numDistinctParts]
    simp [Finset.sum_const]
  rw [hu]

/-- When at least one part of `p` lies outside `S`, the Fine weight product of
`subsetWeightChar S t u` vanishes. -/
theorem prod_toFinsupp_subsetWeightChar_of_not_forall_mem {S : Set ℕ} {n : ℕ} {p : n.Partition}
    (hp : ¬ ∀ j ∈ p.parts, j ∈ S) (t u : ℂ) :
    p.parts.toFinsupp.prod (subsetWeightChar S t u) = 0 := by
  push Not at hp
  obtain ⟨j₀, hj₀_mem, hj₀_not⟩ := hp
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  refine Finset.prod_eq_zero (Multiset.mem_toFinset.mpr hj₀_mem) ?_
  exact subsetWeightChar_of_notMem hj₀_not t u _

/-- Evaluation of the Fine weight product `p.parts.toFinsupp.prod (subsetWeightChar S t u)` on an
arbitrary partition `p : n.Partition` as the indicator of `{q | ∀ j ∈ q.parts, j ∈ S}`. -/
theorem prod_toFinsupp_subsetWeightChar (S : Set ℕ) (t u : ℂ) {n : ℕ} (p : n.Partition) :
    p.parts.toFinsupp.prod (subsetWeightChar S t u) =
      {q : n.Partition | ∀ j ∈ q.parts, j ∈ S}.indicator
        (fun q ↦ t ^ q.parts.card * u ^ q.numDistinctParts) p := by
  classical
  by_cases hp : ∀ j ∈ p.parts, j ∈ S
  · rw [prod_toFinsupp_subsetWeightChar_of_forall_mem hp, Set.indicator_of_mem hp]
  · rw [prod_toFinsupp_subsetWeightChar_of_not_forall_mem hp, Set.indicator_of_notMem hp]

private theorem geom_eulerFactor_eq (t u : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℂ⟦X⟧) + ∑' k : ℕ, (t ^ (k + 1) * u) • (PowerSeries.X : ℂ⟦X⟧) ^ (m * (k + 1)) =
      (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ m) *
        (1 - PowerSeries.C t * PowerSeries.X ^ m)⁻¹ := by
  set Y : ℂ⟦X⟧ := PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ m
  have hm0 : m ≠ 0 := by omega
  have hY0 : PowerSeries.constantCoeff Y = 0 := by
    simp [Y, hm0]
  have h1Y : PowerSeries.constantCoeff (1 - Y) ≠ 0 := by
    simp [hY0]
  have hgeom : (∑' k : ℕ, Y ^ k) = (1 - Y)⁻¹ :=
    (PowerSeries.eq_inv_iff_mul_eq_one h1Y).mpr
      (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hY0)
  have hterm : ∀ k : ℕ,
      (t ^ (k + 1) * u) • (PowerSeries.X : ℂ⟦X⟧) ^ (m * (k + 1)) =
        (PowerSeries.C (t * u) * (PowerSeries.X : ℂ⟦X⟧) ^ m) * Y ^ k := by
    intro k
    rw [PowerSeries.smul_eq_C_mul, pow_add t k 1, pow_one, mul_add, mul_one, pow_add, pow_mul]
    simp only [Y, mul_pow, map_mul, map_pow]
    ring
  simp_rw [hterm]
  have hsum : (∑' k : ℕ, (PowerSeries.C (t * u) * (PowerSeries.X : ℂ⟦X⟧) ^ m) * Y ^ k) =
      (PowerSeries.C (t * u) * (PowerSeries.X : ℂ⟦X⟧) ^ m) * ∑' k : ℕ, Y ^ k :=
    ((PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero hY0).hasSum.map
      (AddMonoidHom.mulLeft _) (continuous_const.mul continuous_id)).tsum_eq
  rw [hsum, hgeom, PowerSeries.eq_mul_inv_iff_mul_eq h1Y, add_mul, one_mul, mul_assoc,
    PowerSeries.inv_mul_cancel _ h1Y, mul_one]
  have hC : PowerSeries.C ((1 - u) * t) = PowerSeries.C t - PowerSeries.C (t * u) := by
    rw [ ← map_sub]
    congr 1
    ring
  rw [hC, sub_mul]
  simp only [Y]
  ring

/-- Closed form of the `(j + 1)`-th Euler factor of `subsetWeightChar S t u` when `j + 1 ∈ S`. -/
theorem eulerFactor_subsetWeightChar_of_mem {S : Set ℕ} {j : ℕ} (hj : j + 1 ∈ S) (t u : ℂ) :
    (1 : ℂ⟦X⟧) +
        ∑' k : ℕ,
          subsetWeightChar S t u (j + 1) (k + 1) •
            (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1) * (k + 1)) =
      (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (j + 1)) *
        (1 - PowerSeries.C t * PowerSeries.X ^ (j + 1))⁻¹ := by
  simp_rw [subsetWeightChar_of_mem hj]
  exact geom_eulerFactor_eq t u (Nat.le_add_left 1 j)

/-- Closed form of the `(j + 1)`-th Euler factor of `subsetWeightChar S t u` when `j + 1 ∉ S`. -/
theorem eulerFactor_subsetWeightChar_of_notMem {S : Set ℕ} {j : ℕ} (hj : j + 1 ∉ S) (t u : ℂ) :
    (1 : ℂ⟦X⟧) +
        ∑' k : ℕ,
          subsetWeightChar S t u (j + 1) (k + 1) •
            (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1) * (k + 1)) = 1 := by
  simp [subsetWeightChar_of_notMem hj]

/-- Closed form of each Euler factor of `subsetWeightChar S t u` in `ℂ⟦X⟧` as a `Set.mulIndicator`
at `j + 1`. -/
theorem eulerFactor_subsetWeightChar (S : Set ℕ) (t u : ℂ) (j : ℕ) :
    (1 : ℂ⟦X⟧) +
        ∑' k : ℕ,
          subsetWeightChar S t u (j + 1) (k + 1) •
            (PowerSeries.X : ℂ⟦X⟧) ^ ((j + 1) * (k + 1)) =
      S.mulIndicator
        (fun m ↦
          (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ m) *
            (1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ m)⁻¹)
        (j + 1) := by
  classical
  by_cases hj : j + 1 ∈ S
  · rw [eulerFactor_subsetWeightChar_of_mem hj, Set.mulIndicator_of_mem hj]
  · rw [eulerFactor_subsetWeightChar_of_notMem hj, Set.mulIndicator_of_notMem hj]

/-- Fine's infinite product identity specialized to `subsetWeightChar S t u` in `ℂ⟦X⟧`. -/
theorem hasProd_subsetWeightChar (S : Set ℕ) (t u : ℂ) :
    HasProd
      (fun j : ℕ ↦
        S.mulIndicator
          (fun m ↦
            (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ m) *
              (1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ m)⁻¹)
          (j + 1))
      (genFun (subsetWeightChar S t u)) := by
  simpa only [eulerFactor_subsetWeightChar] using hasProd_genFun (subsetWeightChar S t u)

private theorem sub_genFun_subsetWeightChar_of_subset {S S' : Set ℕ} (hsub : S' ⊆ S)
    (t u : ℂ) {P : ∀ {n : ℕ}, n.Partition → Prop} [∀ n, DecidablePred (P (n := n))]
    (hP : ∀ {n : ℕ}, 0 < n → ∀ π : n.Partition,
      P π ↔ (∀ j ∈ π.parts, j ∈ S) ∧ ¬ ∀ j ∈ π.parts, j ∈ S') :
    genFun (subsetWeightChar S t u) - genFun (subsetWeightChar S' t u) =
      ∑' n : ℕ+,
        (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) *
          PowerSeries.C
            (∑ π : (n : ℕ).Partition,
              if P π then t ^ π.parts.card * u ^ π.numDistinctParts else 0) := by
  have h0 : PowerSeries.coeff 0
      (genFun (subsetWeightChar S t u) - genFun (subsetWeightChar S' t u)) = 0 := by
    rw [map_sub, coeff_genFun, coeff_genFun]
    apply sub_eq_zero.mpr
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hpS : ∀ j ∈ p.parts, j ∈ S := by simp [partition_zero_parts]
    have hpS' : ∀ j ∈ p.parts, j ∈ S' := by simp [partition_zero_parts]
    rw [prod_toFinsupp_subsetWeightChar_of_forall_mem hpS,
      prod_toFinsupp_subsetWeightChar_of_forall_mem hpS']
  rw [eq_tsum_pnat_X_pow_mul_C h0]
  refine tsum_congr fun n ↦ ?_
  congr 2
  rw [map_sub, coeff_genFun, coeff_genFun, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  by_cases hS' : ∀ j ∈ π.parts, j ∈ S'
  · have hS : ∀ j ∈ π.parts, j ∈ S := fun j hj ↦ hsub (hS' j hj)
    have hnP : ¬ P π := fun h ↦ ((hP n.pos π).mp h).2 hS'
    rw [prod_toFinsupp_subsetWeightChar_of_forall_mem hS,
      prod_toFinsupp_subsetWeightChar_of_forall_mem hS', sub_self, ite_eq_right hnP]
  · by_cases hS : ∀ j ∈ π.parts, j ∈ S
    · have hyP : P π := (hP n.pos π).mpr ⟨hS, hS'⟩
      rw [prod_toFinsupp_subsetWeightChar_of_forall_mem hS,
        prod_toFinsupp_subsetWeightChar_of_not_forall_mem hS', sub_zero, ite_eq_left hyP]
    · have hnP : ¬ P π := fun h ↦ hS ((hP n.pos π).mp h).1
      rw [prod_toFinsupp_subsetWeightChar_of_not_forall_mem hS,
        prod_toFinsupp_subsetWeightChar_of_not_forall_mem hS', sub_zero, ite_eq_right hnP]

private theorem genFun_subsetWeightChar_Ici (t u : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    genFun (subsetWeightChar {j | m ≤ j} t u) =
      (∏' k : ℕ,
        (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ m * PowerSeries.X ^ k)) *
      (∏' k : ℕ,
        (1 - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k))⁻¹ := by
  set F : ℕ → ℂ⟦X⟧ := fun j ↦
    ({r : ℕ | m ≤ r} : Set ℕ).mulIndicator
      (fun r ↦
        (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ r) *
          (1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ r)⁻¹)
      (j + 1)
  have hF : HasProd F (genFun (subsetWeightChar {j | m ≤ j} t u)) :=
    hasProd_subsetWeightChar {j | m ≤ j} t u
  have hshift : HasProd (fun k : ℕ ↦ F (k + (m - 1)))
      (genFun (subsetWeightChar {j | m ≤ j} t u)) := by
    refine ((add_left_injective (m - 1)).hasProd_iff ?_).mpr hF
    intro j hj
    have hlt : j < m - 1 := by
      by_contra hge
      exact hj ⟨j - (m - 1), Nat.sub_add_cancel (Nat.not_lt.mp hge)⟩
    have hnot : j + 1 ∉ ({r : ℕ | m ≤ r} : Set ℕ) := by
      simp only [Set.mem_ofPred_eq]
      omega
    exact Set.mulIndicator_of_notMem hnot _
  have hFk : ∀ k : ℕ, F (k + (m - 1)) =
      (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ m * PowerSeries.X ^ k) *
        (1 - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k)⁻¹ := by
    intro k
    have hmem : k + (m - 1) + 1 ∈ ({r : ℕ | m ≤ r} : Set ℕ) := by
      simp only [Set.mem_ofPred_eq]
      omega
    have heq : k + (m - 1) + 1 = m + k := by omega
    dsimp only [F]
    rw [Set.mulIndicator_of_mem hmem, heq, pow_add, ← mul_assoc, ← mul_assoc]
  have hAB : HasProd
      (fun k : ℕ ↦
        (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ m * PowerSeries.X ^ k) *
          (1 - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k)⁻¹)
      (genFun (subsetWeightChar {j | m ≤ j} t u)) := by
    simpa only [hFk] using hshift
  have hB : HasProd
      (fun k : ℕ ↦ (1 : ℂ⟦X⟧) - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k)
      (∏' k : ℕ, ((1 : ℂ⟦X⟧) - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k)) :=
    (multipliable_one_sub_const_mul_X_pow t hm).hasProd
  have hmul := hAB.mul hB
  have hcancel : ∀ k : ℕ,
      (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ m * PowerSeries.X ^ k) *
          (1 - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k)⁻¹ *
          (1 - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k) =
        1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ m * PowerSeries.X ^ k := by
    intro k
    have hconst : PowerSeries.constantCoeff
        ((1 : ℂ⟦X⟧) - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k) ≠ 0 := by
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hconst, mul_one]
  simp_rw [hcancel] at hmul
  rw [PowerSeries.eq_mul_inv_iff_mul_eq
    (constantCoeff_tprod_one_sub_const_mul_X_pow_ne_zero t hm)]
  exact hmul.tprod_eq.symm

private theorem tprod_one_sub_const_mul_X_pow_step (c : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    (∏' k : ℕ, ((1 : ℂ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ m * PowerSeries.X ^ k)) =
      (1 - PowerSeries.C c * PowerSeries.X ^ m) *
        ∏' k : ℕ, ((1 : ℂ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ (m + 1) * PowerSeries.X ^ k) := by
  have hshift_eq : ∀ k : ℕ,
      (1 : ℂ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ (m + 1) * PowerSeries.X ^ k =
        (1 : ℂ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ m * PowerSeries.X ^ (k + 1) := by
    intro k
    rw [mul_assoc (PowerSeries.C c), mul_assoc (PowerSeries.C c), ← pow_add, ← pow_add,
      show m + 1 + k = m + (k + 1) by omega]
  have hmult : Multipliable fun k : ℕ ↦
      (1 : ℂ⟦X⟧) - PowerSeries.C c * PowerSeries.X ^ m * PowerSeries.X ^ (k + 1) :=
    (multipliable_one_sub_const_mul_X_pow c
      (Nat.le_add_right_of_le hm : 1 ≤ m + 1)).congr hshift_eq
  rw [tprod_eq_zero_mul' hmult, pow_zero, mul_one]
  congr 1
  exact tprod_congr fun k ↦ (hshift_eq k).symm

/-- Generating series in `ℂ⟦X⟧` for unrestricted partitions with fixed smallest part `m ≥ 1`,
obtained by subtracting `genFun` on `{j | m + 1 ≤ j}` from `genFun` on `{j | m ≤ j}`. -/
theorem smallestPart_eq_powerSeries (t u : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.C (t * u) *
        (∏' k : ℕ,
          (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (m + 1) * PowerSeries.X ^ k)) *
        (∏' k : ℕ,
          (1 - PowerSeries.C t * PowerSeries.X ^ m * PowerSeries.X ^ k))⁻¹ *
        (PowerSeries.X : ℂ⟦X⟧) ^ m =
      ∑' n : ℕ+,
        (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) *
          PowerSeries.C
            (∑ π : (n : ℕ).Partition,
              if π.smallestPart = m then t ^ π.parts.card * u ^ π.numDistinctParts else 0) := by
  have hsub : ({j : ℕ | m + 1 ≤ j} : Set ℕ) ⊆ {j : ℕ | m ≤ j} := fun j hj ↦ by
    simp only [Set.mem_ofPred_eq] at hj ⊢
    omega
  have hdiff := sub_genFun_subsetWeightChar_of_subset hsub t u
    (P := fun π ↦ π.smallestPart = m) (fun {n} hn π ↦ by
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hsm
        refine ⟨fun j hj ↦ hsm ▸ smallestPart_le_of_mem hj, fun hall ↦ ?_⟩
        have := hall π.smallestPart (smallestPart_mem_parts hn π)
        omega
      · rintro ⟨hall1, hnall2⟩
        have hle1 : m ≤ π.smallestPart := hall1 _ (smallestPart_mem_parts hn π)
        have hlt2 : ¬ m + 1 ≤ π.smallestPart := fun h ↦
          hnall2 fun j hj ↦ h.trans (smallestPart_le_of_mem hj)
        omega)
  rw [← hdiff, genFun_subsetWeightChar_Ici t u hm,
    genFun_subsetWeightChar_Ici t u (by omega : 1 ≤ m + 1),
    tprod_one_sub_const_mul_X_pow_step ((1 - u) * t) hm]
  set P : ℂ⟦X⟧ :=
    ∏' k : ℕ, (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (m + 1) * PowerSeries.X ^ k)
  set Q₁ : ℂ⟦X⟧ :=
    ∏' k : ℕ, (1 - PowerSeries.C t * PowerSeries.X ^ (m + 1) * PowerSeries.X ^ k)
  set F₀ : ℂ⟦X⟧ := 1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ m
  have hQ : (∏' k : ℕ, (1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ m * PowerSeries.X ^ k)) =
      F₀ * Q₁ := tprod_one_sub_const_mul_X_pow_step t hm
  have hF₀ : PowerSeries.constantCoeff F₀ ≠ 0 := by
    have hm0 : m ≠ 0 := by omega
    simp [F₀, hm0]
  have hQ₁_eq : Q₁⁻¹ = F₀ * (F₀ * Q₁)⁻¹ := by
    rw [PowerSeries.mul_inv_rev, mul_comm Q₁⁻¹, ← mul_assoc, PowerSeries.mul_inv_cancel F₀ hF₀,
      one_mul]
  rw [hQ, hQ₁_eq]
  have hC : (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ m) - F₀ =
      PowerSeries.C (t * u) * (PowerSeries.X : ℂ⟦X⟧) ^ m := by
    dsimp only [F₀]
    have : PowerSeries.C t - PowerSeries.C ((1 - u) * t) = PowerSeries.C (t * u) := by
      rw [← map_sub]
      congr 1
      ring
    calc
      (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ m) -
          (1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ m)
        = (PowerSeries.C t - PowerSeries.C ((1 - u) * t)) * (PowerSeries.X : ℂ⟦X⟧) ^ m := by ring
      _ = PowerSeries.C (t * u) * (PowerSeries.X : ℂ⟦X⟧) ^ m := by rw [this]
  calc
    PowerSeries.C (t * u) * P * (F₀ * Q₁)⁻¹ * (PowerSeries.X : ℂ⟦X⟧) ^ m
      = (PowerSeries.C (t * u) * (PowerSeries.X : ℂ⟦X⟧) ^ m) * P * (F₀ * Q₁)⁻¹ := by ring
    _ = ((1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ m) - F₀) *
          P * (F₀ * Q₁)⁻¹ := by rw [← hC]
    _ = (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ m) * P * (F₀ * Q₁)⁻¹ -
          P * (F₀ * (F₀ * Q₁)⁻¹) := by ring

private theorem inv_prod_powerSeries {ι : Type*} (s : Finset ι) (f : ι → ℂ⟦X⟧) :
    (∏ k ∈ s, f k)⁻¹ = ∏ k ∈ s, (f k)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← map_one PowerSeries.C, PowerSeries.C_inv, inv_one,
      map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, PowerSeries.mul_inv_rev, ih, mul_comm]

private theorem genFun_subsetWeightChar_Icc_shift (t u : ℂ) (i l : ℕ) :
    genFun (subsetWeightChar {j | i + 1 ≤ j ∧ j ≤ i + l} t u) =
      TauCeti.qPochhammer
          (PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X l *
        (TauCeti.qPochhammer
          (PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X l)⁻¹ := by
  rw [genFun_eq_tprod]
  simp_rw [eulerFactor_subsetWeightChar]
  rw [tprod_eq_prod (s := Finset.Ico i (i + l))]
  · rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    have hterm : ∀ k ∈ Finset.range l,
        ({j : ℕ | i + 1 ≤ j ∧ j ≤ i + l} : Set ℕ).mulIndicator
            (fun m ↦
              (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ m) *
                (1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ m)⁻¹)
            (i + k + 1) =
          (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1) *
              PowerSeries.X ^ k) *
            (1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1) * PowerSeries.X ^ k)⁻¹ := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hmem : i + k + 1 ∈ ({j : ℕ | i + 1 ≤ j ∧ j ≤ i + l} : Set ℕ) := by
        simp only [Set.mem_ofPred_eq]
        omega
      have heq : i + k + 1 = (i + 1) + k := by omega
      rw [Set.mulIndicator_of_mem hmem, heq, pow_add, ← mul_assoc, ← mul_assoc]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← inv_prod_powerSeries,
      ← TauCeti.qPochhammer_def, ← TauCeti.qPochhammer_def]
  · intro j hj
    rw [Finset.mem_Ico] at hj
    have hnot : j + 1 ∉ ({r : ℕ | i + 1 ≤ r ∧ r ≤ i + l} : Set ℕ) := by
      simp only [Set.mem_ofPred_eq]
      omega
    exact Set.mulIndicator_of_notMem hnot _

private theorem genFun_subsetWeightChar_Iic (t u : ℂ) (l : ℕ) :
    genFun (subsetWeightChar {j | j ≤ l} t u) =
      TauCeti.qPochhammer (PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧)) PowerSeries.X l *
        (TauCeti.qPochhammer (PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧)) PowerSeries.X l)⁻¹ := by
  have heq : genFun (subsetWeightChar {j | j ≤ l} t u) =
      genFun (subsetWeightChar {j | 0 + 1 ≤ j ∧ j ≤ 0 + l} t u) := by
    ext n
    rw [coeff_genFun, coeff_genFun]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.prod, Finsupp.prod, Multiset.toFinsupp_support]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjpos : 0 + 1 ≤ j := p.parts_pos (Multiset.mem_toFinset.mp hj)
    simp only [subsetWeightChar_def, Set.indicator, Set.mem_ofPred_eq, zero_add, hjpos, true_and]
  simpa only [zero_add, pow_one] using heq.trans (genFun_subsetWeightChar_Icc_shift t u 0 l)

private theorem qPochhammer_sub_pred_powerSeries (t u : ℂ) (i : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.qPochhammer
        (PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X m *
      (TauCeti.qPochhammer
        (PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X m)⁻¹ -
    TauCeti.qPochhammer
        (PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X (m - 1) *
      (TauCeti.qPochhammer
        (PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X (m - 1))⁻¹ =
    PowerSeries.C (t * u) *
      TauCeti.qPochhammer
        (PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X (m - 1) *
      (TauCeti.qPochhammer
        (PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)) PowerSeries.X m)⁻¹ *
      (PowerSeries.X : ℂ⟦X⟧) ^ (m + i) := by
  set A : ℂ⟦X⟧ := PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)
  set B : ℂ⟦X⟧ := PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1)
  have hm_eq : m = (m - 1) + 1 := by omega
  have hA : TauCeti.qPochhammer A PowerSeries.X m =
      TauCeti.qPochhammer A PowerSeries.X (m - 1) * (1 - A * PowerSeries.X ^ (m - 1)) := by
    conv_lhs => rw [hm_eq]
    exact TauCeti.qPochhammer_succ A PowerSeries.X (m - 1)
  have hB : TauCeti.qPochhammer B PowerSeries.X m =
      TauCeti.qPochhammer B PowerSeries.X (m - 1) * (1 - B * PowerSeries.X ^ (m - 1)) := by
    conv_lhs => rw [hm_eq]
    exact TauCeti.qPochhammer_succ B PowerSeries.X (m - 1)
  set F : ℂ⟦X⟧ := 1 - B * (PowerSeries.X : ℂ⟦X⟧) ^ (m - 1)
  have hF0 : PowerSeries.constantCoeff F ≠ 0 := by
    simp [F, B]
  have hinv : (TauCeti.qPochhammer B PowerSeries.X (m - 1))⁻¹ =
      F * (TauCeti.qPochhammer B PowerSeries.X m)⁻¹ := by
    rw [hB, PowerSeries.mul_inv_rev, ← mul_assoc, PowerSeries.mul_inv_cancel F hF0, one_mul]
  have hBA : (1 - A * (PowerSeries.X : ℂ⟦X⟧) ^ (m - 1)) - F =
      PowerSeries.C (t * u) * (PowerSeries.X : ℂ⟦X⟧) ^ (m + i) := by
    dsimp only [F, A, B]
    have hpow : (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1) * PowerSeries.X ^ (m - 1) =
        PowerSeries.X ^ (m + i) := by
      rw [← pow_add]
      congr 1
      omega
    have hC : PowerSeries.C t - PowerSeries.C ((1 - u) * t) = PowerSeries.C (t * u) := by
      rw [← map_sub]
      congr 1
      ring
    calc
      (1 - PowerSeries.C ((1 - u) * t) * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1) *
            PowerSeries.X ^ (m - 1)) -
          (1 - PowerSeries.C t * (PowerSeries.X : ℂ⟦X⟧) ^ (i + 1) * PowerSeries.X ^ (m - 1))
        = (PowerSeries.C t - PowerSeries.C ((1 - u) * t)) *
            ((PowerSeries.X : ℂ⟦X⟧) ^ (i + 1) * PowerSeries.X ^ (m - 1)) := by ring
      _ = PowerSeries.C (t * u) * (PowerSeries.X : ℂ⟦X⟧) ^ (m + i) := by rw [hC, hpow]
  rw [hA, hinv]
  calc
    TauCeti.qPochhammer A PowerSeries.X (m - 1) * (1 - A * PowerSeries.X ^ (m - 1)) *
        (TauCeti.qPochhammer B PowerSeries.X m)⁻¹ -
      TauCeti.qPochhammer A PowerSeries.X (m - 1) *
        (F * (TauCeti.qPochhammer B PowerSeries.X m)⁻¹)
      = TauCeti.qPochhammer A PowerSeries.X (m - 1) *
          ((1 - A * PowerSeries.X ^ (m - 1)) - F) *
          (TauCeti.qPochhammer B PowerSeries.X m)⁻¹ := by ring
    _ = PowerSeries.C (t * u) * TauCeti.qPochhammer A PowerSeries.X (m - 1) *
          (TauCeti.qPochhammer B PowerSeries.X m)⁻¹ *
          (PowerSeries.X : ℂ⟦X⟧) ^ (m + i) := by
        rw [hBA]
        ring

/-- Generating series in `ℂ⟦X⟧` for unrestricted partitions with fixed largest part `m ≥ 1`,
obtained by subtracting `genFun` on `{j | j ≤ m - 1}` from `genFun` on `{j | j ≤ m}`. -/
theorem largestPart_eq_powerSeries (t u : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.C (t * u) *
        TauCeti.qPochhammer
          (PowerSeries.C ((1 - u) * t) * PowerSeries.X) PowerSeries.X (m - 1) *
        (TauCeti.qPochhammer
          (PowerSeries.C t * PowerSeries.X) PowerSeries.X m)⁻¹ *
        (PowerSeries.X : ℂ⟦X⟧) ^ m =
      ∑' n : ℕ+,
        (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) *
          PowerSeries.C
            (∑ π : (n : ℕ).Partition,
              if π.largestPart = m then t ^ π.parts.card * u ^ π.numDistinctParts else 0) := by
  have hsub : ({j : ℕ | j ≤ m - 1} : Set ℕ) ⊆ {j : ℕ | j ≤ m} := fun j hj ↦ by
    simp only [Set.mem_ofPred_eq] at hj ⊢
    omega
  have hdiff := sub_genFun_subsetWeightChar_of_subset hsub t u
    (P := fun π ↦ π.largestPart = m) (fun {n} hn π ↦ by
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hlg
        refine ⟨fun j hj ↦ hlg ▸ le_largestPart_of_mem hj, fun hall ↦ ?_⟩
        have := hall π.largestPart (largestPart_mem_parts hn π)
        omega
      · rintro ⟨hall1, hnall2⟩
        have hle1 : π.largestPart ≤ m := hall1 _ (largestPart_mem_parts hn π)
        have hgt2 : ¬ π.largestPart ≤ m - 1 := fun h ↦
          hnall2 fun j hj ↦ (le_largestPart_of_mem hj).trans h
        omega)
  rw [← hdiff, genFun_subsetWeightChar_Iic t u m, genFun_subsetWeightChar_Iic t u (m - 1)]
  simpa only [zero_add, pow_one, add_zero] using (qPochhammer_sub_pred_powerSeries t u 0 hm).symm

/-- Generating series in `ℂ⟦X⟧` for partitions whose smallest part is at least `i + 1` and whose
largest part equals `i + m` (`m ≥ 1`), obtained by subtracting `genFun` on
`{j | i + 1 ≤ j ∧ j ≤ i + m - 1}` from `genFun` on `{j | i + 1 ≤ j ∧ j ≤ i + m}`. -/
theorem largestPart_eq_and_smallestPart_ge_powerSeries (t u : ℂ) {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    PowerSeries.C (t * u) *
        TauCeti.qPochhammer
          (PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (i + 1)) PowerSeries.X (m - 1) *
        (TauCeti.qPochhammer
          (PowerSeries.C t * PowerSeries.X ^ (i + 1)) PowerSeries.X m)⁻¹ *
        (PowerSeries.X : ℂ⟦X⟧) ^ (m + i) =
      ∑' n : ℕ+,
        (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) *
          PowerSeries.C
            (∑ π : (n : ℕ).Partition,
              if i + 1 ≤ π.smallestPart ∧ π.largestPart = i + m then
                t ^ π.parts.card * u ^ π.numDistinctParts
              else 0) := by
  have hsub : ({j : ℕ | i + 1 ≤ j ∧ j ≤ i + m - 1} : Set ℕ) ⊆
      {j : ℕ | i + 1 ≤ j ∧ j ≤ i + m} := fun j hj ↦ by
    simp only [Set.mem_ofPred_eq] at hj ⊢
    omega
  have hdiff := sub_genFun_subsetWeightChar_of_subset hsub t u
    (P := fun π ↦ i + 1 ≤ π.smallestPart ∧ π.largestPart = i + m) (fun {n} hn π ↦ by
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hsm, hlg⟩
        refine ⟨fun j hj ↦ ⟨hsm.trans (smallestPart_le_of_mem hj),
            hlg ▸ le_largestPart_of_mem hj⟩, fun hall ↦ ?_⟩
        have := (hall π.largestPart (largestPart_mem_parts hn π)).2
        omega
      · rintro ⟨hall1, hnall2⟩
        have hsm : i + 1 ≤ π.smallestPart := (hall1 _ (smallestPart_mem_parts hn π)).1
        have hlg : π.largestPart ≤ i + m := (hall1 _ (largestPart_mem_parts hn π)).2
        have hgt : ¬ π.largestPart ≤ i + m - 1 := fun h ↦
          hnall2 fun j hj ↦
            ⟨hsm.trans (smallestPart_le_of_mem hj), (le_largestPart_of_mem hj).trans h⟩
        refine ⟨hsm, by omega⟩)
  have hshift_sub : i + m - 1 = i + (m - 1) := by omega
  have hS' : ({j : ℕ | i + 1 ≤ j ∧ j ≤ i + m - 1} : Set ℕ) =
      {j : ℕ | i + 1 ≤ j ∧ j ≤ i + (m - 1)} := by simp only [hshift_sub]
  rw [← hdiff, hS', genFun_subsetWeightChar_Icc_shift t u i m,
    genFun_subsetWeightChar_Icc_shift t u i (m - 1)]
  exact (qPochhammer_sub_pred_powerSeries t u i hm).symm

/-! ### Section 4: Weighted Extremal-Part Generating Series and Coefficient Extractions -/

private theorem tsum_pnat_C_mul_eq {a : ℕ → ℂ} {G : ℕ+ → ℂ⟦X⟧} {W : ℕ → ∀ d : ℕ, d.Partition → ℂ}
    {target : ∀ d : ℕ, d.Partition → ℂ}
    (hsum : Summable fun m : ℕ+ ↦ PowerSeries.C (a m) * G m)
    (hG0 : ∀ m : ℕ+, PowerSeries.coeff 0 (G m) = 0)
    (hGpos : ∀ (m : ℕ+) {d : ℕ}, 0 < d →
      PowerSeries.coeff d (G m) = ∑ π : d.Partition, W m d π)
    (hW_supp : ∀ {d : ℕ}, 0 < d → ∀ π : d.Partition,
      Summable fun m : ℕ+ ↦ a m * W m d π)
    (hW_eval : ∀ {d : ℕ}, 0 < d → ∀ π : d.Partition,
      (∑' m : ℕ+, a m * W m d π) = target d π) :
    (∑' m : ℕ+, PowerSeries.C (a m) * G m) =
      ∑' n : ℕ+, (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) *
        PowerSeries.C (∑ π : (n : ℕ).Partition, target (n : ℕ) π) := by
  ext d
  rw [hsum.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℂ d)]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [coeff_tsum_pnat_X_pow_mul_C_zero]
    have h0 : ∀ m : ℕ+, PowerSeries.coeff 0 (PowerSeries.C (a m) * G m) = 0 := fun m ↦ by
      rw [PowerSeries.coeff_C_mul, hG0 m, mul_zero]
    simp [h0]
  · rw [coeff_tsum_pnat_X_pow_mul_C_pos _ hd]
    have hstep : ∀ m : ℕ+,
        PowerSeries.coeff d (PowerSeries.C (a m) * G m) =
          ∑ π : d.Partition, a m * W m d π := fun m ↦ by
      rw [PowerSeries.coeff_C_mul, hGpos m hd, Finset.mul_sum]
    simp_rw [hstep]
    rw [Summable.tsum_finsetSum (fun π _ ↦ hW_supp hd π)]
    exact Finset.sum_congr rfl fun π _ ↦ hW_eval hd π

/-- Generating series identity in `ℂ⟦X⟧` weighting unrestricted partitions `π` by
`t ^ π.parts.card * u ^ π.numDistinctParts * a π.smallestPart` for an arbitrary complex sequence
`a : ℕ → ℂ` and parameters `t u : ℂ`. -/
theorem tsum_smallestPart_powerSeries (a : ℕ → ℂ) (t u : ℂ) :
    (∑' n : ℕ+,
        PowerSeries.C (a n) *
          (PowerSeries.C (t * u) *
            (∏' k : ℕ,
              (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ ((n : ℕ) + 1) *
                PowerSeries.X ^ k)) *
            (∏' k : ℕ,
              (1 - PowerSeries.C t * PowerSeries.X ^ (n : ℕ) * PowerSeries.X ^ k))⁻¹) *
          (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ)) =
      ∑' n : ℕ+,
        (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) *
          PowerSeries.C
            (∑ π : (n : ℕ).Partition,
              t ^ π.parts.card * u ^ π.numDistinctParts * a π.smallestPart) := by
  simp_rw [mul_assoc (PowerSeries.C (a _))]
  have hsum : Summable fun m : ℕ+ ↦
      PowerSeries.C (a m) *
        ((PowerSeries.C (t * u) *
          (∏' k : ℕ,
            (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ ((m : ℕ) + 1) *
              PowerSeries.X ^ k)) *
          (∏' k : ℕ,
            (1 - PowerSeries.C t * PowerSeries.X ^ (m : ℕ) * PowerSeries.X ^ k))⁻¹) *
          (PowerSeries.X : ℂ⟦X⟧) ^ (m : ℕ)) := by
    simpa only [mul_assoc (PowerSeries.C (a _))] using
      summable_smallestPart_lhs a t u
  refine tsum_pnat_C_mul_eq hsum
    (W := fun m d π ↦
      if π.smallestPart = m then t ^ π.parts.card * u ^ π.numDistinctParts else 0)
    (target := fun d π ↦ t ^ π.parts.card * u ^ π.numDistinctParts * a π.smallestPart)
    ?_ ?_ ?_ ?_
  · intro m
    rw [smallestPart_eq_powerSeries t u (Nat.succ_le_of_lt m.pos), coeff_tsum_pnat_X_pow_mul_C_zero]
  · intro m d hd
    rw [smallestPart_eq_powerSeries t u (Nat.succ_le_of_lt m.pos),
      coeff_tsum_pnat_X_pow_mul_C_pos _ hd]
    rfl
  · intro d hd π
    let m₀ : ℕ+ := ⟨π.smallestPart, smallestPart_pos hd π⟩
    refine summable_of_ne_finset_zero (s := {m₀}) fun m hm ↦ ?_
    have hm' : m ≠ m₀ := by simpa using hm
    have hne : π.smallestPart ≠ (m : ℕ) := fun h ↦ hm' (PNat.eq h.symm)
    rw [ite_eq_right hne, mul_zero]
  · intro d hd π
    let m₀ : ℕ+ := ⟨π.smallestPart, smallestPart_pos hd π⟩
    rw [tsum_eq_single m₀]
    · simp [m₀, mul_comm]
    · intro m hm
      have hne : π.smallestPart ≠ (m : ℕ) := fun h ↦ hm (PNat.eq h.symm)
      rw [ite_eq_right hne, mul_zero]

/-- Coefficient extraction at degree `n > 0` for the weighted smallest-part generating series. -/
theorem coeff_tsum_smallestPart (a : ℕ → ℂ) (t u : ℂ) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n
        (∑' m : ℕ+,
          PowerSeries.C (a m) *
            (PowerSeries.C (t * u) *
              (∏' k : ℕ,
                (1 - PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ ((m : ℕ) + 1) *
                  PowerSeries.X ^ k)) *
              (∏' k : ℕ,
                (1 - PowerSeries.C t * PowerSeries.X ^ (m : ℕ) * PowerSeries.X ^ k))⁻¹) *
            (PowerSeries.X : ℂ⟦X⟧) ^ (m : ℕ)) =
      ∑ π : n.Partition, t ^ π.parts.card * u ^ π.numDistinctParts * a π.smallestPart := by
  rw [tsum_smallestPart_powerSeries a t u, coeff_tsum_pnat_X_pow_mul_C_pos _ hn]
  rfl

/-- Generating series identity in `ℂ⟦X⟧` weighting unrestricted partitions `π` by
`t ^ π.parts.card * u ^ π.numDistinctParts * a π.largestPart` for an arbitrary complex sequence
`a : ℕ → ℂ` and parameters `t u : ℂ`. -/
theorem tsum_largestPart_powerSeries (a : ℕ → ℂ) (t u : ℂ) :
    (∑' n : ℕ+,
        PowerSeries.C (a n) *
          (PowerSeries.C (t * u) *
            TauCeti.qPochhammer
              (PowerSeries.C ((1 - u) * t) * PowerSeries.X) PowerSeries.X ((n : ℕ) - 1) *
            (TauCeti.qPochhammer
              (PowerSeries.C t * PowerSeries.X) PowerSeries.X (n : ℕ))⁻¹) *
          (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ)) =
      ∑' n : ℕ+,
        (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) *
          PowerSeries.C
            (∑ π : (n : ℕ).Partition,
              t ^ π.parts.card * u ^ π.numDistinctParts * a π.largestPart) := by
  simp_rw [mul_assoc (PowerSeries.C (a _))]
  have hsum : Summable fun m : ℕ+ ↦
      PowerSeries.C (a m) *
        ((PowerSeries.C (t * u) *
          TauCeti.qPochhammer
            (PowerSeries.C ((1 - u) * t) * PowerSeries.X) PowerSeries.X ((m : ℕ) - 1) *
          (TauCeti.qPochhammer
            (PowerSeries.C t * PowerSeries.X) PowerSeries.X (m : ℕ))⁻¹) *
          (PowerSeries.X : ℂ⟦X⟧) ^ (m : ℕ)) := by
    simpa only [mul_assoc (PowerSeries.C (a _))] using
      summable_largestPart_lhs a t u
  refine tsum_pnat_C_mul_eq hsum
    (W := fun m d π ↦
      if π.largestPart = m then t ^ π.parts.card * u ^ π.numDistinctParts else 0)
    (target := fun d π ↦ t ^ π.parts.card * u ^ π.numDistinctParts * a π.largestPart)
    ?_ ?_ ?_ ?_
  · intro m
    rw [largestPart_eq_powerSeries t u (Nat.succ_le_of_lt m.pos), coeff_tsum_pnat_X_pow_mul_C_zero]
  · intro m d hd
    rw [largestPart_eq_powerSeries t u (Nat.succ_le_of_lt m.pos),
      coeff_tsum_pnat_X_pow_mul_C_pos _ hd]
    rfl
  · intro d hd π
    let m₀ : ℕ+ := ⟨π.largestPart, largestPart_pos hd π⟩
    refine summable_of_ne_finset_zero (s := {m₀}) fun m hm ↦ ?_
    have hm' : m ≠ m₀ := by simpa using hm
    have hne : π.largestPart ≠ (m : ℕ) := fun h ↦ hm' (PNat.eq h.symm)
    rw [ite_eq_right hne, mul_zero]
  · intro d hd π
    let m₀ : ℕ+ := ⟨π.largestPart, largestPart_pos hd π⟩
    rw [tsum_eq_single m₀]
    · simp [m₀, mul_comm]
    · intro m hm
      have hne : π.largestPart ≠ (m : ℕ) := fun h ↦ hm (PNat.eq h.symm)
      rw [ite_eq_right hne, mul_zero]

/-- Coefficient extraction at degree `n > 0` for the weighted largest-part generating series. -/
theorem coeff_tsum_largestPart (a : ℕ → ℂ) (t u : ℂ) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n
        (∑' m : ℕ+,
          PowerSeries.C (a m) *
            (PowerSeries.C (t * u) *
              TauCeti.qPochhammer
                (PowerSeries.C ((1 - u) * t) * PowerSeries.X) PowerSeries.X ((m : ℕ) - 1) *
              (TauCeti.qPochhammer
                (PowerSeries.C t * PowerSeries.X) PowerSeries.X (m : ℕ))⁻¹) *
            (PowerSeries.X : ℂ⟦X⟧) ^ (m : ℕ)) =
      ∑ π : n.Partition, t ^ π.parts.card * u ^ π.numDistinctParts * a π.largestPart := by
  rw [tsum_largestPart_powerSeries a t u, coeff_tsum_pnat_X_pow_mul_C_pos _ hn]
  rfl

private theorem inner_tsum_range_restricted_coeff (t u : ℂ) (m : ℕ+) {d : ℕ} (hd : 0 < d) :
    PowerSeries.coeff d
        (∑' i : ℕ,
          PowerSeries.C (t * u) *
            TauCeti.qPochhammer
              (PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (i + 1)) PowerSeries.X ((m : ℕ) - 1) *
            (TauCeti.qPochhammer
              (PowerSeries.C t * PowerSeries.X ^ (i + 1)) PowerSeries.X (m : ℕ))⁻¹ *
            (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + i)) =
      ∑ π : d.Partition,
        if π.largestPart - π.smallestPart + 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ π.largestPart then
          t ^ π.parts.card * u ^ π.numDistinctParts
        else 0 := by
  rw [(summable_largestPart_sub_smallestPart_inner t u (m : ℕ)).map_tsum _
    (PowerSeries.WithPiTopology.continuous_coeff ℂ d)]
  have hstep : ∀ i : ℕ,
      PowerSeries.coeff d
        (PowerSeries.C (t * u) *
          TauCeti.qPochhammer
            (PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (i + 1)) PowerSeries.X ((m : ℕ) - 1) *
          (TauCeti.qPochhammer
            (PowerSeries.C t * PowerSeries.X ^ (i + 1)) PowerSeries.X (m : ℕ))⁻¹ *
          (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + i)) =
      ∑ π : d.Partition,
        if i + 1 ≤ π.smallestPart ∧ π.largestPart = i + (m : ℕ) then
          t ^ π.parts.card * u ^ π.numDistinctParts
        else 0 := by
    intro i
    rw [largestPart_eq_and_smallestPart_ge_powerSeries t u (Nat.succ_le_of_lt m.pos) i,
      coeff_tsum_pnat_X_pow_mul_C_pos _ hd]
    rfl
  simp_rw [hstep]
  have hfin : ∀ π ∈ (Finset.univ : Finset d.Partition),
      Summable fun i : ℕ ↦
        if i + 1 ≤ π.smallestPart ∧ π.largestPart = i + (m : ℕ) then
          t ^ π.parts.card * u ^ π.numDistinctParts
        else 0 := by
    intro π _
    refine summable_of_ne_finset_zero (s := {π.largestPart - (m : ℕ)}) fun i hi ↦ ?_
    have hi' : i ≠ π.largestPart - (m : ℕ) := by simpa using hi
    have hnot : ¬ (i + 1 ≤ π.smallestPart ∧ π.largestPart = i + (m : ℕ)) := by omega
    exact ite_eq_right hnot
  rw [Summable.tsum_finsetSum hfin]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  have hs_pos : 0 < π.smallestPart := smallestPart_pos hd π
  have hsl : π.smallestPart ≤ π.largestPart := smallestPart_le_largestPart π
  rw [tsum_eq_single (π.largestPart - (m : ℕ))]
  · by_cases hcond : π.largestPart - π.smallestPart + 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ π.largestPart
    · have hi : π.largestPart - (m : ℕ) + 1 ≤ π.smallestPart ∧
          π.largestPart = π.largestPart - (m : ℕ) + (m : ℕ) := by omega
      rw [ite_eq_left hi, ite_eq_left hcond]
    · have hni : ¬ (π.largestPart - (m : ℕ) + 1 ≤ π.smallestPart ∧
          π.largestPart = π.largestPart - (m : ℕ) + (m : ℕ)) := by omega
      rw [ite_eq_right hni, ite_eq_right hcond]
  · intro i hi
    have hni : ¬ (i + 1 ≤ π.smallestPart ∧ π.largestPart = i + (m : ℕ)) := by omega
    exact ite_eq_right hni

private def shiftSmallestPartEmb {d : ℕ} (π : d.Partition) : ℕ ↪ ℕ+ :=
  ⟨fun j ↦ ⟨π.largestPart - π.smallestPart + (j + 1), by omega⟩, fun j₁ j₂ h ↦ by
    have := congrArg PNat.val h
    change π.largestPart - π.smallestPart + (j₁ + 1) =
      π.largestPart - π.smallestPart + (j₂ + 1) at this
    omega⟩

private theorem coe_shiftSmallestPartEmb {d : ℕ} (π : d.Partition) (k : ℕ) :
    (shiftSmallestPartEmb π k : ℕ) = π.largestPart - π.smallestPart + (k + 1) :=
  rfl

private theorem not_mem_range_shiftSmallestPartEmb {d : ℕ} (π : d.Partition) {m : ℕ+}
    (hm : m ∉ (Finset.range π.smallestPart).map (shiftSmallestPartEmb π)) :
    ¬ (π.largestPart - π.smallestPart + 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ π.largestPart) := by
  have hsl : π.smallestPart ≤ π.largestPart := smallestPart_le_largestPart π
  rintro ⟨h1, h2⟩
  apply hm
  rw [Finset.mem_map]
  refine ⟨(m : ℕ) - (π.largestPart - π.smallestPart + 1), ?_, ?_⟩
  · rw [Finset.mem_range]
    omega
  · apply PNat.eq
    rw [coe_shiftSmallestPartEmb]
    omega

/-- Generating series identity in `ℂ⟦X⟧` weighting unrestricted partitions `π` by
`t ^ π.parts.card * u ^ π.numDistinctParts` times
`∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j)` for an arbitrary
complex sequence `a : ℕ → ℂ` and parameters `t u : ℂ`. -/
theorem tsum_largestPart_sub_smallestPart_powerSeries (a : ℕ → ℂ) (t u : ℂ) :
    (∑' n : ℕ+,
        PowerSeries.C (a n) *
          ∑' i : ℕ,
            PowerSeries.C (t * u) *
              TauCeti.qPochhammer
                (PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (i + 1))
                PowerSeries.X ((n : ℕ) - 1) *
              (TauCeti.qPochhammer
                (PowerSeries.C t * PowerSeries.X ^ (i + 1)) PowerSeries.X (n : ℕ))⁻¹ *
              (PowerSeries.X : ℂ⟦X⟧) ^ ((n : ℕ) + i)) =
      ∑' n : ℕ+,
        (PowerSeries.X : ℂ⟦X⟧) ^ (n : ℕ) *
          PowerSeries.C
            (∑ π : (n : ℕ).Partition,
              t ^ π.parts.card * u ^ π.numDistinctParts *
                ∑ j ∈ Finset.Icc 1 π.smallestPart,
                  a (π.largestPart - π.smallestPart + j)) := by
  refine tsum_pnat_C_mul_eq (summable_largestPart_sub_smallestPart_lhs a t u)
    (W := fun m d π ↦
      if π.largestPart - π.smallestPart + 1 ≤ (m : ℕ) ∧ (m : ℕ) ≤ π.largestPart then
        t ^ π.parts.card * u ^ π.numDistinctParts
      else 0)
    (target := fun d π ↦
      t ^ π.parts.card * u ^ π.numDistinctParts *
        ∑ j ∈ Finset.Icc 1 π.smallestPart, a (π.largestPart - π.smallestPart + j))
    ?_ ?_ ?_ ?_
  · intro m
    rw [(summable_largestPart_sub_smallestPart_inner t u (m : ℕ)).map_tsum _
      (PowerSeries.WithPiTopology.continuous_coeff ℂ 0)]
    have h0 : ∀ i : ℕ,
        PowerSeries.coeff 0
          (PowerSeries.C (t * u) *
            TauCeti.qPochhammer
              (PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (i + 1)) PowerSeries.X ((m : ℕ) - 1) *
            (TauCeti.qPochhammer
              (PowerSeries.C t * PowerSeries.X ^ (i + 1)) PowerSeries.X (m : ℕ))⁻¹ *
            (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + i)) = 0 := by
      intro i
      rw [largestPart_eq_and_smallestPart_ge_powerSeries t u (Nat.succ_le_of_lt m.pos) i,
        coeff_tsum_pnat_X_pow_mul_C_zero]
    simp only [h0, tsum_zero]
  · intro m d hd
    exact inner_tsum_range_restricted_coeff t u m hd
  · intro d _ π
    refine summable_of_ne_finset_zero
      (s := (Finset.range π.smallestPart).map (shiftSmallestPartEmb π)) fun m hm ↦ ?_
    rw [ite_eq_right (not_mem_range_shiftSmallestPartEmb π hm), mul_zero]
  · intro d _ π
    have hsl : π.smallestPart ≤ π.largestPart := smallestPart_le_largestPart π
    rw [tsum_eq_sum (s := (Finset.range π.smallestPart).map (shiftSmallestPartEmb π))]
    · rw [Finset.sum_map]
      have hterm : ∀ k ∈ Finset.range π.smallestPart,
          a (shiftSmallestPartEmb π k) *
              (if π.largestPart - π.smallestPart + 1 ≤ (shiftSmallestPartEmb π k : ℕ) ∧
                  (shiftSmallestPartEmb π k : ℕ) ≤ π.largestPart then
                t ^ π.parts.card * u ^ π.numDistinctParts
              else 0) =
            t ^ π.parts.card * u ^ π.numDistinctParts *
              a (π.largestPart - π.smallestPart + (k + 1)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hcond : π.largestPart - π.smallestPart + 1 ≤ (shiftSmallestPartEmb π k : ℕ) ∧
            (shiftSmallestPartEmb π k : ℕ) ≤ π.largestPart := by
          rw [coe_shiftSmallestPartEmb]
          omega
        rw [ite_eq_left hcond, mul_comm, coe_shiftSmallestPartEmb]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk
        rw [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ h
        dsimp only at h
        omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
          Nat.sub_add_cancel hj.1⟩
      · intro k _
        rfl
    · intro m hm
      rw [ite_eq_right (not_mem_range_shiftSmallestPartEmb π hm), mul_zero]

/-- Coefficient extraction at degree `n > 0` for the weighted joint extremal-part generating
series. -/
theorem coeff_tsum_largestPart_sub_smallestPart (a : ℕ → ℂ) (t u : ℂ) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n
        (∑' m : ℕ+,
          PowerSeries.C (a m) *
            ∑' i : ℕ,
              PowerSeries.C (t * u) *
                TauCeti.qPochhammer
                  (PowerSeries.C ((1 - u) * t) * PowerSeries.X ^ (i + 1))
                  PowerSeries.X ((m : ℕ) - 1) *
                (TauCeti.qPochhammer
                  (PowerSeries.C t * PowerSeries.X ^ (i + 1)) PowerSeries.X (m : ℕ))⁻¹ *
                (PowerSeries.X : ℂ⟦X⟧) ^ ((m : ℕ) + i)) =
      ∑ π : n.Partition,
        t ^ π.parts.card * u ^ π.numDistinctParts *
          ∑ j ∈ Finset.Icc 1 π.smallestPart,
            a (π.largestPart - π.smallestPart + j) := by
  rw [tsum_largestPart_sub_smallestPart_powerSeries a t u, coeff_tsum_pnat_X_pow_mul_C_pos _ hn]
  rfl

end Papers.arxiv_2402_07952
