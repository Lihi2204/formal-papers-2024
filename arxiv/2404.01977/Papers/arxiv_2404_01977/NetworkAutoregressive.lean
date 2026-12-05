module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Lei, Kehui Chen, Haeun Moon, "Least
   Squares Inference for Data with Network Dependency", arXiv:2404.01977 (v1),
   https://arxiv.org/abs/2404.01977v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01977.Assumptions
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# Network Autoregressive Models and Exponential Correlation Decay

Formalization of the Neumann-series inversion, local neighborhood innovation truncation, $L^q$
moment and tail bounds, and exponential correlation decay for network autoregressive (NAR) error
models $\epsilon_i = \sum_j w_{ij} \epsilon_j + U_i$ from Jing Lei, Kehui Chen, and Haeun Moon,
"Least Squares Inference for Data with Network Dependency" (`arXiv:2404.01977v1`).

## Main declarations

- `Papers.arxiv_2404_01977.rowAbsSum_pow_le`,
  `Papers.arxiv_2404_01977.isUnit_det_one_sub_of_rowAbsSum_lt_one`,
  `Papers.arxiv_2404_01977.one_sub_inv_eq_tsum_pow`,
  `Papers.arxiv_2404_01977.rowAbsSum_one_sub_inv_le`: row-wise $\ell_1$ power bounds, Neumann
  series invertibility of $I - W$, and row-sum bound $(1 - \tau)^{-1}$ when
  $\max_i \sum_j |W_{ij}| \le \tau < 1$.
- `Papers.arxiv_2404_01977.graphEdist_le_of_pow_ne_zero`: graph shortest-path walk-support
  bound $d(i, j) \le k$ whenever $(W^k)_{ij} \ne 0$ and $W$ is supported on closed graph
  neighborhoods.
- `Papers.arxiv_2404_01977.narTruncNoise`,
  `Papers.arxiv_2404_01977.indepFun_narTruncNoise_of_disjoint_nbhd`,
  `Papers.arxiv_2404_01977.narTruncNoise_eq_sum_range_of_mem`,
  `Papers.arxiv_2404_01977.nar_sub_narTruncNoise_eq`: local $r$-neighborhood innovation
  truncation, independence across $(2r)$-separated subsets, and exact tail representation.
- `Papers.arxiv_2404_01977.eLpNorm_nar_le`,
  `Papers.arxiv_2404_01977.eLpNorm_narTruncNoise_le`,
  `Papers.arxiv_2404_01977.eLpNorm_nar_sub_narTruncNoise_le`: uniform $L^q$ bounds
  ($1 \le q \le 4$) for the NAR process, its local truncation, and the truncation error.
- `Papers.arxiv_2404_01977.nar_satisfies_isExpCorrDecay`,
  `Papers.arxiv_2404_01977.nar_satisfies_isExpCorrDecay_strictAdj`,
  `Papers.arxiv_2404_01977.exists_nonvacuous_nar_witness`: verification of exponential
  correlation decay with rate $\rho = \tau^{1/2}$ and a joint non-vacuity witness on a connected
  graph.

## Source correspondence

From `OLSnetwork.tex` (`arXiv:2404.01977v1`), Section 2
(`\label{pro:NAR_condition}`, lines 333--346) and Appendix A.3 (lines 861--919):

- Neumann series representation $\epsilon = (I - W)^{-1} U = \sum_{k=0}^\infty W^k U$:
  `rowAbsSum_pow_le`, `isUnit_det_one_sub_of_rowAbsSum_lt_one`, `one_sub_inv_eq_tsum_pow`,
  `rowAbsSum_one_sub_inv_le`, `nar_eq_one_sub_inv_mulVec`.
- Walk support of $W^k$ and neighborhood truncation $\tilde\epsilon_i$:
  `graphEdist_le_of_pow_ne_zero`, `narTruncNoise`, `indepFun_narTruncNoise_of_disjoint_nbhd`,
  `nar_sub_narTruncNoise_eq`.
- $L^q$ moment and geometric tail bounds: `eLpNorm_nar_le`, `eLpNorm_narTruncNoise_le`,
  `eLpNorm_nar_sub_narTruncNoise_le`.
- Verification of the exponential correlation decay condition with $\rho = \tau^{1/2}$:
  `nar_satisfies_isExpCorrDecay`, `nar_satisfies_isExpCorrDecay_strictAdj`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2404_01977

/-! ### 1. Neumann Series Inversion and Graph-Walk Support for Row-Subunit Matrices -/

section NeumannSeries

/-- Each row of the matrix power `W ^ k` has `ℓ₁` sum at most `τ ^ k` whenever every row of `W`
has `ℓ₁` sum at most `τ ≥ 0`. -/
theorem rowAbsSum_pow_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (k : ℕ) (i : Fin n) :
    ∑ j, |(W ^ k) i j| ≤ τ ^ k := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    have hSum : ∑ j : Fin n, |(if i = j then (1 : ℝ) else 0)| = 1 := by
      refine (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ ?_).trans ?_
      · simp [hj.symm]
      · simp
    exact hSum.le
  | succ k ih =>
    rw [pow_succ']
    calc ∑ j : Fin n, |(W * W ^ k) i j|
        = ∑ j : Fin n, |∑ m : Fin n, W i m * (W ^ k) m j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
      _ ≤ ∑ j : Fin n, ∑ m : Fin n, |W i m * (W ^ k) m j| :=
          Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin n, ∑ j : Fin n, |W i m| * |(W ^ k) m j| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ = ∑ m : Fin n, |W i m| * ∑ j : Fin n, |(W ^ k) m j| :=
          Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m : Fin n, |W i m| * τ ^ k :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (ih m) (abs_nonneg _)
      _ = (∑ m : Fin n, |W i m|) * τ ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ τ * τ ^ k := mul_le_mul_of_nonneg_right (hRow i) (pow_nonneg hτ k)
      _ = τ ^ (k + 1) := (pow_succ' τ k).symm

/-- Every entry of `W ^ k` is bounded in absolute value by `τ ^ k`. -/
theorem abs_pow_apply_le_of_rowAbsSum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (k : ℕ) (i j : Fin n) :
    |(W ^ k) i j| ≤ τ ^ k :=
  (Finset.single_le_sum (fun m _ ↦ abs_nonneg ((W ^ k) i m)) (Finset.mem_univ j)).trans
    (rowAbsSum_pow_le W hτ hRow k i)

/-- Entrywise geometric summability of `W ^ k` when every row of `W` has `ℓ₁` sum at most
`τ ∈ [0, 1)`. -/
theorem summable_pow_apply_of_rowAbsSum_lt_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (i j : Fin n) :
    Summable fun k : ℕ ↦ (W ^ k) i j := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hτ0 hτ1) fun k ↦ ?_
  simpa [Real.norm_eq_abs] using abs_pow_apply_le_of_rowAbsSum W hτ0 hRow k i j

private noncomputable def neumannSeriesMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑' k : ℕ, (W ^ k) i j

private lemma one_sub_mul_neumannSeriesMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hRow : ∀ i, ∑ j, |W i j| ≤ τ) :
    (1 - W) * neumannSeriesMatrix W = 1 := by
  ext i j
  have hLHS : Filter.Tendsto (fun N : ℕ ↦ ((1 - W) * ∑ k ∈ Finset.range N, W ^ k) i j)
      Filter.atTop (nhds (((1 - W) * neumannSeriesMatrix W) i j)) := by
    have hEq : (fun N : ℕ ↦ ((1 - W) * ∑ k ∈ Finset.range N, W ^ k) i j) =
        fun N : ℕ ↦ ∑ m : Fin n, (1 - W) i m * ∑ k ∈ Finset.range N, (W ^ k) m j := by
      ext N; rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [Matrix.sum_apply]
    rw [hEq, Matrix.mul_apply]
    exact tendsto_finsetSum Finset.univ fun m _ ↦
      ((summable_pow_apply_of_rowAbsSum_lt_one W hτ0 hτ1 hRow m j).tendsto_sum_tsum_nat).const_mul
        ((1 - W) i m)
  have hAlg : ∀ N : ℕ, ((1 - W) * ∑ k ∈ Finset.range N, W ^ k) = 1 - W ^ N := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; noncomm_ring
  have hRHS : Filter.Tendsto (fun N : ℕ ↦ ((1 - W) * ∑ k ∈ Finset.range N, W ^ k) i j)
      Filter.atTop (nhds ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
    have hEntry : (fun N : ℕ ↦ ((1 - W) * ∑ k ∈ Finset.range N, W ^ k) i j) =
        fun N : ℕ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j - (W ^ N) i j := by
      ext N; rw [hAlg N, Matrix.sub_apply]
    rw [hEntry]
    have hPowZero : Filter.Tendsto (fun N : ℕ ↦ (W ^ N) i j) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ by simpa [Real.norm_eq_abs] using abs_pow_apply_le_of_rowAbsSum W hτ0 hRow N i j)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hτ0 hτ1))
    simpa using tendsto_const_nhds.sub hPowZero
  exact tendsto_nhds_unique hLHS hRHS

/-- If every row of `W` has `ℓ₁` sum at most `τ ∈ [0, 1)`, then `(1 - W).det` is a unit. -/
theorem isUnit_det_one_sub_of_rowAbsSum_lt_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hRow : ∀ i, ∑ j, |W i j| ≤ τ) :
    IsUnit (1 - W).det := by
  have hDet : (1 - W).det * (neumannSeriesMatrix W).det = 1 := by
    rw [← Matrix.det_mul, one_sub_mul_neumannSeriesMatrix W hτ0 hτ1 hRow, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hDet

/-- Neumann series expansion for `(1 - W)⁻¹` when every row of `W` has `ℓ₁` sum at most
`τ ∈ [0, 1)`. -/
theorem one_sub_inv_eq_tsum_pow {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (i j : Fin n) :
    ((1 - W)⁻¹) i j = ∑' k : ℕ, (W ^ k) i j := by
  rw [Matrix.inv_eq_right_inv (one_sub_mul_neumannSeriesMatrix W hτ0 hτ1 hRow)]; rfl

/-- Every row of `(1 - W)⁻¹` has `ℓ₁` sum at most `(1 - τ)⁻¹` when every row of `W` has `ℓ₁` sum
at most `τ ∈ [0, 1)`. -/
theorem rowAbsSum_one_sub_inv_le {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (i : Fin n) :
    ∑ j, |((1 - W)⁻¹) i j| ≤ (1 - τ)⁻¹ := by
  have hSummAbs : ∀ j : Fin n, Summable fun k : ℕ ↦ |(W ^ k) i j| := fun j ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ abs_pow_apply_le_of_rowAbsSum W hτ0 hRow k i j)
      (summable_geometric_of_lt_one hτ0 hτ1)
  have hSummNorm : ∀ j : Fin n, Summable fun k : ℕ ↦ ‖(W ^ k) i j‖ := fun j ↦ by
    simpa [Real.norm_eq_abs] using hSummAbs j
  calc ∑ j : Fin n, |((1 - W)⁻¹) i j| = ∑ j : Fin n, |∑' k : ℕ, (W ^ k) i j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [one_sub_inv_eq_tsum_pow W hτ0 hτ1 hRow i j]
    _ ≤ ∑ j : Fin n, ∑' k : ℕ, |(W ^ k) i j| := Finset.sum_le_sum fun j _ ↦ by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hSummNorm j)
    _ = ∑' k : ℕ, ∑ j : Fin n, |(W ^ k) i j| :=
        (Summable.tsum_finsetSum fun j _ ↦ hSummAbs j).symm
    _ ≤ ∑' k : ℕ, τ ^ k := Summable.tsum_le_tsum (fun k ↦ rowAbsSum_pow_le W hτ0 hRow k i)
        (hasSum_sum fun j _ ↦ (hSummAbs j).hasSum).summable
        (summable_geometric_of_lt_one hτ0 hτ1)
    _ = (1 - τ)⁻¹ := tsum_geometric_of_lt_one hτ0 hτ1

/-- Any vector `ε` solving `ε i = ∑ j, W i j * ε j + u i` equals `(1 - W)⁻¹ *ᵥ u` when `W` has
row `ℓ₁` sums bounded by `τ ∈ [0, 1)`. -/
theorem nar_eq_one_sub_inv_mulVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hRow : ∀ i, ∑ j, |W i j| ≤ τ)
    {ε u : Fin n → ℝ} (hNAR : ∀ i, ε i = ∑ j, W i j * ε j + u i) :
    ε = (1 - W)⁻¹ *ᵥ u := by
  have hUnit := isUnit_det_one_sub_of_rowAbsSum_lt_one W hτ0 hτ1 hRow
  have hSub : (1 - W) *ᵥ ε = u := by
    ext i; rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
    linarith [hNAR i]
  calc ε = 1 *ᵥ ε := (Matrix.one_mulVec ε).symm
    _ = ((1 - W)⁻¹ * (1 - W)) *ᵥ ε := by rw [Matrix.nonsing_inv_mul _ hUnit]
    _ = (1 - W)⁻¹ *ᵥ ((1 - W) *ᵥ ε) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (1 - W)⁻¹ *ᵥ u := by rw [hSub]

private lemma nar_apply_eq_sum {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hRow : ∀ i, ∑ j, |W i j| ≤ τ)
    {ε u : Fin n → ℝ} (hNAR : ∀ i, ε i = ∑ j, W i j * ε j + u i) (i : Fin n) :
    ε i = ∑ j, ((1 - W)⁻¹) i j * u j := by
  rw [nar_eq_one_sub_inv_mulVec W hτ0 hτ1 hRow hNAR, Matrix.mulVec, dotProduct]

/-- If `W` vanishes outside closed edges of `G` (i.e. `i ≠ j → ¬ G.Adj i j → W i j = 0`), then
any nonzero entry `(W ^ k) i j` forces `graphEdist G i j ≤ k`. -/
theorem graphEdist_le_of_pow_ne_zero {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (hAdj : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0)
    (k : ℕ) {i j : Fin n} (hk : (W ^ k) i j ≠ 0) :
    graphEdist G i j ≤ (k : ℝ≥0∞) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hk
    by_cases hij : i = j
    · subst hij; simp
    · exact False.elim (hk (ite_eq_right hij))
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at hk
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    have hDist_im : graphEdist G i m ≤ 1 := by
      by_cases heq : i = m
      · subst heq; simp
      · have hadj : G.Adj i m := by by_contra hnot; exact left_ne_zero_of_mul hm (hAdj i m heq hnot)
        simp [graphEdist_def, SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
    calc graphEdist G i j ≤ graphEdist G i m + graphEdist G m j := graphEdist_triangle G i m j
      _ ≤ 1 + (k : ℝ≥0∞) := add_le_add hDist_im (ih (right_ne_zero_of_mul hm))
      _ = ((k + 1 : ℕ) : ℝ≥0∞) := by rw [Nat.cast_add, Nat.cast_one, add_comm]

/-- Entries of `(1 - W)⁻¹` vanish between vertices in disconnected components of `G`. -/
theorem one_sub_inv_eq_zero_of_graphEdist_eq_top {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (hAdj : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0)
    {i j : Fin n} (hTop : graphEdist G i j = ⊤) :
    ((1 - W)⁻¹) i j = 0 := by
  rw [one_sub_inv_eq_tsum_pow W hτ0 hτ1 hRow i j]
  have hZero : (fun k : ℕ ↦ (W ^ k) i j) = fun _ ↦ 0 := by
    ext k; by_contra hk
    have hLe := graphEdist_le_of_pow_ne_zero G W hAdj k hk
    rw [hTop, top_le_iff] at hLe; exact ENNReal.natCast_ne_top k hLe
  rw [hZero, tsum_zero]

end NeumannSeries

/-! ### 2. Local Neighborhood Truncation and Independence -/

section LocalTruncation

/-- Local `r`-neighborhood innovation truncation `narTruncNoise G W U A r i`, retaining only
innovations `U l` within graph distance `r` of the vertex subset `A` and Neumann powers up to
order `r`. -/
noncomputable def narTruncNoise {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → ℝ) (A : Finset (Fin n))
    (r : ℕ) (i : Fin n) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l ↦ setDist (graphEdist G) l A ≤ (r : ℝ≥0∞)),
    (∑ k ∈ Finset.range (r + 1), (W ^ k) i l) * U l

/-- Definitional unfolding of `narTruncNoise`. -/
lemma narTruncNoise_def {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (U : Fin n → ℝ) (A : Finset (Fin n))
    (r : ℕ) (i : Fin n) :
    narTruncNoise G W U A r i =
      ∑ l ∈ Finset.univ.filter (fun l ↦ setDist (graphEdist G) l A ≤ (r : ℝ≥0∞)),
        (∑ k ∈ Finset.range (r + 1), (W ^ k) i l) * U l := rfl

private noncomputable def nbhdFinset {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun l ↦ setDist (graphEdist G) l A ≤ (r : ℝ≥0∞))

/-- Measurability of `ω ↦ narTruncNoise G W (U ω) A r i` from coordinate measurability of `U`. -/
theorem measurable_narTruncNoise {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ) (U : Ω → Fin n → ℝ)
    (hU : ∀ l, Measurable (fun ω ↦ U ω l)) (A : Finset (Fin n)) (r : ℕ) (i : Fin n) :
    Measurable (fun ω ↦ narTruncNoise G W (U ω) A r i) := by
  simp only [narTruncNoise_def]
  exact Finset.measurable_sum _ fun l _ ↦ measurable_const.mul (hU l)

/-- Centeredness of `narTruncNoise` when all innovations `U l` are integrable with zero mean. -/
theorem integral_narTruncNoise_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (U : Ω → Fin n → ℝ) (hU_int : ∀ l, Integrable (fun ω ↦ U ω l) P)
    (hU_mean : ∀ l, ∫ ω, U ω l ∂P = 0) (A : Finset (Fin n)) (r : ℕ) (i : Fin n) :
    ∫ ω, narTruncNoise G W (U ω) A r i ∂P = 0 := by
  simp only [narTruncNoise_def]
  rw [integral_finsetSum _ fun l _ ↦ (hU_int l).const_mul _]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [integral_const_mul, hU_mean l, mul_zero]

/-- For `i ∈ A`, the `r`-neighborhood filter in `narTruncNoise G W u A r i` captures all nonzero
entries `(W ^ k) i l` with `k ≤ r`, so `narTruncNoise` equals the full order-`r` Neumann sum. -/
theorem narTruncNoise_eq_sum_range_of_mem {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (hAdj : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0)
    (u : Fin n → ℝ) {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) (r : ℕ) :
    narTruncNoise G W u A r i =
      ∑ k ∈ Finset.range (r + 1), ∑ l : Fin n, (W ^ k) i l * u l := by
  rw [narTruncNoise_def]
  have hFilter :
      (∑ l ∈ Finset.univ.filter (fun l ↦ setDist (graphEdist G) l A ≤ (r : ℝ≥0∞)),
        (∑ k ∈ Finset.range (r + 1), (W ^ k) i l) * u l) =
      ∑ l : Fin n, (∑ k ∈ Finset.range (r + 1), (W ^ k) i l) * u l := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · rfl
    · have hPowZero : ∀ k ∈ Finset.range (r + 1), (W ^ k) i l = 0 := by
        intro k hk; by_contra hne
        exact hl ((setDist_le_of_mem (graphEdist G) l hi).trans
          ((graphEdist_comm G l i).trans_le ((graphEdist_le_of_pow_ne_zero G W hAdj k hne).trans
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))))
      simp [Finset.sum_eq_zero hPowZero]
  rw [hFilter]; simp_rw [Finset.sum_mul]; exact Finset.sum_comm

/-- Exact remainder series `ε i - narTruncNoise G W u A r i` for `i ∈ A` when
`ε = (1 - W)⁻¹ *ᵥ u`. -/
theorem nar_sub_narTruncNoise_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (hAdj : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0)
    {ε u : Fin n → ℝ} (hNAR : ∀ i, ε i = ∑ j, W i j * ε j + u i)
    {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) (r : ℕ) :
    ε i - narTruncNoise G W u A r i =
      ∑ l : Fin n, (∑' k : ℕ, (W ^ (r + 1 + k)) i l) * u l := by
  rw [nar_apply_eq_sum W hτ0 hτ1 hRow hNAR i,
    narTruncNoise_eq_sum_range_of_mem G W hAdj u hi r, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, one_sub_inv_eq_tsum_pow W hτ0 hτ1 hRow i]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← sub_mul]; congr 1
  have hSplit :=
    (summable_pow_apply_of_rowAbsSum_lt_one W hτ0 hτ1 hRow i l).sum_add_tsum_nat_add (r + 1)
  have hShift : (∑' k : ℕ, (W ^ (k + (r + 1))) i l) = ∑' k : ℕ, (W ^ (r + 1 + k)) i l :=
    tsum_congr fun k ↦ by rw [add_comm k (r + 1)]
  linarith

private lemma indepFun_finset_linear_comp {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (U : Ω → Fin n → ℝ) (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_indep : iIndepFun (fun l ω ↦ U ω l) P)
    (S T A B : Finset (Fin n)) (hDisj : Disjoint S T) (cA cB : Fin n → Fin n → ℝ) :
    IndepFun (fun ω (i : A) ↦ ∑ l ∈ S, cA i.1 l * U ω l)
      (fun ω (j : B) ↦ ∑ l ∈ T, cB j.1 l * U ω l) P := by
  let φ : ∀ (R C : Finset (Fin n)), (Fin n → Fin n → ℝ) → (R → ℝ) → (C → ℝ) :=
    fun R C c f i ↦ ∑ l : R, c i.1 l.1 * f l
  have hφ : ∀ R C c, Measurable (φ R C c) := fun R C c ↦ Measurable.of_eval fun i ↦
    Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (measurable_pi_apply l)
  have hComp := (hU_indep.indepFun_finset S T hDisj hU_meas).comp (hφ S A cA) (hφ T B cB)
  have hEq : ∀ R C c, (φ R C c ∘ fun ω (l : R) ↦ U ω l.1) =
      fun ω (i : C) ↦ ∑ l ∈ R, c i.1 l * U ω l := fun R C c ↦ by
    ext ω i; simp only [Function.comp_apply, φ]
    rw [Finset.univ_eq_attach, Finset.sum_attach R (fun l ↦ c i.1 l * U ω l)]
  rwa [hEq S A cA, hEq T B cB] at hComp

/-- If the `r`-neighborhoods of `A` and `B` are pointwise disjoint, then the truncated innovation
processes `(narTruncNoise G W (U ω) A r i)_{i ∈ A}` and
`(narTruncNoise G W (U ω) B r j)_{j ∈ B}` are independent whenever `U` has independent
coordinates. -/
theorem indepFun_narTruncNoise_of_disjoint_nbhd {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (U : Ω → Fin n → ℝ) (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_indep : iIndepFun (fun l ω ↦ U ω l) P) (A B : Finset (Fin n)) (r : ℕ)
    (hDisj : ∀ l, ¬ (setDist (graphEdist G) l A ≤ (r : ℝ≥0∞) ∧
      setDist (graphEdist G) l B ≤ (r : ℝ≥0∞))) :
    IndepFun
      (fun ω (i : A) ↦ narTruncNoise G W (U ω) A r i.1)
      (fun ω (j : B) ↦ narTruncNoise G W (U ω) B r j.1) P := by
  have hFinDisj : Disjoint (nbhdFinset G A r) (nbhdFinset G B r) := by
    rw [Finset.disjoint_left]; intro l hlA hlB
    simp only [nbhdFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hlA hlB
    exact hDisj l ⟨hlA, hlB⟩
  let c : Fin n → Fin n → ℝ := fun i l ↦ ∑ k ∈ Finset.range (r + 1), (W ^ k) i l
  simpa only [narTruncNoise_def, nbhdFinset, c] using
    indepFun_finset_linear_comp U hU_meas hU_indep (nbhdFinset G A r) (nbhdFinset G B r)
      A B hFinDisj c c

private lemma finset_nonempty_of_setDist_le {n : ℕ} (G : SimpleGraph (Fin n)) (l : Fin n)
    {C : Finset (Fin n)} {r : ℕ} (hlC : setDist (graphEdist G) l C ≤ (r : ℝ≥0∞)) :
    C.Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, setDist_empty, top_le_iff] at hlC
  exact ENNReal.natCast_ne_top r hlC

/-- Pointwise separation `∀ a ∈ A, ∀ b ∈ B, 2 * r < graphEdist G a b` implies disjointness of
closed `r`-neighborhoods around `A` and `B`. -/
theorem disjoint_nbhd_of_two_mul_lt_graphEdist {n : ℕ} (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n)) (r : ℕ)
    (hSep : ∀ a ∈ A, ∀ b ∈ B, (2 * r : ℝ≥0∞) < graphEdist G a b) :
    ∀ l, ¬ (setDist (graphEdist G) l A ≤ (r : ℝ≥0∞) ∧
      setDist (graphEdist G) l B ≤ (r : ℝ≥0∞)) := by
  intro l ⟨hlA, hlB⟩
  obtain ⟨a, haA, haEq⟩ :=
    exists_mem_eq_setDist (graphEdist G) l (finset_nonempty_of_setDist_le G l hlA)
  obtain ⟨b, hbB, hbEq⟩ :=
    exists_mem_eq_setDist (graphEdist G) l (finset_nonempty_of_setDist_le G l hlB)
  have hDist : graphEdist G a b ≤ (2 * r : ℝ≥0∞) := by
    calc graphEdist G a b ≤ graphEdist G a l + graphEdist G l b := graphEdist_triangle G a l b
      _ = graphEdist G l a + graphEdist G l b := by rw [graphEdist_comm G a l]
      _ ≤ (r : ℝ≥0∞) + (r : ℝ≥0∞) := add_le_add (haEq.trans_le hlA) (hbEq.trans_le hlB)
      _ = (2 * r : ℝ≥0∞) := by simp [two_mul]
  exact not_lt_of_ge hDist (hSep a haA b hbB)

/-- Independence of `(narTruncNoise G W (U ω) A r i)_{i ∈ A}` and
`(narTruncNoise G W (U ω) B r j)_{j ∈ B}` whenever all pairs `a ∈ A`, `b ∈ B` satisfy
`2 * r < graphEdist G a b`. -/
theorem indepFun_narTruncNoise_of_two_mul_lt_graphEdist {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (U : Ω → Fin n → ℝ) (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_indep : iIndepFun (fun l ω ↦ U ω l) P) (A B : Finset (Fin n)) (r : ℕ)
    (hSep : ∀ a ∈ A, ∀ b ∈ B, (2 * r : ℝ≥0∞) < graphEdist G a b) :
    IndepFun
      (fun ω (i : A) ↦ narTruncNoise G W (U ω) A r i.1)
      (fun ω (j : B) ↦ narTruncNoise G W (U ω) B r j.1) P :=
  indepFun_narTruncNoise_of_disjoint_nbhd G W U hU_meas hU_indep A B r
    (disjoint_nbhd_of_two_mul_lt_graphEdist G A B r hSep)

private noncomputable def reachFinset {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun l ↦ ∃ a ∈ A, graphEdist G a l ≠ ⊤)

/-- Exact independence of NAR coordinate families across disconnected vertex subsets
(`∀ a ∈ A, ∀ b ∈ B, graphEdist G a b = ⊤`). -/
theorem indepFun_nar_of_graphEdist_eq_top {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (U ε : Ω → Fin n → ℝ) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (hAdj : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0)
    (hNAR : ∀ ω i, ε ω i = ∑ j, W i j * ε ω j + U ω i)
    (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_indep : iIndepFun (fun l ω ↦ U ω l) P) (A B : Finset (Fin n))
    (hTop : ∀ a ∈ A, ∀ b ∈ B, graphEdist G a b = ⊤) :
    IndepFun (fun ω (a : A) ↦ ε ω a.1) (fun ω (b : B) ↦ ε ω b.1) P := by
  have hFinDisj : Disjoint (reachFinset G A) (reachFinset G B) := by
    rw [Finset.disjoint_left]; intro l hlA hlB
    simp only [reachFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hlA hlB
    obtain ⟨a, haA, hal⟩ := hlA; obtain ⟨b, hbB, hbl⟩ := hlB
    have hLe : graphEdist G a b ≤ graphEdist G a l + graphEdist G l b :=
      graphEdist_triangle G a l b
    rw [hTop a haA b hbB, top_le_iff] at hLe
    exact ENNReal.add_ne_top.mpr ⟨hal, by rwa [graphEdist_comm]⟩ hLe
  let c : Fin n → Fin n → ℝ := fun a l ↦ ((1 - W)⁻¹) a l
  have hComp := indepFun_finset_linear_comp U hU_meas hU_indep
    (reachFinset G A) (reachFinset G B) A B hFinDisj c c
  have hRestrict : ∀ (C : Finset (Fin n)) (x : C) (ω : Ω),
      (∑ l ∈ reachFinset G C, c x.1 l * U ω l) = ε ω x.1 := by
    intro C x ω
    rw [nar_apply_eq_sum W hτ0 hτ1 hRow (hNAR ω) x.1, reachFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs with hl
    · rfl
    · have hEdTop : graphEdist G x.1 l = ⊤ := by by_contra hne; exact hl ⟨x.1, x.2, hne⟩
      rw [one_sub_inv_eq_zero_of_graphEdist_eq_top G W hτ0 hτ1 hRow hAdj hEdTop, zero_mul]
  have hEqA : (fun ω (a : A) ↦ ∑ l ∈ reachFinset G A, c a.1 l * U ω l) =
      fun ω (a : A) ↦ ε ω a.1 := funext fun ω ↦ funext fun a ↦ hRestrict A a ω
  have hEqB : (fun ω (b : B) ↦ ∑ l ∈ reachFinset G B, c b.1 l * U ω l) =
      fun ω (b : B) ↦ ε ω b.1 := funext fun ω ↦ funext fun b ↦ hRestrict B b ω
  rwa [hEqA, hEqB] at hComp

/-- Exact independence across any disjoint vertex subsets when `τ = 0` (`W = 0`). -/
theorem indepFun_nar_of_rowAbsSum_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (W : Matrix (Fin n) (Fin n) ℝ) (U ε : Ω → Fin n → ℝ)
    (hRow : ∀ i, ∑ j, |W i j| ≤ 0) (hNAR : ∀ ω i, ε ω i = ∑ j, W i j * ε ω j + U ω i)
    (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_indep : iIndepFun (fun l ω ↦ U ω l) P)
    {A B : Finset (Fin n)} (hDisj : Disjoint A B) :
    IndepFun (fun ω (a : A) ↦ ε ω a.1) (fun ω (b : B) ↦ ε ω b.1) P := by
  have hW0 : ∀ i j, W i j = 0 := fun i j ↦ abs_nonpos_iff.mp
    ((Finset.single_le_sum (fun m _ ↦ abs_nonneg (W i m)) (Finset.mem_univ j)).trans (hRow i))
  have hEq : ε = U := funext fun ω ↦ funext fun i ↦ by simp [hNAR ω i, hW0]
  rw [hEq]
  exact hU_indep.indepFun_finset A B hDisj hU_meas

end LocalTruncation

/-! ### 3. $L^q$ Moment and Tail Bounds -/

section LpBounds

private lemma eLpNorm_four_le_of_integral_pow_four_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (f : Ω → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf_meas : Measurable f)
    (hf_int4 : Integrable (fun ω ↦ (f ω) ^ 4) P) (hf_bound4 : ∫ ω, (f ω) ^ 4 ∂P ≤ M ^ 4) :
    eLpNorm f 4 P ≤ ENNReal.ofReal M := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    hf_meas.aestronglyMeasurable]
  have hFour : (4 : ℝ≥0∞).toReal = (4 : ℝ) := by norm_num
  rw [hFour]
  have hIntegrand : (fun ω ↦ ‖f ω‖ₑ ^ (4 : ℝ)) = fun ω ↦ ENNReal.ofReal ((f ω) ^ 4) := by
    ext ω
    calc ‖f ω‖ₑ ^ (4 : ℝ) = ENNReal.ofReal |f ω| ^ (4 : ℝ) := by rw [Real.eNorm_eq_ofReal_abs]
      _ = ENNReal.ofReal (|f ω| ^ (4 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)
      _ = ENNReal.ofReal (f ω ^ 4) := by
          congr 1; norm_num
          calc |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 := by ring
            _ = (f ω ^ 2) ^ 2 := by rw [sq_abs]
            _ = f ω ^ 4 := by ring
  rw [hIntegrand, ← ofReal_integral_eq_lintegral_ofReal hf_int4
    (Filter.Eventually.of_forall fun ω ↦ by positivity)]
  calc (ENNReal.ofReal (∫ ω, (f ω) ^ 4 ∂P)) ^ (1 / (4 : ℝ))
      ≤ (ENNReal.ofReal (M ^ 4)) ^ (1 / (4 : ℝ)) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hf_bound4) (by norm_num)
    _ = ENNReal.ofReal ((M ^ 4) ^ (1 / (4 : ℝ))) :=
        ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hM 4) (by norm_num)
    _ = ENNReal.ofReal M := by
        congr 1; rw [← Real.rpow_natCast M 4, ← Real.rpow_mul hM]; norm_num

private lemma eLpNorm_linearComb_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (U : Ω → Fin n → ℝ) {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_int4 : ∀ l, Integrable (fun ω ↦ (U ω l) ^ 4) P)
    (hU_bound4 : ∀ l, ∫ ω, (U ω l) ^ 4 ∂P ≤ M ^ 4)
    (a : Fin n → ℝ) (ha : ∑ l, |a l| ≤ C) {q : ℝ≥0∞} (hq : q ≤ 4) :
    eLpNorm (fun ω ↦ ∑ l : Fin n, a l * U ω l) q P ≤ ENNReal.ofReal (C * M) := by
  refine (eLpNorm_le_eLpNorm_of_exponent_le hq).trans ?_
  have hFunEq : (fun ω ↦ ∑ l : Fin n, a l * U ω l) = ∑ l : Fin n, fun ω ↦ a l * U ω l :=
    funext fun ω ↦ by simp
  rw [hFunEq]
  calc eLpNorm (∑ l : Fin n, fun ω ↦ a l * U ω l) 4 P
      ≤ ∑ l : Fin n, eLpNorm (fun ω ↦ a l * U ω l) 4 P := eLpNorm_sum_le (by norm_num)
    _ = ∑ l : Fin n, ‖a l‖ₑ * eLpNorm (fun ω ↦ U ω l) 4 P := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hSmul : (fun ω ↦ a l * U ω l) = a l • fun ω ↦ U ω l := rfl
        rw [hSmul]; exact eLpNorm_const_smul (a l) (fun ω ↦ U ω l) 4 P
    _ ≤ ∑ l : Fin n, ENNReal.ofReal |a l| * ENNReal.ofReal M := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs]
        exact mul_le_mul_of_nonneg_left
          (eLpNorm_four_le_of_integral_pow_four_le (fun ω ↦ U ω l) hM (hU_meas l)
            (hU_int4 l) (hU_bound4 l))
          bot_le
    _ = (∑ l : Fin n, ENNReal.ofReal |a l|) * ENNReal.ofReal M := (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal (∑ l : Fin n, |a l|) * ENNReal.ofReal M := by
        rw [ENNReal.ofReal_sum_of_nonneg fun l _ ↦ abs_nonneg (a l)]
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal M :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ha) bot_le
    _ = ENNReal.ofReal (C * M) := (ENNReal.ofReal_mul hC).symm

/-- Uniform $L^q$ bound ($1 \le q \le 4$) for coordinates of a row-subunit NAR process:
`‖ε i‖_q ≤ M / (1 - τ)`. -/
theorem eLpNorm_nar_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (W : Matrix (Fin n) (Fin n) ℝ) (U ε : Ω → Fin n → ℝ)
    {τ M : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hM : 0 ≤ M)
    (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_int4 : ∀ l, Integrable (fun ω ↦ (U ω l) ^ 4) P)
    (hU_bound4 : ∀ l, ∫ ω, (U ω l) ^ 4 ∂P ≤ M ^ 4)
    (hNAR : ∀ ω i, ε ω i = ∑ j, W i j * ε ω j + U ω i)
    (hRow : ∀ i, ∑ j, |W i j| ≤ τ) {q : ℝ≥0∞} (hq : q ≤ 4) (i : Fin n) :
    eLpNorm (fun ω ↦ ε ω i) q P ≤ ENNReal.ofReal (M / (1 - τ)) := by
  have hFunEq : (fun ω ↦ ε ω i) = fun ω ↦ ∑ l : Fin n, ((1 - W)⁻¹) i l * U ω l :=
    funext fun ω ↦ nar_apply_eq_sum W hτ0 hτ1 hRow (hNAR ω) i
  rw [hFunEq, div_eq_inv_mul]
  exact eLpNorm_linearComb_le U hM (inv_nonneg.mpr (sub_pos.mpr hτ1).le) hU_meas hU_int4
    hU_bound4 (((1 - W)⁻¹) i) (rowAbsSum_one_sub_inv_le W hτ0 hτ1 hRow i) hq

/-- Uniform $L^q$ bound ($1 \le q \le 4$) for the local neighborhood truncation
`narTruncNoise G W (U ω) A r i`: `‖narTruncNoise G W (U ·) A r i‖_q ≤ M / (1 - τ)`. -/
theorem eLpNorm_narTruncNoise_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (U : Ω → Fin n → ℝ) {τ M : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hM : 0 ≤ M)
    (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_int4 : ∀ l, Integrable (fun ω ↦ (U ω l) ^ 4) P)
    (hU_bound4 : ∀ l, ∫ ω, (U ω l) ^ 4 ∂P ≤ M ^ 4)
    (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (A : Finset (Fin n)) (r : ℕ)
    {q : ℝ≥0∞} (hq : q ≤ 4) (i : Fin n) :
    eLpNorm (fun ω ↦ narTruncNoise G W (U ω) A r i) q P ≤ ENNReal.ofReal (M / (1 - τ)) := by
  let a : Fin n → ℝ := fun l ↦
    if setDist (graphEdist G) l A ≤ (r : ℝ≥0∞) then ∑ k ∈ Finset.range (r + 1), (W ^ k) i l
    else 0
  have hFunEq : (fun ω ↦ narTruncNoise G W (U ω) A r i) = fun ω ↦ ∑ l : Fin n, a l * U ω l := by
    ext ω; rw [narTruncNoise_def, Finset.sum_filter]
    exact Finset.sum_congr rfl fun l _ ↦ by dsimp [a]; split_ifs <;> simp
  have haSum : ∑ l : Fin n, |a l| ≤ (1 - τ)⁻¹ := by
    calc ∑ l : Fin n, |a l| ≤ ∑ l : Fin n, ∑ k ∈ Finset.range (r + 1), |(W ^ k) i l| :=
          Finset.sum_le_sum fun l _ ↦ by
            dsimp [a]; split_ifs
            · exact Finset.abs_sum_le_sum_abs _ _
            · rw [abs_zero]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      _ = ∑ k ∈ Finset.range (r + 1), ∑ l : Fin n, |(W ^ k) i l| := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range (r + 1), τ ^ k :=
          Finset.sum_le_sum fun k _ ↦ rowAbsSum_pow_le W hτ0 hRow k i
      _ ≤ ∑' k : ℕ, τ ^ k := (summable_geometric_of_lt_one hτ0 hτ1).sum_le_tsum _
          fun k _ ↦ pow_nonneg hτ0 k
      _ = (1 - τ)⁻¹ := tsum_geometric_of_lt_one hτ0 hτ1
  rw [hFunEq, div_eq_inv_mul]
  exact eLpNorm_linearComb_le U hM (inv_nonneg.mpr (sub_pos.mpr hτ1).le) hU_meas hU_int4
    hU_bound4 a haSum hq

/-- Geometric $L^q$ tail bound ($1 \le q \le 4$) for the local truncation error when `i ∈ A`:
`‖ε i - narTruncNoise G W (U ·) A r i‖_q ≤ M * τ ^ (r + 1) / (1 - τ)`. -/
theorem eLpNorm_nar_sub_narTruncNoise_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (G : SimpleGraph (Fin n))
    (W : Matrix (Fin n) (Fin n) ℝ) (U ε : Ω → Fin n → ℝ) {τ M : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hM : 0 ≤ M)
    (hU_meas : ∀ l, Measurable (fun ω ↦ U ω l))
    (hU_int4 : ∀ l, Integrable (fun ω ↦ (U ω l) ^ 4) P)
    (hU_bound4 : ∀ l, ∫ ω, (U ω l) ^ 4 ∂P ≤ M ^ 4)
    (hNAR : ∀ ω i, ε ω i = ∑ j, W i j * ε ω j + U ω i)
    (hRow : ∀ i, ∑ j, |W i j| ≤ τ) (hAdj : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0)
    {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) (r : ℕ)
    {q : ℝ≥0∞} (hq : q ≤ 4) :
    eLpNorm (fun ω ↦ ε ω i - narTruncNoise G W (U ω) A r i) q P ≤
      ENNReal.ofReal (M * τ ^ (r + 1) / (1 - τ)) := by
  let a : Fin n → ℝ := fun l ↦ ∑' k : ℕ, (W ^ (r + 1 + k)) i l
  have hFunEq : (fun ω ↦ ε ω i - narTruncNoise G W (U ω) A r i) =
      fun ω ↦ ∑ l : Fin n, a l * U ω l :=
    funext fun ω ↦ nar_sub_narTruncNoise_eq G W hτ0 hτ1 hRow hAdj (hNAR ω) hi r
  have hSummAbs : ∀ l : Fin n, Summable fun k : ℕ ↦ |(W ^ (r + 1 + k)) i l| := fun l ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun k ↦ abs_pow_apply_le_of_rowAbsSum W hτ0 hRow (r + 1 + k) i l)
      ((summable_geometric_of_lt_one hτ0 hτ1).comp_injective (fun _ _ h ↦ by omega))
  have hSummNorm : ∀ l : Fin n, Summable fun k : ℕ ↦ ‖(W ^ (r + 1 + k)) i l‖ := fun l ↦ by
    simpa [Real.norm_eq_abs] using hSummAbs l
  have haSum : ∑ l : Fin n, |a l| ≤ τ ^ (r + 1) * (1 - τ)⁻¹ := by
    calc ∑ l : Fin n, |a l| ≤ ∑ l : Fin n, ∑' k : ℕ, |(W ^ (r + 1 + k)) i l| :=
          Finset.sum_le_sum fun l _ ↦ by
            simpa [a, Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hSummNorm l)
      _ = ∑' k : ℕ, ∑ l : Fin n, |(W ^ (r + 1 + k)) i l| :=
          (Summable.tsum_finsetSum fun l _ ↦ hSummAbs l).symm
      _ ≤ ∑' k : ℕ, τ ^ (r + 1 + k) :=
          Summable.tsum_le_tsum (fun k ↦ rowAbsSum_pow_le W hτ0 hRow (r + 1 + k) i)
            (hasSum_sum fun l _ ↦ (hSummAbs l).hasSum).summable
            (by simpa [pow_add] using (summable_geometric_of_lt_one hτ0 hτ1).mul_left (τ ^ (r + 1)))
      _ = ∑' k : ℕ, τ ^ (r + 1) * τ ^ k := tsum_congr fun k ↦ pow_add τ (r + 1) k
      _ = τ ^ (r + 1) * ∑' k : ℕ, τ ^ k := tsum_mul_left
      _ = τ ^ (r + 1) * (1 - τ)⁻¹ := by rw [tsum_geometric_of_lt_one hτ0 hτ1]
  have hCoeffNonneg : 0 ≤ τ ^ (r + 1) * (1 - τ)⁻¹ :=
    mul_nonneg (pow_nonneg hτ0 (r + 1)) (inv_nonneg.mpr (sub_pos.mpr hτ1).le)
  have hEqRhs : τ ^ (r + 1) * (1 - τ)⁻¹ * M = M * τ ^ (r + 1) / (1 - τ) := by ring
  rw [hFunEq, ← hEqRhs]
  exact eLpNorm_linearComb_le U hM hCoeffNonneg hU_meas hU_int4 hU_bound4 a haSum hq

private lemma memLp_two_of_eLpNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {A : ℝ} (hX : eLpNorm X 2 P ≤ ENNReal.ofReal A) : MemLp X 2 P :=
  lt_of_le_of_lt hX ENNReal.ofReal_lt_top

private lemma integral_one_le_of_eLpNorm_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : AEStronglyMeasurable X P) {A : ℝ} (hA : 0 ≤ A)
    (hX : eLpNorm X 1 P ≤ ENNReal.ofReal A) : Integrable X P ∧ ∫ ω, |X ω| ∂P ≤ A := by
  have hLint : ∫⁻ ω, ‖X ω‖ₑ ∂P ≤ ENNReal.ofReal A := by rwa [← eLpNorm_one_eq_lintegral_eNorm hXm]
  refine ⟨⟨hXm, hasFiniteIntegral_iff_eNorm.mpr (lt_of_le_of_lt hLint ENNReal.ofReal_lt_top)⟩, ?_⟩
  calc ∫ ω, |X ω| ∂P = ∫ ω, ‖X ω‖ ∂P := by simp_rw [Real.norm_eq_abs]
    _ = (∫⁻ ω, ‖X ω‖ₑ ∂P).toReal := integral_norm_eq_lintegral_eNorm hXm
    _ ≤ (ENNReal.ofReal A).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLint
    _ = A := ENNReal.toReal_ofReal hA

private lemma abs_integral_mul_le_of_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXm : AEStronglyMeasurable X P) (hYm : AEStronglyMeasurable Y P)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : eLpNorm X 2 P ≤ ENNReal.ofReal A) (hY : eLpNorm Y 2 P ≤ ENNReal.ofReal B) :
    Integrable (fun ω ↦ X ω * Y ω) P ∧ |∫ ω, X ω * Y ω ∂P| ≤ A * B := by
  have hpqr : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hProd : eLpNorm (fun ω ↦ X ω * Y ω) 1 P ≤ ENNReal.ofReal (A * B) := by
    calc eLpNorm (fun ω ↦ X ω * Y ω) 1 P ≤ 1 * eLpNorm X 2 P * eLpNorm Y 2 P :=
          eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun x y : ℝ ↦ x * y) 1 continuous_mul hXm hYm
            (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
      _ = eLpNorm X 2 P * eLpNorm Y 2 P := by simp
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal B := mul_le_mul' hX hY
      _ = ENNReal.ofReal (A * B) := (ENNReal.ofReal_mul hA).symm
  obtain ⟨hInt, hAbs⟩ :=
    integral_one_le_of_eLpNorm_one_le (hXm.fun_mul hYm) (mul_nonneg hA hB) hProd
  exact ⟨hInt, (abs_integral_le_integral_abs).trans hAbs⟩

private lemma eLpNorm_mul_two_le_of_eLpNorm_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXm : AEStronglyMeasurable X P) (hYm : AEStronglyMeasurable Y P)
    {A B : ℝ} (hA : 0 ≤ A)
    (hX : eLpNorm X 4 P ≤ ENNReal.ofReal A) (hY : eLpNorm Y 4 P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω ↦ X ω * Y ω) 2 P ≤ ENNReal.ofReal (A * B) := by
  have hpqr : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  calc eLpNorm (fun ω ↦ X ω * Y ω) 2 P ≤ 1 * eLpNorm X 4 P * eLpNorm Y 4 P :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun x y : ℝ ↦ x * y) 1 continuous_mul hXm hYm
          (Filter.Eventually.of_forall fun ω ↦ by simp [Real.norm_eq_abs])
    _ = eLpNorm X 4 P * eLpNorm Y 4 P := by simp
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal B := mul_le_mul' hX hY
    _ = ENNReal.ofReal (A * B) := (ENNReal.ofReal_mul hA).symm

private lemma sqrt_variance_le_of_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : AEStronglyMeasurable X P)
    {A : ℝ} (hA : 0 ≤ A) (hX : eLpNorm X 2 P ≤ ENNReal.ofReal A) : √Var[X; P] ≤ A := by
  have hMem : MemLp X 2 P := memLp_two_of_eLpNorm_le hX
  have hSq : ∫ ω, X ω ^ 2 ∂P ≤ A ^ 2 := by
    have hMul := (abs_integral_mul_le_of_eLpNorm_two hXm hXm hA hA hX hX).2
    have hEq : (fun ω ↦ X ω ^ 2) = fun ω ↦ X ω * X ω := funext fun ω ↦ sq (X ω)
    rw [hEq, sq A]; exact (le_abs_self _).trans hMul
  have hVar : Var[X; P] ≤ A ^ 2 := by
    rw [variance_eq_sub hMem]; simp only [Pi.pow_apply]; linarith [sq_nonneg (∫ ω, X ω ∂P)]
  exact (Real.sqrt_le_sqrt hVar).trans_eq (Real.sqrt_sq hA)

private lemma abs_covariance_le_of_eLpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXm : AEStronglyMeasurable X P)
    (hYm : AEStronglyMeasurable Y P) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : eLpNorm X 2 P ≤ ENNReal.ofReal A) (hY : eLpNorm Y 2 P ≤ ENNReal.ofReal B) :
    |cov[X, Y; P]| ≤ A * B :=
  (abs_covariance_le_sqrt_variance_mul (memLp_two_of_eLpNorm_le hX)
    (memLp_two_of_eLpNorm_le hY)).trans
    (mul_le_mul (sqrt_variance_le_of_eLpNorm_two hXm hA hX)
      (sqrt_variance_le_of_eLpNorm_two hYm hB hY) (Real.sqrt_nonneg _) hA)

private lemma abs_covariance_le_of_approx {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Xtilde Y Ytilde : Ω → ℝ}
    (hX : MemLp X 2 P) (hXt : MemLp Xtilde 2 P) (hY : MemLp Y 2 P) (hYt : MemLp Ytilde 2 P)
    (hCov0 : cov[Xtilde, Ytilde; P] = 0) {e₁ e₂ : ℝ}
    (h1 : |cov[fun ω ↦ X ω - Xtilde ω, Y; P]| ≤ e₁)
    (h2 : |cov[Xtilde, fun ω ↦ Y ω - Ytilde ω; P]| ≤ e₂) : |cov[X, Y; P]| ≤ e₁ + e₂ := by
  have hS1 := covariance_fun_sub_left hX hXt hY
  have hS2 := covariance_fun_sub_right hXt hY hYt
  have hEq : cov[X, Y; P] =
      cov[fun ω ↦ X ω - Xtilde ω, Y; P] + cov[Xtilde, fun ω ↦ Y ω - Ytilde ω; P] := by linarith
  rw [hEq]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

end LpBounds

/-! ### 4. Exponential Correlation Decay for Network Autoregressive Models -/

section MainTheorem

private lemma enat_cast_pairSetDist {n : ℕ} (G : SimpleGraph (Fin n)) (i j k l : Fin n) :
    pairSetDist (graphEdist G) i j k l =
      ((min (min (G.edist i k) (G.edist i l)) (min (G.edist j k) (G.edist j l)) : ℕ∞) : ℝ≥0∞) := by
  simp only [pairSetDist_def, graphEdist_def, Monotone.map_min ENat.toENNReal_mono]

private lemma enat_cast_setDist {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n)
    (A : Finset (Fin n)) :
    setDist (graphEdist G) i A = ((A.inf (G.edist i) : ℕ∞) : ℝ≥0∞) := by
  classical
  induction A using Finset.induction with
  | empty => simp [setDist_def]
  | insert a s ha ih =>
    simp only [setDist_def, Finset.inf_insert, graphEdist_def] at ih ⊢
    rw [ih, Monotone.map_min ENat.toENNReal_mono]

private lemma pairSetDist_le_mem {n : ℕ} (d : Fin n → Fin n → ℝ≥0∞) (i j k l : Fin n)
    {a b : Fin n} (ha : a ∈ ({i, j} : Finset (Fin n))) (hb : b ∈ ({k, l} : Finset (Fin n))) :
    pairSetDist d i j k l ≤ d a b := by
  rcases Finset.mem_insert.mp ha with rfl | ha' <;>
    rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact pairSetDist_le_left_left _ _ _ _ _
  · rw [Finset.mem_singleton.mp hb']; exact pairSetDist_le_left_right _ _ _ _ _
  · rw [Finset.mem_singleton.mp ha']; exact pairSetDist_le_right_left _ _ _ _ _
  · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    exact pairSetDist_le_right_right _ _ _ _ _

private lemma pow_truncRadius_le_sqrt_pow {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    τ ^ ((m - 1) / 2 + 1) ≤ (Real.sqrt τ) ^ m := by
  let r : ℕ := (m - 1) / 2
  have hmLe : m ≤ 2 * (r + 1) := by omega
  calc τ ^ (r + 1)
      = ((Real.sqrt τ) ^ 2) ^ (r + 1) := by rw [Real.sq_sqrt hτ0]
    _ = (Real.sqrt τ) ^ (2 * (r + 1)) := (pow_mul (Real.sqrt τ) 2 (r + 1)).symm
    _ ≤ (Real.sqrt τ) ^ m :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg τ) (Real.sqrt_le_one.mpr hτ1.le) hmLe

private lemma integrable_of_integrable_pow_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hfm : Measurable f)
    (hf4 : Integrable (fun ω ↦ (f ω) ^ 4) P) : Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hf4).mono' hfm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  rcases le_total |f ω| 1 with hx | hx
  · linarith [pow_nonneg (sq_nonneg (f ω)) 2]
  · have h4 : |f ω| ≤ |f ω| ^ 4 := by
      calc |f ω| = |f ω| * 1 ^ 3 := by ring
        _ ≤ |f ω| * |f ω| ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hx 3) (abs_nonneg _)
        _ = |f ω| ^ 4 := by ring
    have hEq : |f ω| ^ 4 = f ω ^ 4 := by
      calc |f ω| ^ 4 = (|f ω| ^ 2) ^ 2 := by ring
        _ = (f ω ^ 2) ^ 2 := by rw [sq_abs]
        _ = f ω ^ 4 := by ring
    linarith

private structure NARAssump {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (G : SimpleGraph (Fin n)) (W : Matrix (Fin n) (Fin n) ℝ)
    (U ε : Ω → Fin n → ℝ) (τ M₁ K : ℝ) : Prop where
  hτ0 : 0 ≤ τ
  hτ1 : τ < 1
  hM₁ : 0 ≤ M₁
  hK : K = M₁ / (1 - τ)
  hK1 : 1 ≤ K
  hU_meas : ∀ l, Measurable (fun ω ↦ U ω l)
  hU_indep : iIndepFun (fun l ω ↦ U ω l) P
  hU_mean : ∀ l, ∫ ω, U ω l ∂P = 0
  hU_int4 : ∀ l, Integrable (fun ω ↦ (U ω l) ^ 4) P
  hU_bound4 : ∀ l, ∫ ω, (U ω l) ^ 4 ∂P ≤ M₁ ^ 4
  hNAR : ∀ ω i, ε ω i = ∑ j, W i j * ε ω j + U ω i
  hRow : ∀ i, ∑ j, |W i j| ≤ τ
  hAdj : ∀ i j, i ≠ j → ¬ G.Adj i j → W i j = 0

section NARAssumpHelpers

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : SimpleGraph (Fin n)} {W : Matrix (Fin n) (Fin n) ℝ} {U ε : Ω → Fin n → ℝ}
  {τ M₁ K : ℝ}

private lemma NARAssump.hK0 (h : NARAssump P G W U ε τ M₁ K) : 0 ≤ K := zero_le_one.trans h.hK1

private lemma NARAssump.hU_int1 (h : NARAssump P G W U ε τ M₁ K) (l : Fin n) :
    Integrable (fun ω ↦ U ω l) P :=
  integrable_of_integrable_pow_four (h.hU_meas l) (h.hU_int4 l)

private lemma NARAssump.hεm (h : NARAssump P G W U ε τ M₁ K) (a : Fin n) :
    Measurable (fun ω ↦ ε ω a) := by
  have hEq : (fun ω ↦ ε ω a) = fun ω ↦ ∑ l : Fin n, ((1 - W)⁻¹) a l * U ω l :=
    funext fun ω ↦ nar_apply_eq_sum W h.hτ0 h.hτ1 h.hRow (h.hNAR ω) a
  rw [hEq]
  exact Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (h.hU_meas l)

private lemma NARAssump.hεMean (h : NARAssump P G W U ε τ M₁ K) (a : Fin n) :
    ∫ ω, ε ω a ∂P = 0 := by
  have hEq : (fun ω ↦ ε ω a) = fun ω ↦ ∑ l : Fin n, ((1 - W)⁻¹) a l * U ω l :=
    funext fun ω ↦ nar_apply_eq_sum W h.hτ0 h.hτ1 h.hRow (h.hNAR ω) a
  rw [hEq, integral_finsetSum _ fun l _ ↦ (h.hU_int1 l).const_mul _]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [integral_const_mul, h.hU_mean l, mul_zero]

private lemma NARAssump.hεLp (h : NARAssump P G W U ε τ M₁ K) {q : ℝ≥0∞} (hq : q ≤ 4)
    (a : Fin n) : eLpNorm (fun ω ↦ ε ω a) q P ≤ ENNReal.ofReal K :=
  h.hK ▸ eLpNorm_nar_le W U ε h.hτ0 h.hτ1 h.hM₁ h.hU_meas h.hU_int4 h.hU_bound4
    h.hNAR h.hRow hq a

private lemma NARAssump.htLp (h : NARAssump P G W U ε τ M₁ K) (C : Finset (Fin n)) (r : ℕ)
    {q : ℝ≥0∞} (hq : q ≤ 4) (a : Fin n) :
    eLpNorm (fun ω ↦ narTruncNoise G W (U ω) C r a) q P ≤ ENNReal.ofReal K :=
  h.hK ▸ eLpNorm_narTruncNoise_le G W U h.hτ0 h.hτ1 h.hM₁ h.hU_meas h.hU_int4 h.hU_bound4
    h.hRow C r hq a

private lemma NARAssump.hdLp (h : NARAssump P G W U ε τ M₁ K) {C : Finset (Fin n)} {a : Fin n}
    (ha : a ∈ C) (r : ℕ) {q : ℝ≥0∞} (hq : q ≤ 4) :
    eLpNorm (fun ω ↦ ε ω a - narTruncNoise G W (U ω) C r a) q P ≤
      ENNReal.ofReal (K * τ ^ (r + 1)) := by
  have hEqTail : M₁ * τ ^ (r + 1) / (1 - τ) = K * τ ^ (r + 1) := by rw [h.hK]; ring
  exact hEqTail ▸ eLpNorm_nar_sub_narTruncNoise_le G W U ε h.hτ0 h.hτ1 h.hM₁ h.hU_meas
    h.hU_int4 h.hU_bound4 h.hNAR h.hRow h.hAdj ha r hq

private lemma NARAssump.indep_singleton_top (h : NARAssump P G W U ε τ M₁ K) {i j : Fin n}
    (hTop : graphEdist G i j = ⊤) : IndepFun (fun ω ↦ ε ω i) (fun ω ↦ ε ω j) P := by
  have hSets := indepFun_nar_of_graphEdist_eq_top G W U ε h.hτ0 h.hτ1 h.hRow h.hAdj h.hNAR
    h.hU_meas h.hU_indep {i} {j} fun a ha b hb ↦ by
      rw [Finset.mem_singleton] at ha hb; subst ha hb; exact hTop
  exact hSets.comp (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)
    (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)

private lemma NARAssump.indep_trunc_comp (h : NARAssump P G W U ε τ M₁ K)
    {A B : Finset (Fin n)} {r : ℕ}
    (hSep : ∀ a ∈ A, ∀ b ∈ B, (2 * r : ℝ≥0∞) < graphEdist G a b)
    {f : (A → ℝ) → ℝ} {g : (B → ℝ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    {X Y : Ω → ℝ}
    (hX : (f ∘ fun ω (a : A) ↦ narTruncNoise G W (U ω) A r a.1) = X)
    (hY : (g ∘ fun ω (b : B) ↦ narTruncNoise G W (U ω) B r b.1) = Y) :
    IndepFun X Y P := by
  have hComp := (indepFun_narTruncNoise_of_two_mul_lt_graphEdist G W U h.hU_meas h.hU_indep
    A B r hSep).comp hf hg
  rwa [hX, hY] at hComp

private lemma NARAssump.hK2_4 (h : NARAssump P G W U ε τ M₁ K) : K ^ 2 ≤ K ^ 4 := by
  have h23 : K ^ 2 ≤ K ^ 3 := by nlinarith [h.hK1, sq_nonneg K]
  have h34 : K ^ 3 ≤ K ^ 4 := by nlinarith [h.hK1, pow_nonneg h.hK0 3]
  exact h23.trans h34

private lemma NARAssump.hK3_4 (h : NARAssump P G W U ε τ M₁ K) : K ^ 3 ≤ K ^ 4 := by
  nlinarith [h.hK1, pow_nonneg h.hK0 3]

private lemma NARAssump.hK1_4 (h : NARAssump P G W U ε τ M₁ K) : K ≤ K ^ 4 := by
  have h12 : K ≤ K ^ 2 := by nlinarith [h.hK1, h.hK0]
  exact h12.trans h.hK2_4

private lemma nar_clause_a1_bound (h : NARAssump P G W U ε τ M₁ K) (i j : Fin n) :
    |∫ ω, ε ω i * ε ω j ∂P| ≤ 4 * K ^ 4 * decayPow (Real.sqrt τ) (graphEdist G i j) := by
  have hc2 : 2 * K ^ 2 ≤ 4 * K ^ 4 := by linarith [h.hK2_4, sq_nonneg K]
  cases hEd : G.edist i j with
  | top =>
    have hDistTop : graphEdist G i j = ⊤ := by simp [graphEdist_def, hEd]
    rw [hDistTop, decayPow_top, mul_zero]
    rw [(h.indep_singleton_top hDistTop).integral_fun_mul_eq_mul_integral
      (h.hεm i).aestronglyMeasurable (h.hεm j).aestronglyMeasurable,
      h.hεMean i, h.hεMean j, mul_zero, abs_zero]
  | coe m =>
    have hDistCoe : graphEdist G i j = (m : ℝ≥0∞) := by simp [graphEdist_def, hEd]
    rw [hDistCoe, decayPow_natCast]
    rcases m with _ | m'
    · simp only [pow_zero, mul_one]
      have h1 := (abs_integral_mul_le_of_eLpNorm_two (h.hεm i).aestronglyMeasurable
        (h.hεm j).aestronglyMeasurable h.hK0 h.hK0 (h.hεLp (by norm_num) i)
        (h.hεLp (by norm_num) j)).2
      calc |∫ ω, ε ω i * ε ω j ∂P| ≤ K * K := h1
        _ = K ^ 2 := by ring
        _ ≤ 4 * K ^ 4 := by linarith [h.hK2_4, sq_nonneg K]
    · set m : ℕ := m' + 1
      set r : ℕ := (m - 1) / 2
      have hrSep : (2 * r : ℝ≥0∞) < graphEdist G i j := by
        rw [hDistCoe]; exact_mod_cast (by omega : 2 * r < m)
      have hPowLe := pow_truncRadius_le_sqrt_pow h.hτ0 h.hτ1 (Nat.succ_pos m')
      set ti : Ω → ℝ := fun ω ↦ narTruncNoise G W (U ω) {i} r i
      set tj : Ω → ℝ := fun ω ↦ narTruncNoise G W (U ω) {j} r j
      have htim : Measurable ti := measurable_narTruncNoise G W U h.hU_meas {i} r i
      have htjm : Measurable tj := measurable_narTruncNoise G W U h.hU_meas {j} r j
      have hTailNn : 0 ≤ K * τ ^ (r + 1) := mul_nonneg h.hK0 (pow_nonneg h.hτ0 (r + 1))
      obtain ⟨hI0, _⟩ := abs_integral_mul_le_of_eLpNorm_two htim.aestronglyMeasurable
        htjm.aestronglyMeasurable h.hK0 h.hK0 (h.htLp {i} r (by norm_num) i)
        (h.htLp {j} r (by norm_num) j)
      obtain ⟨hI1, hB1⟩ := abs_integral_mul_le_of_eLpNorm_two
        ((h.hεm i).fun_sub htim).aestronglyMeasurable (h.hεm j).aestronglyMeasurable
        hTailNn h.hK0 (h.hdLp (Finset.mem_singleton_self i) r (by norm_num))
        (h.hεLp (by norm_num) j)
      obtain ⟨hI2, hB2⟩ := abs_integral_mul_le_of_eLpNorm_two
        htim.aestronglyMeasurable ((h.hεm j).fun_sub htjm).aestronglyMeasurable
        h.hK0 hTailNn (h.htLp {i} r (by norm_num) i)
        (h.hdLp (Finset.mem_singleton_self j) r (by norm_num))
      have hInd : IndepFun ti tj P := h.indep_trunc_comp
        (fun a ha b hb ↦ by rw [Finset.mem_singleton] at ha hb; subst ha hb; exact hrSep)
        (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)
        (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩) rfl rfl
      have hZero0 : ∫ ω, ti ω * tj ω ∂P = 0 := by
        rw [hInd.integral_fun_mul_eq_mul_integral htim.aestronglyMeasurable
          htjm.aestronglyMeasurable,
          integral_narTruncNoise_eq_zero G W U h.hU_int1 h.hU_mean {i} r i,
          integral_narTruncNoise_eq_zero G W U h.hU_int1 h.hU_mean {j} r j, mul_zero]
      have hDecomp : (fun ω ↦ ε ω i * ε ω j) =
          fun ω ↦ (ti ω * tj ω + (ε ω i - ti ω) * ε ω j) + ti ω * (ε ω j - tj ω) := by ext ω; ring
      rw [hDecomp, integral_add (hI0.fun_add hI1) hI2, integral_add hI0 hI1, hZero0, zero_add]
      calc |∫ ω, (ε ω i - ti ω) * ε ω j ∂P + ∫ ω, ti ω * (ε ω j - tj ω) ∂P|
          ≤ |∫ ω, (ε ω i - ti ω) * ε ω j ∂P| + |∫ ω, ti ω * (ε ω j - tj ω) ∂P| := abs_add_le _ _
        _ ≤ K * τ ^ (r + 1) * K + K * (K * τ ^ (r + 1)) := add_le_add hB1 hB2
        _ = 2 * K ^ 2 * τ ^ (r + 1) := by ring
        _ ≤ 4 * K ^ 4 * (Real.sqrt τ) ^ m :=
            mul_le_mul hc2 hPowLe (pow_nonneg h.hτ0 (r + 1)) (by positivity)

private lemma nar_clause_a2_bound (h : NARAssump P G W U ε τ M₁ K) (i j : Fin n) :
    |∫ ω, ε ω i * (ε ω j) ^ 2 ∂P| ≤ 4 * K ^ 4 * decayPow (Real.sqrt τ) (graphEdist G i j) := by
  have hc3 : 3 * K ^ 3 ≤ 4 * K ^ 4 := by linarith [h.hK3_4, pow_nonneg h.hK0 3]
  have hεjSq2 : eLpNorm (fun ω ↦ (ε ω j) ^ 2) 2 P ≤ ENNReal.ofReal (K ^ 2) := by
    have hEq : (fun ω ↦ (ε ω j) ^ 2) = fun ω ↦ ε ω j * ε ω j := funext fun ω ↦ sq (ε ω j)
    rw [hEq, sq K]
    exact eLpNorm_mul_two_le_of_eLpNorm_four (h.hεm j).aestronglyMeasurable
      (h.hεm j).aestronglyMeasurable h.hK0 (h.hεLp le_rfl j) (h.hεLp le_rfl j)
  cases hEd : G.edist i j with
  | top =>
    have hDistTop : graphEdist G i j = ⊤ := by simp [graphEdist_def, hEd]
    rw [hDistTop, decayPow_top, mul_zero]
    have hIndSq : IndepFun (fun ω ↦ ε ω i) (fun ω ↦ (ε ω j) ^ 2) P :=
      (h.indep_singleton_top hDistTop).comp measurable_id (measurable_id.pow_const 2)
    rw [hIndSq.integral_fun_mul_eq_mul_integral (h.hεm i).aestronglyMeasurable
      ((h.hεm j).pow_const 2).aestronglyMeasurable, h.hεMean i, zero_mul, abs_zero]
  | coe m =>
    have hDistCoe : graphEdist G i j = (m : ℝ≥0∞) := by simp [graphEdist_def, hEd]
    rw [hDistCoe, decayPow_natCast]
    rcases m with _ | m'
    · simp only [pow_zero, mul_one]
      have h2 := (abs_integral_mul_le_of_eLpNorm_two (h.hεm i).aestronglyMeasurable
        ((h.hεm j).pow_const 2).aestronglyMeasurable h.hK0 (sq_nonneg K)
        (h.hεLp (by norm_num) i) hεjSq2).2
      calc |∫ ω, ε ω i * (ε ω j) ^ 2 ∂P| ≤ K * K ^ 2 := h2
        _ = K ^ 3 := by ring
        _ ≤ 4 * K ^ 4 := by linarith [h.hK3_4, pow_nonneg h.hK0 3]
    · set m : ℕ := m' + 1
      set r : ℕ := (m - 1) / 2
      have hrSep : (2 * r : ℝ≥0∞) < graphEdist G i j := by
        rw [hDistCoe]; exact_mod_cast (by omega : 2 * r < m)
      have hPowLe := pow_truncRadius_le_sqrt_pow h.hτ0 h.hτ1 (Nat.succ_pos m')
      set ti : Ω → ℝ := fun ω ↦ narTruncNoise G W (U ω) {i} r i
      set tj : Ω → ℝ := fun ω ↦ narTruncNoise G W (U ω) {j} r j
      have htim : Measurable ti := measurable_narTruncNoise G W U h.hU_meas {i} r i
      have htjm : Measurable tj := measurable_narTruncNoise G W U h.hU_meas {j} r j
      have hTailNn : 0 ≤ K * τ ^ (r + 1) := mul_nonneg h.hK0 (pow_nonneg h.hτ0 (r + 1))
      have htjSq2 : eLpNorm (fun ω ↦ (tj ω) ^ 2) 2 P ≤ ENNReal.ofReal (K ^ 2) := by
        have hEq : (fun ω ↦ (tj ω) ^ 2) = fun ω ↦ tj ω * tj ω := funext fun ω ↦ sq (tj ω)
        rw [hEq, sq K]
        exact eLpNorm_mul_two_le_of_eLpNorm_four htjm.aestronglyMeasurable
          htjm.aestronglyMeasurable h.hK0 (h.htLp {j} r le_rfl j) (h.htLp {j} r le_rfl j)
      obtain ⟨hI0, _⟩ := abs_integral_mul_le_of_eLpNorm_two htim.aestronglyMeasurable
        (htjm.pow_const 2).aestronglyMeasurable h.hK0 (sq_nonneg K)
        (h.htLp {i} r (by norm_num) i) htjSq2
      obtain ⟨hI1, hB1⟩ := abs_integral_mul_le_of_eLpNorm_two
        ((h.hεm i).fun_sub htim).aestronglyMeasurable ((h.hεm j).pow_const 2).aestronglyMeasurable
        hTailNn (sq_nonneg K) (h.hdLp (Finset.mem_singleton_self i) r (by norm_num)) hεjSq2
      have hProd2 := eLpNorm_mul_two_le_of_eLpNorm_four htim.aestronglyMeasurable
        ((h.hεm j).fun_sub htjm).aestronglyMeasurable h.hK0 (h.htLp {i} r le_rfl i)
        (h.hdLp (Finset.mem_singleton_self j) r le_rfl)
      have hSum2 : eLpNorm (fun ω ↦ ε ω j + tj ω) 2 P ≤ ENNReal.ofReal (2 * K) := by
        calc eLpNorm (fun ω ↦ ε ω j + tj ω) 2 P
            ≤ eLpNorm (fun ω ↦ ε ω j) 2 P + eLpNorm tj 2 P := eLpNorm_add_le (by norm_num)
          _ ≤ ENNReal.ofReal K + ENNReal.ofReal K :=
              add_le_add (h.hεLp (by norm_num) j) (h.htLp {j} r (by norm_num) j)
          _ = ENNReal.ofReal (2 * K) := by rw [← ENNReal.ofReal_add h.hK0 h.hK0, two_mul]
      obtain ⟨hI2, hB2⟩ := abs_integral_mul_le_of_eLpNorm_two
        (htim.fun_mul ((h.hεm j).fun_sub htjm)).aestronglyMeasurable
        ((h.hεm j).fun_add htjm).aestronglyMeasurable
        (mul_nonneg h.hK0 hTailNn) (mul_nonneg zero_le_two h.hK0) hProd2 hSum2
      have hIndSq : IndepFun ti (fun ω ↦ (tj ω) ^ 2) P := h.indep_trunc_comp
        (fun a ha b hb ↦ by rw [Finset.mem_singleton] at ha hb; subst ha hb; exact hrSep)
        (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩)
        ((measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩).pow_const 2) rfl rfl
      have hZero0 : ∫ ω, ti ω * (tj ω) ^ 2 ∂P = 0 := by
        rw [hIndSq.integral_fun_mul_eq_mul_integral htim.aestronglyMeasurable
          (htjm.pow_const 2).aestronglyMeasurable,
          integral_narTruncNoise_eq_zero G W U h.hU_int1 h.hU_mean {i} r i, zero_mul]
      have hDecomp : (fun ω ↦ ε ω i * (ε ω j) ^ 2) = fun ω ↦ (ti ω * (tj ω) ^ 2 +
          (ε ω i - ti ω) * (ε ω j) ^ 2) + (ti ω * (ε ω j - tj ω)) * (ε ω j + tj ω) := by ext ω; ring
      rw [hDecomp, integral_add (hI0.fun_add hI1) hI2, integral_add hI0 hI1, hZero0, zero_add]
      calc |∫ ω, (ε ω i - ti ω) * (ε ω j) ^ 2 ∂P +
            ∫ ω, (ti ω * (ε ω j - tj ω)) * (ε ω j + tj ω) ∂P|
          ≤ |∫ ω, (ε ω i - ti ω) * (ε ω j) ^ 2 ∂P| +
            |∫ ω, (ti ω * (ε ω j - tj ω)) * (ε ω j + tj ω) ∂P| := abs_add_le _ _
        _ ≤ K * τ ^ (r + 1) * K ^ 2 + K * (K * τ ^ (r + 1)) * (2 * K) := add_le_add hB1 hB2
        _ = 3 * K ^ 3 * τ ^ (r + 1) := by ring
        _ ≤ 4 * K ^ 4 * (Real.sqrt τ) ^ m :=
            mul_le_mul hc3 hPowLe (pow_nonneg h.hτ0 (r + 1)) (by positivity)

private lemma eLpNorm_mul_sub_trunc_le (h : NARAssump P G W U ε τ M₁ K)
    (C : Finset (Fin n)) {a b : Fin n} (ha : a ∈ C) (hb : b ∈ C) (r : ℕ) :
    eLpNorm (fun ω ↦ ε ω a * ε ω b -
      narTruncNoise G W (U ω) C r a * narTruncNoise G W (U ω) C r b) 2 P ≤
      ENNReal.ofReal (2 * K ^ 2 * τ ^ (r + 1)) := by
  have hTailNn : 0 ≤ K * τ ^ (r + 1) := mul_nonneg h.hK0 (pow_nonneg h.hτ0 (r + 1))
  set ta : Ω → ℝ := fun ω ↦ narTruncNoise G W (U ω) C r a
  set tb : Ω → ℝ := fun ω ↦ narTruncNoise G W (U ω) C r b
  have hta := measurable_narTruncNoise G W U h.hU_meas C r a
  have htb := measurable_narTruncNoise G W U h.hU_meas C r b
  have h1 := eLpNorm_mul_two_le_of_eLpNorm_four
    ((h.hεm a).fun_sub hta).aestronglyMeasurable (h.hεm b).aestronglyMeasurable
    hTailNn (h.hdLp ha r le_rfl) (h.hεLp le_rfl b)
  have h2 := eLpNorm_mul_two_le_of_eLpNorm_four hta.aestronglyMeasurable
    ((h.hεm b).fun_sub htb).aestronglyMeasurable h.hK0 (h.htLp C r le_rfl a) (h.hdLp hb r le_rfl)
  have hEq : (fun ω ↦ ε ω a * ε ω b - ta ω * tb ω) =
      fun ω ↦ (ε ω a - ta ω) * ε ω b + ta ω * (ε ω b - tb ω) := by ext ω; ring
  calc eLpNorm (fun ω ↦ ε ω a * ε ω b - ta ω * tb ω) 2 P
      = eLpNorm (fun ω ↦ (ε ω a - ta ω) * ε ω b + ta ω * (ε ω b - tb ω)) 2 P := by rw [hEq]
    _ ≤ eLpNorm (fun ω ↦ (ε ω a - ta ω) * ε ω b) 2 P +
        eLpNorm (fun ω ↦ ta ω * (ε ω b - tb ω)) 2 P := eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal (K * τ ^ (r + 1) * K) + ENNReal.ofReal (K * (K * τ ^ (r + 1))) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal (2 * K ^ 2 * τ ^ (r + 1)) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hTailNn h.hK0) (mul_nonneg h.hK0 hTailNn)]
        congr 1; ring

private lemma nar_clause_b_bound (h : NARAssump P G W U ε τ M₁ K) (i j k l : Fin n) :
    |cov[fun ω ↦ ε ω i * ε ω j, fun ω ↦ ε ω k * ε ω l; P]| ≤
      4 * K ^ 4 * decayPow (Real.sqrt τ) (pairSetDist (graphEdist G) i j k l) := by
  have hProd2 : ∀ a b, eLpNorm (fun ω ↦ ε ω a * ε ω b) 2 P ≤ ENNReal.ofReal (K ^ 2) :=
    fun a b ↦ (sq K) ▸ eLpNorm_mul_two_le_of_eLpNorm_four (h.hεm a).aestronglyMeasurable
      (h.hεm b).aestronglyMeasurable h.hK0 (h.hεLp le_rfl a) (h.hεLp le_rfl b)
  rw [enat_cast_pairSetDist]
  cases hD : min (min (G.edist i k) (G.edist i l)) (min (G.edist j k) (G.edist j l)) with
  | top =>
    have hPairTop : pairSetDist (graphEdist G) i j k l = ⊤ := by
      rw [enat_cast_pairSetDist, hD]; rfl
    rw [ENat.toENNReal_top, decayPow_top, mul_zero]
    have hSepTop : ∀ a ∈ ({i, j} : Finset (Fin n)), ∀ b ∈ ({k, l} : Finset (Fin n)),
        graphEdist G a b = ⊤ := fun a ha b hb ↦
      top_le_iff.mp (hPairTop ▸ pairSetDist_le_mem (graphEdist G) i j k l ha hb)
    have hComp := (indepFun_nar_of_graphEdist_eq_top G W U ε h.hτ0 h.hτ1 h.hRow h.hAdj h.hNAR
      h.hU_meas h.hU_indep {i, j} {k, l} hSepTop).comp
      ((measurable_pi_apply ⟨i, by simp⟩).fun_mul (measurable_pi_apply ⟨j, by simp⟩))
      ((measurable_pi_apply ⟨k, by simp⟩).fun_mul (measurable_pi_apply ⟨l, by simp⟩))
    have hEqA : ((fun f : ({i, j} : Finset (Fin n)) → ℝ ↦
        f ⟨i, by simp⟩ * f ⟨j, by simp⟩) ∘ fun ω (a : ({i, j} : Finset (Fin n))) ↦ ε ω a.1) =
        fun ω ↦ ε ω i * ε ω j := rfl
    have hEqB : ((fun g : ({k, l} : Finset (Fin n)) → ℝ ↦
        g ⟨k, by simp⟩ * g ⟨l, by simp⟩) ∘ fun ω (b : ({k, l} : Finset (Fin n))) ↦ ε ω b.1) =
        fun ω ↦ ε ω k * ε ω l := rfl
    rw [hEqA, hEqB] at hComp
    rw [hComp.covariance_eq_zero (memLp_two_of_eLpNorm_le (hProd2 i j))
      (memLp_two_of_eLpNorm_le (hProd2 k l)), abs_zero]
  | coe m =>
    rw [ENat.toENNReal_coe, decayPow_natCast]
    rcases m with _ | m'
    · simp only [pow_zero, mul_one]
      have hCov := abs_covariance_le_of_eLpNorm_two
        ((h.hεm i).fun_mul (h.hεm j)).aestronglyMeasurable
        ((h.hεm k).fun_mul (h.hεm l)).aestronglyMeasurable
        (sq_nonneg K) (sq_nonneg K) (hProd2 i j) (hProd2 k l)
      exact hCov.trans (by nlinarith [sq_nonneg K])
    · set m : ℕ := m' + 1
      set r : ℕ := (m - 1) / 2
      have hmCoe : pairSetDist (graphEdist G) i j k l = (m : ℝ≥0∞) := by
        rw [enat_cast_pairSetDist, hD, ENat.toENNReal_coe]
      have hSep : ∀ a ∈ ({i, j} : Finset (Fin n)), ∀ b ∈ ({k, l} : Finset (Fin n)),
          (2 * r : ℝ≥0∞) < graphEdist G a b := by
        intro a ha b hb
        have hLt : (2 * r : ℝ≥0∞) < (m : ℝ≥0∞) := by exact_mod_cast (by omega : 2 * r < m)
        exact lt_of_lt_of_le (hmCoe ▸ hLt) (pairSetDist_le_mem (graphEdist G) i j k l ha hb)
      have hPowLe := pow_truncRadius_le_sqrt_pow h.hτ0 h.hτ1 (Nat.succ_pos m')
      let A : Finset (Fin n) := {i, j}
      let B : Finset (Fin n) := {k, l}
      have htm : ∀ C a, Measurable (fun ω ↦ narTruncNoise G W (U ω) C r a) :=
        fun C a ↦ measurable_narTruncNoise G W U h.hU_meas C r a
      have hTProd : ∀ C x y,
          eLpNorm (fun ω ↦ narTruncNoise G W (U ω) C r x * narTruncNoise G W (U ω) C r y) 2 P ≤
            ENNReal.ofReal (K ^ 2) := fun C x y ↦
        (sq K) ▸ eLpNorm_mul_two_le_of_eLpNorm_four (htm C x).aestronglyMeasurable
          (htm C y).aestronglyMeasurable h.hK0 (h.htLp C r le_rfl x) (h.htLp C r le_rfl y)
      have hDiffA2 := eLpNorm_mul_sub_trunc_le h A (Finset.mem_insert_self i {j})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) r
      have hDiffB2 := eLpNorm_mul_sub_trunc_le h B (Finset.mem_insert_self k {l})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self l)) r
      have hfA : Measurable (fun f : A → ℝ ↦ f ⟨i, by simp [A]⟩ * f ⟨j, by simp [A]⟩) :=
        (measurable_pi_apply (⟨i, by simp [A]⟩ : A)).fun_mul
          (measurable_pi_apply (⟨j, by simp [A]⟩ : A))
      have hfB : Measurable (fun g : B → ℝ ↦ g ⟨k, by simp [B]⟩ * g ⟨l, by simp [B]⟩) :=
        (measurable_pi_apply (⟨k, by simp [B]⟩ : B)).fun_mul
          (measurable_pi_apply (⟨l, by simp [B]⟩ : B))
      have hInd := h.indep_trunc_comp hSep hfA hfB rfl rfl
      have hCov0 : cov[fun ω ↦ narTruncNoise G W (U ω) A r i * narTruncNoise G W (U ω) A r j,
          fun ω ↦ narTruncNoise G W (U ω) B r k * narTruncNoise G W (U ω) B r l; P] = 0 :=
        hInd.covariance_eq_zero (memLp_two_of_eLpNorm_le (hTProd A i j))
          (memLp_two_of_eLpNorm_le (hTProd B k l))
      have h2Tail : 0 ≤ 2 * K ^ 2 * τ ^ (r + 1) :=
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg K)) (pow_nonneg h.hτ0 (r + 1))
      have hC1 := abs_covariance_le_of_eLpNorm_two
        (((h.hεm i).fun_mul (h.hεm j)).fun_sub ((htm A i).fun_mul (htm A j))).aestronglyMeasurable
        ((h.hεm k).fun_mul (h.hεm l)).aestronglyMeasurable
        h2Tail (sq_nonneg K) hDiffA2 (hProd2 k l)
      have hC2 := abs_covariance_le_of_eLpNorm_two
        ((htm A i).fun_mul (htm A j)).aestronglyMeasurable
        (((h.hεm k).fun_mul (h.hεm l)).fun_sub ((htm B k).fun_mul (htm B l))).aestronglyMeasurable
        (sq_nonneg K) h2Tail (hTProd A i j) hDiffB2
      have hCovLe := abs_covariance_le_of_approx
        (memLp_two_of_eLpNorm_le (hProd2 i j)) (memLp_two_of_eLpNorm_le (hTProd A i j))
        (memLp_two_of_eLpNorm_le (hProd2 k l)) (memLp_two_of_eLpNorm_le (hTProd B k l))
        hCov0 hC1 hC2
      calc |cov[fun ω ↦ ε ω i * ε ω j, fun ω ↦ ε ω k * ε ω l; P]|
          ≤ 2 * K ^ 2 * τ ^ (r + 1) * K ^ 2 + K ^ 2 * (2 * K ^ 2 * τ ^ (r + 1)) := hCovLe
        _ = 4 * K ^ 4 * τ ^ (r + 1) := by ring
        _ ≤ 4 * K ^ 4 * (Real.sqrt τ) ^ m :=
            mul_le_mul_of_nonneg_left hPowLe (by positivity)

private lemma nar_clause_c_bound (hAssump : NARAssump P G W U ε τ M₁ K)
    (i : Fin n) (A : Finset (Fin n)) (w : Fin n → ℝ) (Mw : ℝ) (hMw : 0 ≤ Mw)
    (hw : ∀ j ∈ A, |w j| ≤ Mw) (t : ℝ) (h : ℝ → ℝ) (B₀ B₁ : ℝ)
    (hh : Differentiable ℝ h) (hB₀ : ∀ x, |h x| ≤ B₀) (hB₁ : ∀ x, |deriv h x| ≤ B₁) :
    |cov[fun ω ↦ ε ω i, fun ω ↦ h (t * ∑ j ∈ A, w j * ε ω j); P]| ≤
      4 * K ^ 4 * (B₀ + B₁) * (1 + |t| * Mw * (A.card : ℝ)) *
        decayPow (Real.sqrt τ) (setDist (graphEdist G) i A) := by
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg (h 0)).trans (hB₀ 0)
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg (deriv h 0)).trans (hB₁ 0)
  have hB₀₁ : 0 ≤ B₀ + B₁ := add_nonneg hB₀_nn hB₁_nn
  set SA : Ω → ℝ := fun ω ↦ ∑ j ∈ A, w j * ε ω j
  have hSAm : Measurable SA :=
    Finset.measurable_sum A fun j _ ↦ measurable_const.mul (hAssump.hεm j)
  have hHm : Measurable (fun ω ↦ h (t * SA ω)) :=
    hh.continuous.measurable.comp (measurable_const.mul hSAm)
  have hH2 : eLpNorm (fun ω ↦ h (t * SA ω)) 2 P ≤ ENNReal.ofReal B₀ :=
    (eLpNorm_le_of_ae_bound hHm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB₀ _)).trans_eq
      (by simp)
  have hPhi : Measurable (fun f : A → ℝ ↦ h (t * ∑ j : A, w j.1 * f j)) :=
    hh.continuous.measurable.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)))
  rw [enat_cast_setDist]
  cases hD : A.inf (G.edist i) with
  | top =>
    have hSetTop : setDist (graphEdist G) i A = ⊤ := by rw [enat_cast_setDist, hD]; rfl
    rw [ENat.toENNReal_top, decayPow_top, mul_zero]
    have hSepTop : ∀ a ∈ ({i} : Finset (Fin n)), ∀ b ∈ A, graphEdist G a b = ⊤ := by
      intro a ha b hb; rw [Finset.mem_singleton.mp ha, ← top_le_iff]
      exact hSetTop ▸ setDist_le_of_mem (graphEdist G) i hb
    have hComp := (indepFun_nar_of_graphEdist_eq_top G W U ε hAssump.hτ0 hAssump.hτ1
      hAssump.hRow hAssump.hAdj hAssump.hNAR hAssump.hU_meas hAssump.hU_indep {i} A hSepTop).comp
      (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩) hPhi
    have hEq : ((fun f : A → ℝ ↦ h (t * ∑ j : A, w j.1 * f j)) ∘
        fun ω (j : A) ↦ ε ω j.1) = fun ω ↦ h (t * SA ω) := by
      ext ω; simp only [Function.comp_apply, SA]
      rw [Finset.univ_eq_attach, Finset.sum_attach A (fun j ↦ w j * ε ω j)]
    have hInd : IndepFun (fun ω ↦ ε ω i) (fun ω ↦ h (t * SA ω)) P := hEq ▸ hComp
    rw [hInd.covariance_eq_zero (memLp_two_of_eLpNorm_le (hAssump.hεLp (by norm_num) i))
      (memLp_two_of_eLpNorm_le hH2), abs_zero]
  | coe m =>
    rw [ENat.toENNReal_coe, decayPow_natCast]
    have hMwCard : 0 ≤ Mw * (A.card : ℝ) := mul_nonneg hMw (Nat.cast_nonneg A.card)
    have htMwCard : 0 ≤ |t| * Mw * (A.card : ℝ) := by
      rw [mul_assoc]; exact mul_nonneg (abs_nonneg t) hMwCard
    have hFactorGe : 1 ≤ 1 + |t| * Mw * (A.card : ℝ) := le_add_of_nonneg_right htMwCard
    have h4K4 : 0 ≤ 4 * K ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hAssump.hK0 4)
    have h4K4B : 0 ≤ 4 * K ^ 4 * (B₀ + B₁) := mul_nonneg h4K4 hB₀₁
    have hKLe : K ≤ 2 * K ^ 4 := by linarith [hAssump.hK1_4, hAssump.hK0]
    rcases m with _ | m'
    · simp only [pow_zero, mul_one]
      have hCov := abs_covariance_le_of_eLpNorm_two
        (hAssump.hεm i).aestronglyMeasurable hHm.aestronglyMeasurable hAssump.hK0 hB₀_nn
        (hAssump.hεLp (by norm_num) i) hH2
      calc |cov[fun ω ↦ ε ω i, fun ω ↦ h (t * SA ω); P]|
          ≤ K * B₀ := hCov
        _ ≤ (4 * K ^ 4) * (B₀ + B₁) :=
            mul_le_mul (by linarith [pow_nonneg hAssump.hK0 4])
              (le_add_of_nonneg_right hB₁_nn) hB₀_nn h4K4
        _ ≤ (4 * K ^ 4 * (B₀ + B₁)) * (1 + |t| * Mw * (A.card : ℝ)) :=
            le_mul_of_one_le_right h4K4B hFactorGe
    · set m : ℕ := m' + 1
      set r : ℕ := (m - 1) / 2
      have hmCoe : setDist (graphEdist G) i A = (m : ℝ≥0∞) := by
        rw [enat_cast_setDist, hD, ENat.toENNReal_coe]
      have hSep : ∀ a ∈ ({i} : Finset (Fin n)), ∀ b ∈ A, (2 * r : ℝ≥0∞) < graphEdist G a b := by
        intro a ha b hb; rw [Finset.mem_singleton.mp ha]
        have hLt : (2 * r : ℝ≥0∞) < (m : ℝ≥0∞) := by exact_mod_cast (by omega : 2 * r < m)
        exact lt_of_lt_of_le (hmCoe ▸ hLt) (setDist_le_of_mem (graphEdist G) i hb)
      have hPowLe := pow_truncRadius_le_sqrt_pow hAssump.hτ0 hAssump.hτ1 (Nat.succ_pos m')
      set ti : Ω → ℝ := fun ω ↦ narTruncNoise G W (U ω) {i} r i
      set Stilde : Ω → ℝ := fun ω ↦ ∑ j ∈ A, w j * narTruncNoise G W (U ω) A r j
      have htim : Measurable ti := measurable_narTruncNoise G W U hAssump.hU_meas {i} r i
      have hStildem : Measurable Stilde := Finset.measurable_sum A fun j _ ↦
        measurable_const.mul (measurable_narTruncNoise G W U hAssump.hU_meas A r j)
      have hHtildeM : Measurable (fun ω ↦ h (t * Stilde ω)) :=
        hh.continuous.measurable.comp (measurable_const.mul hStildem)
      have hti2 := hAssump.htLp {i} r (q := 2) (by norm_num) i
      have hHtilde2 : eLpNorm (fun ω ↦ h (t * Stilde ω)) 2 P ≤ ENNReal.ofReal B₀ :=
        (eLpNorm_le_of_ae_bound hHtildeM.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hB₀ _)).trans_eq
          (by simp)
      have hTailNn : 0 ≤ K * τ ^ (r + 1) := mul_nonneg hAssump.hK0 (pow_nonneg hAssump.hτ0 (r + 1))
      have hEq : ((fun f : A → ℝ ↦ h (t * ∑ j : A, w j.1 * f j)) ∘
          fun ω (j : A) ↦ narTruncNoise G W (U ω) A r j.1) = fun ω ↦ h (t * Stilde ω) := by
        ext ω; simp only [Function.comp_apply, Stilde]
        rw [Finset.univ_eq_attach,
          Finset.sum_attach A (fun j ↦ w j * narTruncNoise G W (U ω) A r j)]
      have hInd : IndepFun ti (fun ω ↦ h (t * Stilde ω)) P := hAssump.indep_trunc_comp hSep
        (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩) hPhi rfl hEq
      have hCov0 : cov[ti, fun ω ↦ h (t * Stilde ω); P] = 0 :=
        hInd.covariance_eq_zero (memLp_two_of_eLpNorm_le hti2)
          (memLp_two_of_eLpNorm_le hHtilde2)
      have hC1 := abs_covariance_le_of_eLpNorm_two
        ((hAssump.hεm i).fun_sub htim).aestronglyMeasurable hHm.aestronglyMeasurable
        hTailNn hB₀_nn (hAssump.hdLp (Finset.mem_singleton_self i) r (by norm_num)) hH2
      have hSumDiff2 : eLpNorm (fun ω ↦ SA ω - Stilde ω) 2 P ≤
          ENNReal.ofReal (Mw * (A.card : ℝ) * (K * τ ^ (r + 1))) := by
        have hEqSum : (fun ω ↦ SA ω - Stilde ω) =
            ∑ j ∈ A, fun ω ↦ w j * (ε ω j - narTruncNoise G W (U ω) A r j) := by
          ext ω; simp only [SA, Stilde, Finset.sum_apply, ← Finset.sum_sub_distrib, mul_sub]
        rw [hEqSum]
        calc eLpNorm (∑ j ∈ A, fun ω ↦ w j * (ε ω j - narTruncNoise G W (U ω) A r j)) 2 P
            ≤ ∑ j ∈ A, eLpNorm (fun ω ↦ w j * (ε ω j - narTruncNoise G W (U ω) A r j)) 2 P :=
              eLpNorm_sum_le (by norm_num)
          _ = ∑ j ∈ A, ‖w j‖ₑ * eLpNorm (fun ω ↦ ε ω j - narTruncNoise G W (U ω) A r j) 2 P :=
              Finset.sum_congr rfl fun j _ ↦
                eLpNorm_const_smul (w j) (fun ω ↦ ε ω j - narTruncNoise G W (U ω) A r j) 2 P
          _ ≤ ∑ _j ∈ A, ENNReal.ofReal Mw * ENNReal.ofReal (K * τ ^ (r + 1)) :=
              Finset.sum_le_sum fun j hj ↦ by
                rw [Real.eNorm_eq_ofReal_abs]
                exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hw j hj))
                  (hAssump.hdLp hj r (by norm_num))
          _ = ENNReal.ofReal (Mw * (A.card : ℝ) * (K * τ ^ (r + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul hMw,
                ← ENNReal.ofReal_natCast A.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg A.card)]
              congr 1; ring
      have hDiffH2 : eLpNorm (fun ω ↦ h (t * SA ω) - h (t * Stilde ω)) 2 P ≤
          ENNReal.ofReal (B₁ * |t| * (Mw * (A.card : ℝ) * (K * τ ^ (r + 1)))) := by
        have hLip : ∀ ω, ‖h (t * SA ω) - h (t * Stilde ω)‖ ≤ (B₁ * |t|) * ‖SA ω - Stilde ω‖ := by
          intro ω
          have hMVT := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hh z)
            (fun z _ ↦ by simpa [Real.norm_eq_abs] using hB₁ z)
            (Set.mem_univ _) (Set.mem_univ _) (x := t * Stilde ω) (y := t * SA ω)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul] at hMVT
          rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith
        calc eLpNorm (fun ω ↦ h (t * SA ω) - h (t * Stilde ω)) 2 P
            ≤ ENNReal.ofReal (B₁ * |t|) * eLpNorm (fun ω ↦ SA ω - Stilde ω) 2 P :=
              eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hHm.fun_sub hHtildeM).aestronglyMeasurable
                (Filter.Eventually.of_forall hLip) 2
          _ ≤ ENNReal.ofReal (B₁ * |t|) *
              ENNReal.ofReal (Mw * (A.card : ℝ) * (K * τ ^ (r + 1))) :=
              mul_le_mul_of_nonneg_left hSumDiff2 bot_le
          _ = ENNReal.ofReal (B₁ * |t| * (Mw * (A.card : ℝ) * (K * τ ^ (r + 1)))) :=
              (ENNReal.ofReal_mul (mul_nonneg hB₁_nn (abs_nonneg t))).symm
      have hProdNn : 0 ≤ B₁ * |t| * (Mw * (A.card : ℝ) * (K * τ ^ (r + 1))) :=
        mul_nonneg (mul_nonneg hB₁_nn (abs_nonneg t)) (mul_nonneg hMwCard hTailNn)
      have hC2 := abs_covariance_le_of_eLpNorm_two
        htim.aestronglyMeasurable (hHm.fun_sub hHtildeM).aestronglyMeasurable
        hAssump.hK0 hProdNn hti2 hDiffH2
      have hCovLe := abs_covariance_le_of_approx
        (memLp_two_of_eLpNorm_le (hAssump.hεLp (by norm_num) i)) (memLp_two_of_eLpNorm_le hti2)
        (memLp_two_of_eLpNorm_le hH2) (memLp_two_of_eLpNorm_le hHtilde2) hCov0 hC1 hC2
      have hK2Le : K ^ 2 ≤ 2 * K ^ 4 := by linarith [hAssump.hK2_4, sq_nonneg K]
      have h2K4 : 0 ≤ 2 * K ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hAssump.hK0 4)
      have h2K4B : 0 ≤ 2 * K ^ 4 * (B₀ + B₁) := mul_nonneg h2K4 hB₀₁
      calc |cov[fun ω ↦ ε ω i, fun ω ↦ h (t * SA ω); P]|
          ≤ (K * τ ^ (r + 1)) * B₀ +
            K * (B₁ * |t| * (Mw * (A.card : ℝ) * (K * τ ^ (r + 1)))) := hCovLe
        _ = (K * B₀ + K ^ 2 * B₁ * (|t| * Mw * (A.card : ℝ))) * τ ^ (r + 1) := by ring
        _ ≤ (4 * K ^ 4 * (B₀ + B₁) * (1 + |t| * Mw * (A.card : ℝ))) * τ ^ (r + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hAssump.hτ0 (r + 1))
            have hT1 : K * B₀ ≤ 2 * K ^ 4 * (B₀ + B₁) * (1 + |t| * Mw * (A.card : ℝ)) :=
              (mul_le_mul hKLe (le_add_of_nonneg_right hB₁_nn) hB₀_nn h2K4).trans
                (le_mul_of_one_le_right h2K4B hFactorGe)
            have hT2 : K ^ 2 * B₁ * (|t| * Mw * (A.card : ℝ)) ≤
                2 * K ^ 4 * (B₀ + B₁) * (1 + |t| * Mw * (A.card : ℝ)) :=
              mul_le_mul (mul_le_mul hK2Le (le_add_of_nonneg_left hB₀_nn) hB₁_nn h2K4)
                (le_add_of_nonneg_left zero_le_one) htMwCard h2K4B
            linarith
        _ ≤ 4 * K ^ 4 * (B₀ + B₁) * (1 + |t| * Mw * (A.card : ℝ)) * (Real.sqrt τ) ^ m :=
            mul_le_mul_of_nonneg_left hPowLe
              (mul_nonneg h4K4B (le_trans zero_le_one hFactorGe))

end NARAssumpHelpers

/-- Any network autoregressive error process $\epsilon_i = \sum_j w_{ij} \epsilon_j + U_i$ on a
simple graph `G` with row $\ell_1$ sum at most $\tau \in [0, 1)$, supported on closed edges of `G`
(`i ≠ j → ¬ G.Adj i j → W i j = 0`), and driven by independent centered innovations with
uniformly bounded fourth moments satisfies exponential correlation decay `IsExpCorrDecay` with
decay rate $\rho = \tau^{1/2}$. -/
theorem nar_satisfies_isExpCorrDecay {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {W : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {U ε : ∀ n, Ω n → Fin n → ℝ} {τ M : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (hU_meas : ∀ n i, Measurable (fun ω ↦ U n ω i))
    (hU_indep : ∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n))
    (hU_mean : ∀ n i, ∫ ω, U n ω i ∂(P n) = 0)
    (hU_int4 : ∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n))
    (hU_bound4 : ∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4)
    (hNAR : ∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i)
    (hRow : ∀ n i, ∑ j : Fin n, |W n i j| ≤ τ)
    (hAdj : ∀ n i j, i ≠ j → ¬ (G n).Adj i j → W n i j = 0) :
    ∃ c > 0, IsExpCorrDecay P (fun n ↦ graphEdist (G n)) ε (Real.sqrt τ) c := by
  let M₁ : ℝ := max |M| 1
  have hM₁ : 0 ≤ M₁ := zero_le_one.trans (le_max_right _ _)
  have hBoundM₁ : ∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M₁ ^ 4 := fun n i ↦ by
    refine (hU_bound4 n i).trans ?_
    have hEq : M ^ 4 = |M| ^ 4 := by
      calc M ^ 4 = (M ^ 2) ^ 2 := by ring
        _ = (|M| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |M| ^ 4 := by ring
    rw [hEq]; exact pow_le_pow_left₀ (abs_nonneg M) (le_max_left _ _) 4
  let K : ℝ := M₁ / (1 - τ)
  have hK1 : 1 ≤ K := (one_le_div (sub_pos.mpr hτ.2)).mpr (by linarith [hτ.1, le_max_right |M| 1])
  have hAssump : ∀ n, NARAssump (P n) (G n) (W n) (U n) (ε n) τ M₁ K := fun n ↦
    ⟨hτ.1, hτ.2, hM₁, rfl, hK1, hU_meas n, hU_indep n, hU_mean n, hU_int4 n,
      hBoundM₁ n, hNAR n, hRow n, hAdj n⟩
  refine ⟨4 * K ^ 4, by positivity, ?_⟩
  exact ⟨fun n i j ↦ ⟨nar_clause_a1_bound (hAssump n) i j, nar_clause_a2_bound (hAssump n) i j⟩,
    fun n i j k l ↦ nar_clause_b_bound (hAssump n) i j k l,
    fun n i A w Mw hMw hw t h B₀ B₁ hh hB₀ hB₁ ↦
      nar_clause_c_bound (hAssump n) i A w Mw hMw hw t h B₀ B₁ hh hB₀ hB₁⟩

/-- Variant of `nar_satisfies_isExpCorrDecay` where zero-diagonal adjacency support
`¬ (G n).Adj i j → W n i j = 0` is assumed. -/
theorem nar_satisfies_isExpCorrDecay_strictAdj {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {W : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {U ε : ∀ n, Ω n → Fin n → ℝ} {τ M : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (hU_meas : ∀ n i, Measurable (fun ω ↦ U n ω i))
    (hU_indep : ∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n))
    (hU_mean : ∀ n i, ∫ ω, U n ω i ∂(P n) = 0)
    (hU_int4 : ∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n))
    (hU_bound4 : ∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4)
    (hNAR : ∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i)
    (hRow : ∀ n i, ∑ j : Fin n, |W n i j| ≤ τ)
    (hAdj : ∀ n i j, ¬ (G n).Adj i j → W n i j = 0) :
    ∃ c > 0, IsExpCorrDecay P (fun n ↦ graphEdist (G n)) ε (Real.sqrt τ) c :=
  nar_satisfies_isExpCorrDecay hτ hU_meas hU_indep hU_mean hU_int4 hU_bound4 hNAR hRow
    fun n i j _ hnot ↦ hAdj n i j hnot

/-- Unweighted norm-repaired exponential correlation decay corollary for network autoregressive
models. -/
theorem nar_satisfies_isUnweightedExpCorrDecay {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {G : ∀ n, SimpleGraph (Fin n)} {W : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {U ε : ∀ n, Ω n → Fin n → ℝ} {τ M : ℝ}
    (hτ : τ ∈ Set.Ico (0 : ℝ) 1)
    (hU_meas : ∀ n i, Measurable (fun ω ↦ U n ω i))
    (hU_indep : ∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n))
    (hU_mean : ∀ n i, ∫ ω, U n ω i ∂(P n) = 0)
    (hU_int4 : ∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n))
    (hU_bound4 : ∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4)
    (hNAR : ∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i)
    (hRow : ∀ n i, ∑ j : Fin n, |W n i j| ≤ τ)
    (hAdj : ∀ n i j, i ≠ j → ¬ (G n).Adj i j → W n i j = 0) :
    ∃ c > 0, IsUnweightedExpCorrDecay P (fun n ↦ graphEdist (G n)) ε (Real.sqrt τ) c := by
  obtain ⟨c, hc, hDec⟩ :=
    nar_satisfies_isExpCorrDecay hτ hU_meas hU_indep hU_mean hU_int4 hU_bound4 hNAR hRow hAdj
  exact ⟨c, hc, hDec.to_isUnweightedExpCorrDecay⟩

end MainTheorem

/-! ### 5. Non-Vacuity Witness on a Connected Graph NAR Model -/

section NonVacuityWitness

private noncomputable def narFairBool : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure narFairBool := by
  refine ⟨?_⟩
  simp only [narFairBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, smul_eq_mul, mul_one]
  exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)

private noncomputable def narRadPi (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ ↦ narFairBool

private instance (n : ℕ) : IsProbabilityMeasure (narRadPi n) := by
  dsimp [narRadPi]; infer_instance

private def narRadU (n : ℕ) (ω : Fin n → Bool) (i : Fin n) : ℝ := if ω i then 1 else -1

private noncomputable def narWitnessW (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if (⊤ : SimpleGraph (Fin n)).Adj i j then (2 * (n : ℝ))⁻¹ else 0

/-- Joint non-vacuity witness showing that all hypotheses of `nar_satisfies_isExpCorrDecay` are
jointly inhabited on a nontrivial connected graph (`⊤`) with strictly positive interaction matrix
(`W 2 0 1 ≠ 0`, `τ = 1 / 2`). -/
theorem exists_nonvacuous_nar_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (P : ∀ n, Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (P n)) (G : ∀ n, SimpleGraph (Fin n))
      (W : ∀ n, Matrix (Fin n) (Fin n) ℝ) (U ε : ∀ n, Ω n → Fin n → ℝ) (τ M : ℝ),
      τ ∈ Set.Ico (0 : ℝ) 1 ∧ (∃ n i j, W n i j ≠ 0) ∧
      (∀ n i, Measurable (fun ω ↦ U n ω i)) ∧
      (∀ n, iIndepFun (fun i ω ↦ U n ω i) (P n)) ∧
      (∀ n i, ∫ ω, U n ω i ∂(P n) = 0) ∧
      (∀ n i, Integrable (fun ω ↦ (U n ω i) ^ 4) (P n)) ∧
      (∀ n i, ∫ ω, (U n ω i) ^ 4 ∂(P n) ≤ M ^ 4) ∧
      (∀ n ω i, ε n ω i = ∑ j : Fin n, W n i j * ε n ω j + U n ω i) ∧
      (∀ n i, ∑ j : Fin n, |W n i j| ≤ τ) ∧
      (∀ n i j, ¬ (G n).Adj i j → W n i j = 0) := by
  let ε : ∀ n, (Fin n → Bool) → Fin n → ℝ :=
    fun n ω ↦ (1 - narWitnessW n)⁻¹ *ᵥ narRadU n ω
  refine ⟨fun n ↦ Fin n → Bool, fun _ ↦ inferInstance, narRadPi, fun _ ↦ inferInstance,
    fun n ↦ (⊤ : SimpleGraph (Fin n)), narWitnessW, narRadU, ε, 1 / 2, 1, ?_⟩
  have hMeasBool : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  have hRow : ∀ n i, ∑ j : Fin n, |narWitnessW n i j| ≤ 1 / 2 := by
    intro n i
    have hnPos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i)
    calc ∑ j : Fin n, |narWitnessW n i j|
        ≤ ∑ _j : Fin n, (2 * (n : ℝ))⁻¹ := Finset.sum_le_sum fun j _ ↦ by
          dsimp [narWitnessW]; split_ifs
          · rw [abs_of_pos (inv_pos.mpr (by positivity))]
          · rw [abs_zero]; positivity
      _ = (n : ℝ) * (2 * (n : ℝ))⁻¹ := by simp
      _ = 1 / 2 := by field_simp
  have hPow4 : ∀ n i, (fun ω ↦ (narRadU n ω i) ^ 4) = fun _ ↦ (1 : ℝ) :=
    fun n i ↦ funext fun ω ↦ by dsimp [narRadU]; split_ifs <;> norm_num
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨2, 0, 1, by simp [narWitnessW]⟩,
    fun n i ↦ hMeasBool.comp (measurable_pi_apply i),
    fun n ↦ (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ (b : Bool) ↦ if b then (1 : ℝ) else -1) fun _ ↦ hMeasBool, ?_,
    fun n i ↦ by rw [hPow4 n i]; exact integrable_const 1,
    fun n i ↦ by rw [hPow4 n i, integral_const]; simp, ?_, hRow,
    fun n i j hnot ↦ by dsimp [narWitnessW]; exact ite_eq_right hnot⟩
  · intro n i
    have hMap := (measurePreserving_eval (fun _ : Fin n ↦ narFairBool) i).map_eq
    have hEq : ∫ ω, narRadU n ω i ∂(narRadPi n) =
        ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂narFairBool := by
      rw [← hMap, integral_map (measurable_pi_apply i).aemeasurable hMeasBool.aestronglyMeasurable]
      rfl
    have hIntDirac : ∀ b₀ : Bool,
        Integrable (fun b : Bool ↦ if b then (1 : ℝ) else -1) (Measure.dirac b₀) :=
      fun _ ↦ integrable_dirac (by norm_num)
    rw [hEq, narFairBool, integral_add_measure, integral_smul_measure, integral_smul_measure]
    · simp only [integral_dirac, smul_eq_mul]; norm_num
    · exact (hIntDirac true).smul_measure ENNReal.coe_ne_top
    · exact (hIntDirac false).smul_measure ENNReal.coe_ne_top
  · intro n ω i
    have hUnit := isUnit_det_one_sub_of_rowAbsSum_lt_one (narWitnessW n)
      (by norm_num) (by norm_num) (hRow n)
    have hMul : (1 - narWitnessW n) *ᵥ ε n ω = narRadU n ω := by
      dsimp [ε]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec]
    have hi := congr_fun hMul i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct] at hi
    linarith

end NonVacuityWitness

end Papers.arxiv_2404_01977
