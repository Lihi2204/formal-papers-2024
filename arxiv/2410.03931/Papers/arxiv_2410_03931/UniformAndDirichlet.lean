module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, Yilun Cai, "Insights into
   Weighted Sum Sampling Approaches for Multi-Criteria Decision Making Problems",
   arXiv:2410.03931, https://arxiv.org/abs/2410.03931. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Simplicial
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Concentration
public import TauCeti.Probability.Distributions.Dirichlet.Density

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Convex.StdSimplex

/-!
# Uniform Increment Grids and Dirichlet Sampling on the Standard Simplex

This module formalizes under standard Lean axioms the uniform increment weight-generation method
and the random simplex-sampling method via the Dirichlet distribution for weighted-sum
multi-criteria decision making from Aled Williams and Yilun Cai, *Insights into Weighted Sum
Sampling Approaches for Multi-Criteria Decision Making Problems* (`arXiv:2410.03931`).

## Main declarations

- **Uniform subinterval division of `[0, 1]`**:
  - `uniformSubinterval`: the `k`-th closed subinterval `[k / d, (k + 1) / d]` at search depth `d`.
  - `uniformSubinterval_width`, `uniformSubinterval_half_width`: exact length `1 / d` and
    half-width `1 / (2 d)` for `0 < d`.
  - `uniformSubinterval_subset_Icc`, `iUnion_uniformSubinterval`: inclusion in `[0, 1]` for
    `k < d` and the exact set-theoretic union `⋃ k : Fin d, [k / d, (k + 1) / d] = [0, 1]`.
- **Bi-objective uniform increment grid (`p = 2`)**:
  - `biUniformWeight`, `biUniformWeightFinset`: the `d + 1` bi-objective weight vectors
    `(k / d, 1 - k / d)` for `k ∈ {0, ..., d}`, their endpoint values `(0, 1)` and `(1, 0)`,
    uniform `1 / d` step size, standard-simplex membership, injectivity, and cardinality `d + 1`.
- **General `p`-objective uniform increment grid, nested-loop bound, and stars-and-bars count**:
  - `intSimplexGrid`, `uniformWeightGrid`, `uniformWeightGridSet`: integer compositions of `d` into
    `p` nonnegative parts and the scaled uniform simplex weight grid `{k / d | ∑ k_i = d}`.
  - `nestedLoopCandidate`, `nestedLoopCandidateGrid`: completion of `p - 1` weights by
    `λ_p = 1 - ∑_{j < p - 1} λ_j`, simplex-validity criterion `λ_p ∈ [0, 1]`, and the nested-loop
    upper bound `#(uniformWeightGrid p d hd) ≤ (d + 1) ^ (p - 1)`.
  - `intSimplexGridEquivSym`, `card_intSimplexGrid`, `card_uniformWeightGrid`: stars-and-bars
    bijection with `Sym (Fin p) d`, exact problem count `Nat.choose (d + p - 1) (p - 1)`, factorial
    identity, strict gap `< (d + 1) ^ (p - 1)` for `3 ≤ p` and `1 ≤ d`, and strict monotonicity in
    both depth `d` and number of objectives `p`.
  - `card_uniformWeightGrid_three_two`, `uniformWeightGridSet_three_two`: complete verification of
    the `p = 3, d = 2` worked example (`6` valid weights out of `9` nested-loop candidates, and the
    `3` discarded candidates with negative third coordinate).
- **Random simplex sampling and the Dirichlet distribution**:
  - `biComplementWeight`: bi-objective linear complement `t ↦ (t, 1 - t)` mapping `[0, 1]` onto
    `Multiobjective.stdSimplexSet 2`.
  - `single_mem_stdSimplexSet`, `convexHull_range_single_eq_stdSimplexSet`: standard unit vectors
    as vertices spanning `Multiobjective.stdSimplexSet K`.
  - `multivariateBeta`, `dirichletSimplexDensity`: multivariate Beta normalizing constant
    `B(α) = (∏ Γ(α_i)) / Γ(∑ α_i)` and Dirichlet simplex density `B(α)⁻¹ ∏ x_i^{α_i - 1}`,
    bridged directly to `TauCeti.Probability.dirichletChartPDFReal` and
    `TauCeti.Probability.dirichletMeasure`.
  - `integral_dirichletChartPDFReal_eq_one`, `setIntegral_dirichletSimplexDensity_chart_eq_one`,
    `dirichletSimplexDensity_ones`, `volume_dirichletChartRegion`: chart integral normalization,
    constant density `(K - 1)!` at `α = (1, ..., 1)`, and simplex chart volume `1 / (K - 1)!`.
  - `simplexBarycenter`, `integral_eval_symmetric_dirichletMeasure`,
    `integral_norm_sub_sq_symmetric_dirichletMeasure`,
    `tendsto_integral_norm_sub_sq_symmetric_dirichlet_atTop`,
    `tendsto_symmetric_dirichletMeasure_atTop`, `tendsto_symmetric_dirichletMeasure_atBot`,
    `dirichletSimplexDensity_le_barycenter_of_one_lt`,
    `dirichletSimplexDensity_barycenter_le_of_lt_one`: symmetric concentration properties around
    the barycenter `(1 / K, ..., 1 / K)` for `α = (c, ..., c)`.

## Source correspondence

- Section 3.1 (Uniform increment and random sampling for `p = 2`, lines 289–306):
  `biUniformWeight`, `biUniformWeight_zero`, `biUniformWeight_last`, `card_biUniformWeightFinset`,
  `biComplementWeight`, `image_biComplementWeight_Icc`.
- Section 3.2 (Uniform subinterval division, lines 298, 553, 678–682):
  `uniformSubinterval`, `uniformSubinterval_width`, `uniformSubinterval_half_width`,
  `iUnion_uniformSubinterval`.
- Section 3.2 (General `p` uniform increment grid, nested-loop bound, Example 2, stars-and-bars
  formula, and Figure 3 growth, lines 548–610, 749–753):
  `intSimplexGrid`, `uniformWeightGrid`, `uniformWeightGridSet`, `nestedLoopCandidate`,
  `nestedLoopCandidate_mem_stdSimplexSet_of_mem_Icc`, `card_uniformWeightGrid_le_pow`,
  `intSimplexGridEquivSym`, `card_uniformWeightGrid`, `choose_uniformWeightGrid_mul_factorial`,
  `card_uniformWeightGrid_lt_pow`, `strictMono_choose_depth`, `strictMono_choose_objectives`,
  `card_uniformWeightGrid_three_two`, `uniformWeightGridSet_three_two`.
- Section 3.2 (Dirichlet distribution on the unit simplex, Figure 4, and Figure 5 concentration
  regimes, lines 614–666):
  `convexHull_range_single_eq_stdSimplexSet`, `multivariateBeta`, `dirichletSimplexDensity`,
  `dirichletSimplexDensity_dirichletChart_eq_dirichletChartPDFReal`,
  `dirichletMeasure_eq_map_chart_withDensity_dirichletSimplexDensity`,
  `integral_dirichletChartPDFReal_eq_one`, `dirichletSimplexDensity_ones`,
  `integral_eval_symmetric_dirichletMeasure`, `integral_norm_sub_sq_symmetric_dirichletMeasure`,
  `dirichletSimplexDensity_le_barycenter_of_one_lt`,
  `dirichletSimplexDensity_barycenter_le_of_lt_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_03931

open MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### Uniform subinterval partition of `[0, 1]` -/

/-- The `k`-th closed uniform subinterval `[k / d, (k + 1) / d]` when dividing `[0, 1]` into `d`
equal parts. -/
noncomputable def uniformSubinterval (d k : ℕ) : Set ℝ :=
  Set.Icc ((k : ℝ) / d) (((k + 1 : ℕ) : ℝ) / d)

/-- Definitional unfolding of `uniformSubinterval`. -/
theorem uniformSubinterval_def (d k : ℕ) :
    uniformSubinterval d k = Set.Icc ((k : ℝ) / d) (((k + 1 : ℕ) : ℝ) / d) := by
  rfl

/-- Membership characterization for `uniformSubinterval`. -/
@[simp, grind =]
theorem mem_uniformSubinterval_iff {d k : ℕ} {x : ℝ} :
    x ∈ uniformSubinterval d k ↔ (k : ℝ) / d ≤ x ∧ x ≤ ((k + 1 : ℕ) : ℝ) / d := by
  exact Set.mem_Icc

/-- The initial subinterval `uniformSubinterval d 0` is `[0, 1 / d]`. -/
theorem uniformSubinterval_zero (d : ℕ) :
    uniformSubinterval d 0 = Set.Icc 0 (1 / (d : ℝ)) := by
  simp [uniformSubinterval_def]

/-- For positive depth `d`, the final subinterval `uniformSubinterval d (d - 1)` has right endpoint
`1`. -/
theorem uniformSubinterval_pred {d : ℕ} (hd : 0 < d) :
    uniformSubinterval d (d - 1) = Set.Icc (((d - 1 : ℕ) : ℝ) / d) 1 := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [uniformSubinterval_def, Nat.sub_add_cancel hd, div_self hd_ne]

/-- Every uniform subinterval at positive depth `d` has exact length `1 / d`. -/
theorem uniformSubinterval_width {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) / d - (k : ℝ) / d = 1 / (d : ℝ) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp
  ring

/-- Every uniform subinterval at positive depth `d` has half-width `1 / (2 * d)`. -/
theorem uniformSubinterval_half_width {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (((k + 1 : ℕ) : ℝ) / d - (k : ℝ) / d) / 2 = 1 / (2 * (d : ℝ)) := by
  rw [uniformSubinterval_width hd, div_div, mul_comm]

/-- Left endpoint membership in `uniformSubinterval d k`. -/
theorem left_mem_uniformSubinterval (d k : ℕ) :
    (k : ℝ) / d ∈ uniformSubinterval d k := by
  exact ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg d)⟩

/-- Right endpoint membership in `uniformSubinterval d k`. -/
theorem right_mem_uniformSubinterval (d k : ℕ) :
    ((k + 1 : ℕ) : ℝ) / d ∈ uniformSubinterval d k := by
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg d), le_rfl⟩

/-- Every uniform subinterval `uniformSubinterval d k` is nonempty. -/
theorem uniformSubinterval_nonempty (d k : ℕ) :
    (uniformSubinterval d k).Nonempty := by
  exact ⟨(k : ℝ) / d, left_mem_uniformSubinterval d k⟩

/-- Adjacent subintervals `k` and `k + 1` at positive depth `d` intersect strictly at their shared
boundary point `(k + 1) / d`. -/
theorem uniformSubinterval_inter_succ {d : ℕ} (hd : 0 < d) (k : ℕ) :
    uniformSubinterval d k ∩ uniformSubinterval d (k + 1) = {((k + 1 : ℕ) : ℝ) / d} := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  ext x
  simp only [Set.mem_inter_iff, mem_uniformSubinterval_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨-, hx_hi⟩, ⟨hx_lo, -⟩⟩
    exact le_antisymm hx_hi hx_lo
  · rintro rfl
    exact ⟨⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hd_pos.le, le_rfl⟩,
      ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1)) hd_pos.le⟩⟩

/-- For every index `k < d`, the `k`-th uniform subinterval is contained in `[0, 1]`. -/
theorem uniformSubinterval_subset_Icc {d k : ℕ} (hk : k < d) :
    uniformSubinterval d k ⊆ Set.Icc 0 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  rintro x ⟨hx_lo, hx_hi⟩
  refine ⟨(div_nonneg (Nat.cast_nonneg k) hd_pos.le).trans hx_lo, hx_hi.trans ?_⟩
  exact (div_le_one hd_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk)

/-- For positive depth `d`, the set-theoretic union of the `d` uniform subintervals
`[k / d, (k + 1) / d]` for `k ∈ {0, ..., d - 1}` is `[0, 1]`. -/
theorem iUnion_uniformSubinterval {d : ℕ} (hd : 0 < d) :
    (⋃ k : Fin d, uniformSubinterval d k) = Set.Icc (0 : ℝ) 1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun k ↦ uniformSubinterval_subset_Icc k.isLt) ?_
  rintro x ⟨hx0, hx1⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · refine Set.mem_iUnion.mpr ⟨⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, ?_⟩
    simp only [mem_uniformSubinterval_iff]
    rw [show d - 1 + 1 = d by omega, div_self hd_pos.ne']
    exact ⟨(div_le_one hd_pos).mpr (by exact_mod_cast Nat.sub_le d 1), le_rfl⟩
  · have hxd_nonneg : 0 ≤ x * d := mul_nonneg hx0 hd_pos.le
    have hxd_lt : x * d < d := by simpa using mul_lt_mul_of_pos_right hlt hd_pos
    have hfloor_lt : ⌊x * d⌋₊ < d := (Nat.floor_lt hxd_nonneg).mpr hxd_lt
    refine Set.mem_iUnion.mpr ⟨⟨⌊x * d⌋₊, hfloor_lt⟩, ?_⟩
    simp only [mem_uniformSubinterval_iff]
    exact ⟨(div_le_iff₀ hd_pos).mpr (Nat.floor_le hxd_nonneg),
      (le_div_iff₀ hd_pos).mpr (by push_cast; exact (Nat.lt_floor_add_one (x * d)).le)⟩

/-! ### Bi-objective uniform increment grid (`p = 2`) -/

/-- The `k`-th bi-objective uniform increment weight vector `(k / d, 1 - k / d)` for
`k : Fin (d + 1)`. -/
noncomputable def biUniformWeight (d : ℕ) (k : Fin (d + 1)) : Fin 2 → ℝ :=
  ![(k : ℝ) / d, 1 - (k : ℝ) / d]

/-- Definitional unfolding of `biUniformWeight`. -/
theorem biUniformWeight_def (d : ℕ) (k : Fin (d + 1)) :
    biUniformWeight d k = ![(k : ℝ) / d, 1 - (k : ℝ) / d] := by
  rfl

/-- First coordinate of `biUniformWeight d k`. -/
@[simp, grind =]
theorem biUniformWeight_zero_coord (d : ℕ) (k : Fin (d + 1)) :
    biUniformWeight d k 0 = (k : ℝ) / d := by
  rfl

/-- Second coordinate of `biUniformWeight d k`. -/
@[simp, grind =]
theorem biUniformWeight_one_coord (d : ℕ) (k : Fin (d + 1)) :
    biUniformWeight d k 1 = 1 - (k : ℝ) / d := by
  rfl

/-- At `k = 0`, `biUniformWeight d 0` is `(0, 1)`. -/
@[simp]
theorem biUniformWeight_zero (d : ℕ) :
    biUniformWeight d 0 = ![0, 1] := by
  ext i
  fin_cases i <;> simp

/-- For positive depth `d`, at `k = Fin.last d`, `biUniformWeight d (Fin.last d)` is `(1, 0)`. -/
theorem biUniformWeight_last {d : ℕ} (hd : 0 < d) :
    biUniformWeight d (Fin.last d) = ![1, 0] := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext i
  fin_cases i <;> simp [Fin.last, div_self hd_ne]

/-- Consecutive bi-objective uniform weights advance the first coordinate by `1 / d`. -/
theorem biUniformWeight_succ_sub_zero_coord {d : ℕ} (hd : 0 < d) (k : Fin d) :
    biUniformWeight d k.succ 0 - biUniformWeight d k.castSucc 0 = 1 / (d : ℝ) := by
  simp only [biUniformWeight_zero_coord, Fin.val_succ, Fin.val_castSucc]
  exact uniformSubinterval_width hd k

/-- Consecutive bi-objective uniform weights decrease the second coordinate by `1 / d`. -/
theorem biUniformWeight_succ_sub_one_coord {d : ℕ} (hd : 0 < d) (k : Fin d) :
    biUniformWeight d k.succ 1 - biUniformWeight d k.castSucc 1 = -(1 / (d : ℝ)) := by
  have h := biUniformWeight_succ_sub_zero_coord hd k
  simp only [biUniformWeight_zero_coord, biUniformWeight_one_coord] at h ⊢
  linarith

/-- For positive depth `d`, every `biUniformWeight d k` belongs to the standard `1`-simplex
`Multiobjective.stdSimplexSet 2`. -/
theorem biUniformWeight_mem_stdSimplexSet {d : ℕ} (hd : 0 < d) (k : Fin (d + 1)) :
    biUniformWeight d k ∈ Multiobjective.stdSimplexSet 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Multiobjective.mem_stdSimplexSet_iff, Fin.sum_univ_two]
  refine ⟨fun i ↦ ?_, by simp⟩
  fin_cases i
  · exact div_nonneg (Nat.cast_nonneg k) hd_pos.le
  · simp only [Fin.mk_one, biUniformWeight_one_coord, sub_nonneg]
    exact (div_le_one hd_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ k.isLt)

/-- For positive depth `d`, `biUniformWeight d` is injective on `Fin (d + 1)`. -/
theorem biUniformWeight_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (biUniformWeight d) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  intro k₁ k₂ h
  have h0 : ((k₁ : ℕ) : ℝ) / d = ((k₂ : ℕ) : ℝ) / d := by
    simpa using congrFun h 0
  exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hd_ne).mp h0))

/-- The finite set of `d + 1` bi-objective uniform increment weight vectors at positive depth
`d`. -/
noncomputable def biUniformWeightFinset (d : ℕ) (hd : 0 < d) : Finset (Fin 2 → ℝ) :=
  Finset.univ.map ⟨biUniformWeight d, biUniformWeight_injective hd⟩

/-- Membership in `biUniformWeightFinset d hd` is membership in `Set.range (biUniformWeight d)`. -/
@[simp, grind =]
theorem mem_biUniformWeightFinset_iff {d : ℕ} (hd : 0 < d) {w : Fin 2 → ℝ} :
    w ∈ biUniformWeightFinset d hd ↔ w ∈ Set.range (biUniformWeight d) := by
  simp [biUniformWeightFinset]

/-- Coercing `biUniformWeightFinset d hd` to `Set (Fin 2 → ℝ)` yields the range of
`biUniformWeight d`. -/
@[simp]
theorem coe_biUniformWeightFinset {d : ℕ} (hd : 0 < d) :
    (biUniformWeightFinset d hd : Set (Fin 2 → ℝ)) = Set.range (biUniformWeight d) := by
  ext w
  simp

/-- The bi-objective uniform increment approach produces `d + 1` distinct weight vectors. -/
@[simp]
theorem card_biUniformWeightFinset {d : ℕ} (hd : 0 < d) :
    (biUniformWeightFinset d hd).card = d + 1 := by
  simp [biUniformWeightFinset]

/-! ### General `p`-objective uniform grid, nested-loop bound, and stars-and-bars formula -/

/-- The finite set of `p`-tuples of nonnegative integers summing to `d`, parameterizing uniform
simplex grid points of depth `d` for `p` objectives. -/
def intSimplexGrid (p d : ℕ) : Finset (Fin p → ℕ) :=
  (Fintype.piFinset fun _ : Fin p ↦ Finset.range (d + 1)).filter fun k ↦ ∑ i, k i = d

/-- Definitional unfolding of `intSimplexGrid`. -/
theorem intSimplexGrid_def (p d : ℕ) :
    intSimplexGrid p d =
      (Fintype.piFinset fun _ : Fin p ↦ Finset.range (d + 1)).filter fun k ↦ ∑ i, k i = d := by
  rfl

/-- A tuple `k : Fin p → ℕ` belongs to `intSimplexGrid p d` if and only if `∑ i, k i = d`. -/
@[simp, grind =]
theorem mem_intSimplexGrid_iff {p d : ℕ} {k : Fin p → ℕ} :
    k ∈ intSimplexGrid p d ↔ ∑ i, k i = d := by
  simp only [intSimplexGrid_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hsum i
  exact hsum ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)

/-- Every coordinate of `k ∈ intSimplexGrid p d` is at most `d`. -/
theorem apply_le_of_mem_intSimplexGrid {p d : ℕ} {k : Fin p → ℕ}
    (hk : k ∈ intSimplexGrid p d) (i : Fin p) : k i ≤ d := by
  exact mem_intSimplexGrid_iff.mp hk ▸
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j)) (Finset.mem_univ i)

/-- For positive depth `d`, scaling integer tuples `k : Fin p → ℕ` by `1 / d` is injective. -/
theorem scaleByDepth_injective {p d : ℕ} (hd : 0 < d) :
    Function.Injective (fun (k : Fin p → ℕ) (i : Fin p) ↦ (k i : ℝ) / d) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  intro k₁ k₂ h
  ext i
  have hi : (k₁ i : ℝ) / d = (k₂ i : ℝ) / d := congrFun h i
  exact Nat.cast_injective ((div_left_inj₀ hd_ne).mp hi)

/-- The finite set of valid `p`-objective uniform increment weight vectors at positive depth `d`,
obtained by scaling `intSimplexGrid p d` by `1 / d`. -/
noncomputable def uniformWeightGrid (p d : ℕ) (hd : 0 < d) : Finset (Fin p → ℝ) :=
  (intSimplexGrid p d).map ⟨fun k i ↦ (k i : ℝ) / d, scaleByDepth_injective hd⟩

/-- Definitional unfolding of `uniformWeightGrid`. -/
theorem uniformWeightGrid_def (p d : ℕ) (hd : 0 < d) :
    uniformWeightGrid p d hd =
      (intSimplexGrid p d).map ⟨fun k i ↦ (k i : ℝ) / d, scaleByDepth_injective hd⟩ := by
  rfl

/-- Membership characterization for `uniformWeightGrid`. -/
@[simp, grind =]
theorem mem_uniformWeightGrid_iff {p d : ℕ} (hd : 0 < d) {w : Fin p → ℝ} :
    w ∈ uniformWeightGrid p d hd ↔
      ∃ k : Fin p → ℕ, (∑ i, k i = d) ∧ (fun i ↦ (k i : ℝ) / d) = w := by
  simp [uniformWeightGrid_def]

/-- The set of `p`-objective uniform increment weight vectors at depth `d`: standard simplex
vectors whose coordinates all belong to `{0, 1 / d, ..., 1}`. -/
def uniformWeightGridSet (p d : ℕ) : Set (Fin p → ℝ) :=
  {w ∈ Multiobjective.stdSimplexSet p | ∀ i, ∃ k ≤ d, w i = (k : ℝ) / d}

/-- Definitional unfolding of `uniformWeightGridSet`. -/
theorem uniformWeightGridSet_def (p d : ℕ) :
    uniformWeightGridSet p d =
      {w ∈ Multiobjective.stdSimplexSet p | ∀ i, ∃ k ≤ d, w i = (k : ℝ) / d} := by
  rfl

/-- Membership characterization for `uniformWeightGridSet`. -/
@[simp, grind =]
theorem mem_uniformWeightGridSet_iff {p d : ℕ} {w : Fin p → ℝ} :
    w ∈ uniformWeightGridSet p d ↔
      w ∈ Multiobjective.stdSimplexSet p ∧ ∀ i, ∃ k ≤ d, w i = (k : ℝ) / d := by
  rfl

/-- Every uniform weight grid set is contained in `Multiobjective.stdSimplexSet p`. -/
theorem uniformWeightGridSet_subset_stdSimplexSet (p d : ℕ) :
    uniformWeightGridSet p d ⊆ Multiobjective.stdSimplexSet p := by
  exact fun _ hw ↦ hw.1

/-- Equivalent characterization of `uniformWeightGridSet`: coordinates in `{0, 1 / d, ..., 1}`
summing to `1` (nonnegativity is automatic). -/
theorem mem_uniformWeightGridSet_iff_sum {p d : ℕ} {w : Fin p → ℝ} :
    w ∈ uniformWeightGridSet p d ↔ (∀ i, ∃ k ≤ d, w i = (k : ℝ) / d) ∧ ∑ i, w i = 1 := by
  rw [mem_uniformWeightGridSet_iff, Multiobjective.mem_stdSimplexSet_iff]
  constructor
  · rintro ⟨⟨-, hsum⟩, hk⟩
    exact ⟨hk, hsum⟩
  · rintro ⟨hk, hsum⟩
    refine ⟨⟨fun i ↦ ?_, hsum⟩, hk⟩
    obtain ⟨k, -, hwi⟩ := hk i
    rw [hwi]
    exact div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg d)

/-- For positive depth `d`, the coercion of `uniformWeightGrid p d hd` to `Set (Fin p → ℝ)`
coincides with `uniformWeightGridSet p d`. -/
@[simp]
theorem coe_uniformWeightGrid {p d : ℕ} (hd : 0 < d) :
    (uniformWeightGrid p d hd : Set (Fin p → ℝ)) = uniformWeightGridSet p d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext w
  simp only [Finset.mem_coe, mem_uniformWeightGrid_iff, mem_uniformWeightGridSet_iff_sum]
  constructor
  · rintro ⟨k, hk_sum, rfl⟩
    refine ⟨fun i ↦ ⟨k i, apply_le_of_mem_intSimplexGrid (mem_intSimplexGrid_iff.mpr hk_sum) i,
      rfl⟩, ?_⟩
    rw [← Finset.sum_div, ← Nat.cast_sum, hk_sum, div_self hd_ne]
  · rintro ⟨hk, hsum⟩
    choose k hk_le hkw using hk
    refine ⟨k, ?_, funext fun i ↦ (hkw i).symm⟩
    have hsum' : (∑ i, (k i : ℝ)) / d = 1 := by
      rw [Finset.sum_div]
      simpa [← hkw] using hsum
    have hcast : ((∑ i, k i : ℕ) : ℝ) = (d : ℝ) := by
      rw [Nat.cast_sum]
      exact (div_eq_one_iff_eq hd_ne).mp hsum'
    exact Nat.cast_injective hcast

/-- Every element of `uniformWeightGrid p d hd` belongs to `Multiobjective.stdSimplexSet p`. -/
theorem mem_stdSimplexSet_of_mem_uniformWeightGrid {p d : ℕ} (hd : 0 < d) {w : Fin p → ℝ}
    (hw : w ∈ uniformWeightGrid p d hd) : w ∈ Multiobjective.stdSimplexSet p := by
  exact uniformWeightGridSet_subset_stdSimplexSet p d (coe_uniformWeightGrid hd ▸ hw)

/-- At `p = 2` and positive depth `d`, `uniformWeightGridSet 2 d` coincides with the range of
`biUniformWeight d`. -/
theorem uniformWeightGridSet_two_eq_range {d : ℕ} (hd : 0 < d) :
    uniformWeightGridSet 2 d = Set.range (biUniformWeight d) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext w
  constructor
  · intro hw
    obtain ⟨⟨-, hsum⟩, hk⟩ := mem_uniformWeightGridSet_iff.mp hw
    obtain ⟨k₀, hk₀, hw0⟩ := hk 0
    rw [Fin.sum_univ_two] at hsum
    refine ⟨⟨k₀, Nat.lt_succ_of_le hk₀⟩, ?_⟩
    ext i
    fin_cases i
    · simpa using hw0.symm
    · simp only [Fin.mk_one, biUniformWeight_one_coord]
      linarith
  · rintro ⟨k, rfl⟩
    refine ⟨biUniformWeight_mem_stdSimplexSet hd k, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨k.1, Nat.le_of_lt_succ k.isLt, rfl⟩
    · refine ⟨d - k.1, Nat.sub_le d k.1, ?_⟩
      simp only [Fin.mk_one, biUniformWeight_one_coord, Nat.cast_sub (Nat.le_of_lt_succ k.isLt)]
      field_simp

/-- At `p = 2` and positive depth `d`, `uniformWeightGrid 2 d hd` coincides with
`biUniformWeightFinset d hd`. -/
theorem uniformWeightGrid_two_eq {d : ℕ} (hd : 0 < d) :
    uniformWeightGrid 2 d hd = biUniformWeightFinset d hd := by
  rw [← Finset.coe_inj, coe_uniformWeightGrid hd, coe_biUniformWeightFinset hd,
    uniformWeightGridSet_two_eq_range hd]

/-- Nested-loop completion appending the complementary final weight `1 - ∑ j, wInit j` to an
initial tuple `wInit : Fin m → ℝ` of `m` weights. -/
def nestedLoopCandidate {m : ℕ} (wInit : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc wInit (1 - ∑ j, wInit j)

/-- Definitional unfolding of `nestedLoopCandidate`. -/
theorem nestedLoopCandidate_def {m : ℕ} (wInit : Fin m → ℝ) :
    nestedLoopCandidate wInit = Fin.snoc wInit (1 - ∑ j, wInit j) := by
  rfl

/-- Evaluation of `nestedLoopCandidate` on one of the first `m` coordinates. -/
@[simp, grind =]
theorem nestedLoopCandidate_castSucc {m : ℕ} (wInit : Fin m → ℝ) (j : Fin m) :
    nestedLoopCandidate wInit j.castSucc = wInit j := by
  exact Fin.snoc_castSucc _ _ _

/-- Evaluation of `nestedLoopCandidate` at the final coordinate `Fin.last m`. -/
@[simp, grind =]
theorem nestedLoopCandidate_last {m : ℕ} (wInit : Fin m → ℝ) :
    nestedLoopCandidate wInit (Fin.last m) = 1 - ∑ j, wInit j := by
  exact Fin.snoc_last _ _

/-- Every `nestedLoopCandidate` has coordinate sum equal to `1`. -/
@[simp]
theorem sum_nestedLoopCandidate {m : ℕ} (wInit : Fin m → ℝ) :
    ∑ i : Fin (m + 1), nestedLoopCandidate wInit i = 1 := by
  rw [Fin.sum_univ_castSucc]
  simp

/-- Any vector `w : Fin (m + 1) → ℝ` whose coordinates sum to `1` is recovered from its first `m`
coordinates by `nestedLoopCandidate (Fin.init w)`. -/
theorem eq_nestedLoopCandidate_init {m : ℕ} {w : Fin (m + 1) → ℝ} (hsum : ∑ i, w i = 1) :
    w = nestedLoopCandidate (Fin.init w) := by
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : w (Fin.last m) = 1 - ∑ j : Fin m, Fin.init w j := by
    simp only [Fin.init]
    linarith
  rw [nestedLoopCandidate_def, ← hlast, Fin.snoc_init_self]

/-- `nestedLoopCandidate wInit` belongs to `Multiobjective.stdSimplexSet (m + 1)` if and only if
every coordinate of `wInit` is nonnegative and `∑ j, wInit j ≤ 1`. -/
theorem nestedLoopCandidate_mem_stdSimplexSet_iff {m : ℕ} {wInit : Fin m → ℝ} :
    nestedLoopCandidate wInit ∈ Multiobjective.stdSimplexSet (m + 1) ↔
      (∀ j, 0 ≤ wInit j) ∧ ∑ j, wInit j ≤ 1 := by
  rw [Multiobjective.mem_stdSimplexSet_iff, sum_nestedLoopCandidate]
  simp only [and_true]
  constructor
  · intro h
    refine ⟨fun j ↦ by simpa using h j.castSucc, ?_⟩
    have hlast := h (Fin.last m)
    simp only [nestedLoopCandidate_last, sub_nonneg] at hlast
    exact hlast
  · rintro ⟨hnonneg, hle⟩ i
    refine Fin.lastCases ?_ ?_ i
    · simpa using sub_nonneg.mpr hle
    · intro j
      simpa using hnonneg j

/-- When all initial coordinates `wInit j` lie in `[0, 1]`, `nestedLoopCandidate wInit` is a valid
simplex weight if and only if its computed final coordinate lies in `[0, 1]`. -/
theorem nestedLoopCandidate_mem_stdSimplexSet_of_mem_Icc {m : ℕ} {wInit : Fin m → ℝ}
    (hw : ∀ j, wInit j ∈ Set.Icc 0 1) :
    nestedLoopCandidate wInit ∈ Multiobjective.stdSimplexSet (m + 1) ↔
      nestedLoopCandidate wInit (Fin.last m) ∈ Set.Icc 0 1 := by
  rw [nestedLoopCandidate_mem_stdSimplexSet_iff, nestedLoopCandidate_last, Set.mem_Icc]
  have hnonneg : ∀ j, 0 ≤ wInit j := fun j ↦ (hw j).1
  have hsum_nonneg : 0 ≤ ∑ j, wInit j := Finset.sum_nonneg fun j _ ↦ hnonneg j
  constructor
  · rintro ⟨-, hle⟩
    exact ⟨sub_nonneg.mpr hle, by linarith⟩
  · rintro ⟨hle, -⟩
    exact ⟨hnonneg, sub_nonneg.mp hle⟩

private lemma nestedLoopScale_injective {m d : ℕ} (hd : 0 < d) :
    Function.Injective
      (fun (k : Fin m → ℕ) ↦ nestedLoopCandidate (fun j ↦ (k j : ℝ) / d)) := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  intro k₁ k₂ h
  ext j
  have hj : (k₁ j : ℝ) / d = (k₂ j : ℝ) / d := by
    simpa using congrFun h j.castSucc
  exact Nat.cast_injective ((div_left_inj₀ hd_ne).mp hj)

/-- The finite set of all `(d + 1) ^ m` nested-loop candidate vectors generated by iterating `m`
weights independently over `{0, 1 / d, ..., 1}` and setting the `(m + 1)`-st weight to one minus
their sum. -/
noncomputable def nestedLoopCandidateGrid (m d : ℕ) (hd : 0 < d) : Finset (Fin (m + 1) → ℝ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (d + 1)).map
    ⟨fun k ↦ nestedLoopCandidate (fun j ↦ (k j : ℝ) / d), nestedLoopScale_injective hd⟩

/-- The nested loop over `m` coordinates at depth `d` produces `(d + 1) ^ m` candidate tuples prior
to discarding invalid final coordinates. -/
@[simp]
theorem card_nestedLoopCandidateGrid (m d : ℕ) (hd : 0 < d) :
    (nestedLoopCandidateGrid m d hd).card = (d + 1) ^ m := by
  simp [nestedLoopCandidateGrid]

/-- Every valid `(m + 1)`-objective uniform weight belongs to `nestedLoopCandidateGrid m d hd`,
and a candidate in `nestedLoopCandidateGrid m d hd` belongs to `uniformWeightGrid (m + 1) d hd`
if and only if its final coordinate lies in `[0, 1]`. -/
theorem mem_uniformWeightGrid_succ_iff_nestedLoop {m d : ℕ} (hd : 0 < d)
    {w : Fin (m + 1) → ℝ} :
    w ∈ uniformWeightGrid (m + 1) d hd ↔
      w ∈ nestedLoopCandidateGrid m d hd ∧ w (Fin.last m) ∈ Set.Icc 0 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [← Finset.mem_coe, coe_uniformWeightGrid hd, mem_uniformWeightGridSet_iff]
  simp only [nestedLoopCandidateGrid, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Function.Embedding.coeFn_mk, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hw_simp, hk⟩
    choose k hk_le hkw using hk
    refine ⟨⟨fun j ↦ k j.castSucc, fun j ↦ hk_le j.castSucc, ?_⟩, ?_⟩
    · conv_rhs => rw [eq_nestedLoopCandidate_init hw_simp.2]
      congr 1
      ext j
      exact (hkw j.castSucc).symm
    · exact ⟨hw_simp.1 (Fin.last m),
        hw_simp.2 ▸ Finset.single_le_sum (fun i _ ↦ hw_simp.1 i) (Finset.mem_univ _)⟩
  · rintro ⟨⟨kInit, hkInit, rfl⟩, hlast⟩
    have hw_init : ∀ j : Fin m, (kInit j : ℝ) / d ∈ Set.Icc 0 1 := fun j ↦
      ⟨div_nonneg (Nat.cast_nonneg _) hd_pos.le,
        (div_le_one hd_pos).mpr (by exact_mod_cast hkInit j)⟩
    have hw_simp :
        nestedLoopCandidate (fun j ↦ (kInit j : ℝ) / d) ∈
          Multiobjective.stdSimplexSet (m + 1) :=
      (nestedLoopCandidate_mem_stdSimplexSet_of_mem_Icc hw_init).mpr hlast
    refine ⟨hw_simp, fun i ↦ Fin.lastCases ?_ ?_ i⟩
    · have hsum_le : ∑ j : Fin m, kInit j ≤ d := by
        have hle1 : (∑ j : Fin m, (kInit j : ℝ)) / d ≤ 1 := by
          rw [Finset.sum_div]
          exact (nestedLoopCandidate_mem_stdSimplexSet_iff.mp hw_simp).2
        have hcast : ((∑ j : Fin m, kInit j : ℕ) : ℝ) ≤ d := by
          rw [Nat.cast_sum]
          exact (div_le_one hd_pos).mp hle1
        exact_mod_cast hcast
      refine ⟨d - ∑ j : Fin m, kInit j, Nat.sub_le _ _, ?_⟩
      rw [nestedLoopCandidate_last, Nat.cast_sub hsum_le, Nat.cast_sum, ← Finset.sum_div]
      field_simp
    · intro j
      exact ⟨kInit j, hkInit j, nestedLoopCandidate_castSucc _ j⟩

/-- The valid uniform weight grid `uniformWeightGrid (m + 1) d hd` is a subset of the nested-loop
candidate grid `nestedLoopCandidateGrid m d hd`. -/
theorem uniformWeightGrid_succ_subset_nestedLoopCandidateGrid {m d : ℕ} (hd : 0 < d) :
    uniformWeightGrid (m + 1) d hd ⊆ nestedLoopCandidateGrid m d hd := by
  exact fun _ hw ↦ ((mem_uniformWeightGrid_succ_iff_nestedLoop hd).mp hw).1

/-- For `1 ≤ p`, the cardinality of `intSimplexGrid p d` is at most `(d + 1) ^ (p - 1)`. -/
theorem card_intSimplexGrid_le {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    (intSimplexGrid p d).card ≤ (d + 1) ^ (p - 1) := by
  let proj : {k : Fin p → ℕ // k ∈ intSimplexGrid p d} → (Fin (p - 1) → Fin (d + 1)) :=
    fun k j ↦ ⟨k.1 ⟨j.1, by omega⟩,
      Nat.lt_succ_of_le (apply_le_of_mem_intSimplexGrid k.2 ⟨j.1, by omega⟩)⟩
  have hproj_inj : Function.Injective proj := by
    intro k₁ k₂ h
    apply Subtype.ext
    ext i
    by_cases hi : i.1 < p - 1
    · have hj := congrFun h ⟨i.1, hi⟩
      simpa [proj] using congrArg Fin.val hj
    · let ilast : Fin p := ⟨p - 1, by omega⟩
      have hi_eq : i = ilast := Fin.ext (by dsimp [ilast]; omega)
      rw [hi_eq]
      have hsum₁ : (∑ j ∈ Finset.univ.erase ilast, k₁.1 j) + k₁.1 ilast = d := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ ilast)]
        exact mem_intSimplexGrid_iff.mp k₁.2
      have hsum₂ : (∑ j ∈ Finset.univ.erase ilast, k₂.1 j) + k₂.1 ilast = d := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_univ ilast)]
        exact mem_intSimplexGrid_iff.mp k₂.2
      have herase :
          ∑ j ∈ Finset.univ.erase ilast, k₁.1 j = ∑ j ∈ Finset.univ.erase ilast, k₂.1 j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ne : j.1 ≠ p - 1 := fun heq ↦
          (Finset.mem_erase.mp hj).1 (Fin.ext heq)
        have hj_lt : j.1 < p - 1 := by omega
        simpa [proj] using congrArg Fin.val (congrFun h ⟨j.1, hj_lt⟩)
      omega
  calc
    (intSimplexGrid p d).card = Fintype.card {k : Fin p → ℕ // k ∈ intSimplexGrid p d} :=
      (Fintype.card_coe _).symm
    _ ≤ Fintype.card (Fin (p - 1) → Fin (d + 1)) := Fintype.card_le_of_injective proj hproj_inj
    _ = (d + 1) ^ (p - 1) := by simp

/-- Nested-loop upper bound: for `1 ≤ p` and positive depth `d`, the uniform increment approach
solves at most `(d + 1) ^ (p - 1)` subproblems. -/
theorem card_uniformWeightGrid_le_pow {p d : ℕ} (hp : 1 ≤ p) (hd : 0 < d) :
    (uniformWeightGrid p d hd).card ≤ (d + 1) ^ (p - 1) := by
  rw [uniformWeightGrid_def, Finset.card_map]
  exact card_intSimplexGrid_le hp d

private lemma sum_multiset_count_fin {p : ℕ} (m : Multiset (Fin p)) :
    (∑ i : Fin p, Multiset.count i m) = Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp [Multiset.count_cons, Finset.sum_add_distrib, ih]

/-- Stars-and-bars bijection between `p`-part nonnegative integer compositions of `d` and degree-`d`
multisets `Sym (Fin p) d`. -/
def intSimplexGridEquivSym (p d : ℕ) : {k : Fin p → ℕ // ∑ i, k i = d} ≃ Sym (Fin p) d where
  toFun k := ⟨∑ i : Fin p, Multiset.replicate (k.1 i) i, by
    simp [Multiset.card_sum, k.2]⟩
  invFun s := ⟨fun i ↦ Multiset.count i s.1, by
    rw [sum_multiset_count_fin, s.2]⟩
  left_inv k := by
    apply Subtype.ext
    ext i
    simp [Multiset.count_sum', Multiset.count_replicate]
  right_inv s := by
    apply Sym.ext
    ext i
    simp [Multiset.count_sum', Multiset.count_replicate]

/-- Stars-and-bars count for `intSimplexGrid`: for `1 ≤ p`, the number of nonnegative integer
solutions to `k_1 + ⋯ + k_p = d` is `Nat.choose (d + p - 1) (p - 1)`. -/
theorem card_intSimplexGrid {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    (intSimplexGrid p d).card = Nat.choose (d + p - 1) (p - 1) := by
  have hequiv : {k : Fin p → ℕ // k ∈ intSimplexGrid p d} ≃ Sym (Fin p) d :=
    (Equiv.subtypeEquivRight fun _ ↦ mem_intSimplexGrid_iff).trans (intSimplexGridEquivSym p d)
  calc
    (intSimplexGrid p d).card = Fintype.card {k : Fin p → ℕ // k ∈ intSimplexGrid p d} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (Sym (Fin p) d) := Fintype.card_congr hequiv
    _ = Nat.choose (p + d - 1) d := by
      simpa using Sym.card_sym_eq_choose (α := Fin p) d
    _ = Nat.choose (d + (p - 1)) d := by
      congr 1
      omega
    _ = Nat.choose (d + (p - 1)) (p - 1) := Nat.choose_symm_add
    _ = Nat.choose (d + p - 1) (p - 1) := by
      congr 1
      omega

/-- Exact stars-and-bars formula for the number of valid `p`-objective uniform increment weights at
positive depth `d`: `#(uniformWeightGrid p d hd) = Nat.choose (d + p - 1) (p - 1)`. -/
theorem card_uniformWeightGrid {p d : ℕ} (hp : 1 ≤ p) (hd : 0 < d) :
    (uniformWeightGrid p d hd).card = Nat.choose (d + p - 1) (p - 1) := by
  rw [uniformWeightGrid_def, Finset.card_map, card_intSimplexGrid hp d]

/-- Factorial identity `(d + p - 1).choose (p - 1) * ((p - 1)! * d!) = (d + p - 1)!` for `1 ≤ p`. -/
theorem choose_uniformWeightGrid_mul_factorial {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    Nat.choose (d + p - 1) (p - 1) * ((p - 1).factorial * d.factorial) =
      (d + p - 1).factorial := by
  have hle : p - 1 ≤ d + p - 1 := by omega
  have hsub : d + p - 1 - (p - 1) = d := by omega
  calc
    Nat.choose (d + p - 1) (p - 1) * ((p - 1).factorial * d.factorial) =
        Nat.choose (d + p - 1) (p - 1) * (p - 1).factorial *
          (d + p - 1 - (p - 1)).factorial := by
      rw [hsub, mul_assoc]
    _ = (d + p - 1).factorial := Nat.choose_mul_factorial_mul_factorial hle

/-- Real factorial quotient formula `((d + p - 1)!) / ((p - 1)! * d!)` for the number of valid
uniform increment weight vectors (`1 ≤ p`, `0 < d`). -/
theorem card_uniformWeightGrid_cast_eq_div_factorial {p d : ℕ} (hp : 1 ≤ p) (hd : 0 < d) :
    ((uniformWeightGrid p d hd).card : ℝ) =
      ((d + p - 1).factorial : ℝ) / (((p - 1).factorial : ℝ) * (d.factorial : ℝ)) := by
  have hdenom : (((p - 1).factorial : ℝ) * (d.factorial : ℝ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [card_uniformWeightGrid hp hd, eq_div_iff hdenom]
  exact_mod_cast choose_uniformWeightGrid_mul_factorial hp d

/-- Binomial upper bound `Nat.choose (d + p - 1) (p - 1) ≤ (d + 1) ^ (p - 1)` for `1 ≤ p`. -/
theorem choose_uniformWeightGrid_le_pow {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    Nat.choose (d + p - 1) (p - 1) ≤ (d + 1) ^ (p - 1) := by
  rw [← card_intSimplexGrid hp d]
  exact card_intSimplexGrid_le hp d

/-- At `p = 2`, the stars-and-bars count equals the nested-loop bound `d + 1`. -/
@[simp]
theorem card_uniformWeightGrid_two {d : ℕ} (hd : 0 < d) :
    (uniformWeightGrid 2 d hd).card = d + 1 := by
  rw [card_uniformWeightGrid (by decide) hd]
  simp

/-- For `3 ≤ p` and positive depth `d`, the nested loop strictly discards at least one invalid
candidate (such as `(1, ..., 1, 2 - p)`), so `#(uniformWeightGrid p d hd) < (d + 1) ^ (p - 1)`. -/
theorem card_uniformWeightGrid_lt_pow {p d : ℕ} (hp : 3 ≤ p) (hd : 0 < d) :
    (uniformWeightGrid p d hd).card < (d + 1) ^ (p - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [Nat.add_sub_cancel, ← card_nestedLoopCandidateGrid m d hd]
  refine Finset.card_lt_card
    (Finset.ssubset_iff_of_subset (uniformWeightGrid_succ_subset_nestedLoopCandidateGrid hd) |>.mpr
      ?_)
  let wBad : Fin (m + 1) → ℝ := nestedLoopCandidate (fun _ : Fin m ↦ (d : ℝ) / d)
  have hwBad_mem : wBad ∈ nestedLoopCandidateGrid m d hd := by
    simp only [nestedLoopCandidateGrid, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    exact ⟨fun _ ↦ d, fun _ ↦ Nat.lt_succ_self d, rfl⟩
  have hwBad_not : wBad ∉ uniformWeightGrid (m + 1) d hd := by
    rw [mem_uniformWeightGrid_succ_iff_nestedLoop hd]
    rintro ⟨-, h0, -⟩
    have hval : wBad (Fin.last m) = 1 - (m : ℝ) := by
      simp [wBad, div_self hd_ne]
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact ⟨wBad, hwBad_mem, hwBad_not⟩

/-- Strict binomial inequality `Nat.choose (d + p - 1) (p - 1) < (d + 1) ^ (p - 1)` for `3 ≤ p`
and `1 ≤ d`. -/
theorem choose_uniformWeightGrid_lt_pow {p d : ℕ} (hp : 3 ≤ p) (hd : 1 ≤ d) :
    Nat.choose (d + p - 1) (p - 1) < (d + 1) ^ (p - 1) := by
  rw [← card_uniformWeightGrid (by omega) hd]
  exact card_uniformWeightGrid_lt_pow hp hd

/-- For `2 ≤ p`, the uniform-grid count `d ↦ Nat.choose (d + p - 1) (p - 1)` is strictly increasing
in the search depth `d`. -/
theorem strictMono_choose_depth {p : ℕ} (hp : 2 ≤ p) :
    StrictMono (fun d : ℕ ↦ Nat.choose (d + p - 1) (p - 1)) := by
  refine strictMono_nat_of_lt_succ fun d ↦ ?_
  have h1 : d + 1 + p - 1 = (d + p - 1) + 1 := by omega
  have h2 : p - 1 = (p - 2) + 1 := by omega
  rw [h1, h2, Nat.choose_succ_succ']
  have hpos : 0 < Nat.choose (d + p - 1) (p - 2) := Nat.choose_pos (by omega)
  omega

/-- For `1 ≤ d`, the uniform-grid count `p + 1 ↦ Nat.choose (d + p) p` is strictly increasing in
the number of objectives `p + 1`. -/
theorem strictMono_choose_objectives {d : ℕ} (hd : 1 ≤ d) :
    StrictMono (fun m : ℕ ↦ Nat.choose (d + m) m) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hsym₁ : Nat.choose (d + m) m = Nat.choose (d + m) d := by
    rw [add_comm]
    exact Nat.choose_symm_add
  have hsym₂ : Nat.choose (d + (m + 1)) (m + 1) = Nat.choose ((d + m) + 1) d := by
    have hadd : d + (m + 1) = (m + 1) + d := by omega
    rw [hadd, Nat.choose_symm_add]
    congr 1
    omega
  have hstep :
      Nat.choose ((d + m) + 1) d =
        Nat.choose (d + m) (d - 1) + Nat.choose (d + m) d := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [Nat.choose_succ_succ', show (d - 1) + 1 = d by omega]
  have hpos : 0 < Nat.choose (d + m) (d - 1) := Nat.choose_pos (by omega)
  rw [hsym₁, hsym₂, hstep]
  omega

/-! ### Worked `3`-objective depth-`2` uniform grid (`p = 3, d = 2`) -/

/-- For `p = 3` objectives and depth `d = 2`, the nested loop examines `9` candidate tuples while
precisely `6` valid simplex weights survive. -/
theorem card_uniformWeightGrid_three_two :
    (uniformWeightGrid 3 2 (by decide)).card = 6 ∧
      (nestedLoopCandidateGrid 2 2 (by decide)).card = 9 := by
  exact ⟨by rw [card_uniformWeightGrid (by decide) (by decide)]; decide,
    by rw [card_nestedLoopCandidateGrid]; decide⟩

/-- The three nested-loop candidates `(1/2, 1)`, `(1, 1/2)`, and `(1, 1)` at `p = 3, d = 2` produce
negative third coordinates `-1/2`, `-1/2`, and `-1`, and are therefore discarded outside
`Multiobjective.stdSimplexSet 3`. -/
theorem discarded_nestedLoopCandidates_three_two :
    nestedLoopCandidate ![(1 / 2 : ℝ), 1] = ![1 / 2, 1, -1 / 2] ∧
      nestedLoopCandidate ![(1 / 2 : ℝ), 1] ∉ Multiobjective.stdSimplexSet 3 ∧
      nestedLoopCandidate ![(1 : ℝ), 1 / 2] = ![1, 1 / 2, -1 / 2] ∧
      nestedLoopCandidate ![(1 : ℝ), 1 / 2] ∉ Multiobjective.stdSimplexSet 3 ∧
      nestedLoopCandidate ![(1 : ℝ), 1] = ![1, 1, -1] ∧
      nestedLoopCandidate ![(1 : ℝ), 1] ∉ Multiobjective.stdSimplexSet 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> norm_num [nestedLoopCandidate_def]
  · rw [nestedLoopCandidate_mem_stdSimplexSet_iff]; norm_num
  · ext i; fin_cases i <;> norm_num [nestedLoopCandidate_def]
  · rw [nestedLoopCandidate_mem_stdSimplexSet_iff]; norm_num
  · ext i; fin_cases i <;> norm_num [nestedLoopCandidate_def]
  · rw [nestedLoopCandidate_mem_stdSimplexSet_iff]; norm_num

/-- Complete enumeration of the `6` valid uniform increment weight vectors at `p = 3, d = 2`. -/
theorem uniformWeightGridSet_three_two :
    uniformWeightGridSet 3 2 =
      {![0, 0, 1], ![0, 1 / 2, 1 / 2], ![0, 1, 0],
        ![1 / 2, 0, 1 / 2], ![1 / 2, 1 / 2, 0], ![1, 0, 0]} := by
  rw [← coe_uniformWeightGrid (d := 2) (by decide)]
  ext w
  simp only [Finset.mem_coe, mem_uniformWeightGrid_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk_sum, rfl⟩
    rw [Fin.sum_univ_three] at hk_sum
    have hcases :
        (k 0 = 0 ∧ k 1 = 0 ∧ k 2 = 2) ∨
        (k 0 = 0 ∧ k 1 = 1 ∧ k 2 = 1) ∨
        (k 0 = 0 ∧ k 1 = 2 ∧ k 2 = 0) ∨
        (k 0 = 1 ∧ k 1 = 0 ∧ k 2 = 1) ∨
        (k 0 = 1 ∧ k 1 = 1 ∧ k 2 = 0) ∨
        (k 0 = 2 ∧ k 1 = 0 ∧ k 2 = 0) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left; ext i; fin_cases i <;> norm_num [h0, h1, h2]
    · right; left; ext i; fin_cases i <;> norm_num [h0, h1, h2]
    · right; right; left; ext i; fin_cases i <;> norm_num [h0, h1, h2]
    · right; right; right; left; ext i; fin_cases i <;> norm_num [h0, h1, h2]
    · right; right; right; right; left; ext i; fin_cases i <;> norm_num [h0, h1, h2]
    · right; right; right; right; right; ext i; fin_cases i <;> norm_num [h0, h1, h2]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨![0, 0, 2], by decide, ?_⟩; ext i; fin_cases i <;> norm_num
    · refine ⟨![0, 1, 1], by decide, ?_⟩; ext i; fin_cases i <;> norm_num
    · refine ⟨![0, 2, 0], by decide, ?_⟩; ext i; fin_cases i <;> norm_num
    · refine ⟨![1, 0, 1], by decide, ?_⟩; ext i; fin_cases i <;> norm_num
    · refine ⟨![1, 1, 0], by decide, ?_⟩; ext i; fin_cases i <;> norm_num
    · refine ⟨![2, 0, 0], by decide, ?_⟩; ext i; fin_cases i <;> norm_num

/-! ### Random sampling and the Dirichlet distribution on the standard simplex -/

/-- Bi-objective linear complement `t ↦ (t, 1 - t)` parameterizing weights from a single scalar
sample `t`. -/
def biComplementWeight (t : ℝ) : Fin 2 → ℝ :=
  ![t, 1 - t]

/-- Definitional unfolding of `biComplementWeight`. -/
theorem biComplementWeight_def (t : ℝ) :
    biComplementWeight t = ![t, 1 - t] := by
  rfl

/-- First coordinate of `biComplementWeight t`. -/
@[simp, grind =]
theorem biComplementWeight_zero (t : ℝ) :
    biComplementWeight t 0 = t := by
  rfl

/-- Second coordinate of `biComplementWeight t`. -/
@[simp, grind =]
theorem biComplementWeight_one (t : ℝ) :
    biComplementWeight t 1 = 1 - t := by
  rfl

/-- `biUniformWeight d k` is `biComplementWeight` evaluated at `k / d`. -/
theorem biUniformWeight_eq_biComplementWeight (d : ℕ) (k : Fin (d + 1)) :
    biUniformWeight d k = biComplementWeight ((k : ℝ) / d) := by
  rfl

/-- `biComplementWeight t` belongs to `Multiobjective.stdSimplexSet 2` if and only if
`t ∈ [0, 1]`. -/
theorem biComplementWeight_mem_stdSimplexSet_iff {t : ℝ} :
    biComplementWeight t ∈ Multiobjective.stdSimplexSet 2 ↔ t ∈ Set.Icc 0 1 := by
  rw [Multiobjective.mem_stdSimplexSet_iff, Fin.sum_univ_two, Fin.forall_fin_two]
  simp [Set.mem_Icc, sub_nonneg]

/-- Mapping `[0, 1]` under `biComplementWeight` yields the entire bi-objective standard simplex
`Multiobjective.stdSimplexSet 2`. -/
theorem image_biComplementWeight_Icc :
    biComplementWeight '' Set.Icc 0 1 = Multiobjective.stdSimplexSet 2 := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact biComplementWeight_mem_stdSimplexSet_iff.mpr ht
  · intro w hw
    obtain ⟨hw0, hwsum⟩ := Multiobjective.mem_stdSimplexSet_iff.mp hw
    rw [Fin.sum_univ_two] at hwsum
    refine ⟨w 0, ⟨hw0 0, ?_⟩, ?_⟩
    · have h1 := hw0 1
      linarith
    · ext i
      fin_cases i
      · simp
      · simp; linarith

/-- Every standard basis vector `Pi.single i 1` belongs to `Multiobjective.stdSimplexSet K`. -/
theorem single_mem_stdSimplexSet {K : ℕ} (i : Fin K) :
    Pi.single i (1 : ℝ) ∈ Multiobjective.stdSimplexSet K := by
  rw [Multiobjective.mem_stdSimplexSet_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  rcases eq_or_ne j i with rfl | hj <;> simp [*]

/-- The unit `(K - 1)`-simplex `Multiobjective.stdSimplexSet K` in `ℝ^K` is the convex hull of the
`K` standard unit vectors `Pi.single i 1`. -/
theorem convexHull_range_single_eq_stdSimplexSet (K : ℕ) :
    convexHull ℝ (Set.range fun i : Fin K ↦ Pi.single i (1 : ℝ)) =
      Multiobjective.stdSimplexSet K := by
  rw [← Set.image_univ]
  ext x
  rw [TauCeti.mem_convexHull_pi_single_iff, Multiobjective.mem_stdSimplexSet_iff]
  simp

/-- The multivariate Beta normalizing constant
`B(α) = (∏ i, Γ(α_i)) / Γ(∑ i, α_i)` for `α : Fin K → ℝ`. -/
noncomputable def multivariateBeta {K : ℕ} (α : Fin K → ℝ) : ℝ :=
  (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i)

/-- Definitional unfolding of `multivariateBeta`. -/
theorem multivariateBeta_def {K : ℕ} (α : Fin K → ℝ) :
    multivariateBeta α = (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  rfl

/-- Evaluation formula for `multivariateBeta`. -/
@[simp, grind =]
theorem multivariateBeta_apply {K : ℕ} (α : Fin K → ℝ) :
    multivariateBeta α = (∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i) := by
  rfl

/-- For `K > 0` and strictly positive concentration parameters `α_i > 0`, `multivariateBeta α` is
strictly positive. -/
theorem multivariateBeta_pos {K : ℕ} (hK : 0 < K) {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) :
    0 < multivariateBeta α := by
  rw [multivariateBeta_def]
  have hsum : 0 < ∑ i, α i := Finset.sum_pos (fun i _ ↦ hα i) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  exact div_pos (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (hα i))
    (Real.Gamma_pos_of_pos hsum)

/-- For `K = 2`, `multivariateBeta α` reduces to `Γ(α_0) Γ(α_1) / Γ(α_0 + α_1)`. -/
theorem multivariateBeta_fin_two (α : Fin 2 → ℝ) :
    multivariateBeta α = Real.Gamma (α 0) * Real.Gamma (α 1) / Real.Gamma (α 0 + α 1) := by
  rw [multivariateBeta_def, Fin.prod_univ_two, Fin.sum_univ_two]

/-- At unit parameters `α = (1, ..., 1)` with `1 ≤ K`, `multivariateBeta` equals
`1 / (K - 1)!`. -/
theorem multivariateBeta_ones {K : ℕ} (hK : 1 ≤ K) :
    multivariateBeta (fun _ : Fin K ↦ (1 : ℝ)) = 1 / ((K - 1).factorial : ℝ) := by
  rw [multivariateBeta_def]
  have hsum : (∑ _ : Fin K, (1 : ℝ)) = ((K - 1 : ℕ) : ℝ) + 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast (Nat.sub_add_cancel hK).symm
  rw [hsum, Real.Gamma_nat_eq_factorial (K - 1)]
  simp [Real.Gamma_one]

/-- The probability density formula `f(x; α) = B(α)⁻¹ ∏ i, x_i^{α_i - 1}` of the Dirichlet
distribution on the standard simplex. -/
noncomputable def dirichletSimplexDensity {K : ℕ} (α x : Fin K → ℝ) : ℝ :=
  (1 / multivariateBeta α) * ∏ i, x i ^ (α i - 1)

/-- Definitional unfolding of `dirichletSimplexDensity`. -/
theorem dirichletSimplexDensity_def {K : ℕ} (α x : Fin K → ℝ) :
    dirichletSimplexDensity α x = (1 / multivariateBeta α) * ∏ i, x i ^ (α i - 1) := by
  rfl

/-- Evaluation formula for `dirichletSimplexDensity` in terms of `multivariateBeta_def`. -/
@[simp, grind =]
theorem dirichletSimplexDensity_apply {K : ℕ} (α x : Fin K → ℝ) :
    dirichletSimplexDensity α x =
      (1 / ((∏ i, Real.Gamma (α i)) / Real.Gamma (∑ i, α i))) * ∏ i, x i ^ (α i - 1) := by
  rfl

/-- Strict positivity of `dirichletSimplexDensity` for `K > 0`, positive parameters `α_i > 0`, and
strictly positive coordinates `x_i > 0`. -/
theorem dirichletSimplexDensity_pos {K : ℕ} (hK : 0 < K) {α x : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) (hx : ∀ i, 0 < x i) :
    0 < dirichletSimplexDensity α x := by
  rw [dirichletSimplexDensity_def]
  exact mul_pos (div_pos one_pos (multivariateBeta_pos hK hα))
    (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hx i) _)

/-- Exact chart bridge: on `TauCeti.Probability.dirichletChartRegion i₀`, evaluating
`dirichletSimplexDensity α` along the `(K - 1)`-dimensional simplex chart
`TauCeti.Probability.dirichletChart i₀` equals `TauCeti.Probability.dirichletChartPDFReal α i₀`. -/
theorem dirichletSimplexDensity_dirichletChart_eq_dirichletChartPDFReal {K : ℕ} (i₀ : Fin K)
    (α : Fin K → ℝ) {y : {i : Fin K // i ≠ i₀} → ℝ}
    (hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    dirichletSimplexDensity α (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) =
      TauCeti.Probability.dirichletChartPDFReal α i₀ y := by
  rw [dirichletSimplexDensity_apply, TauCeti.Probability.dirichletChartPDFReal_of_mem α hy,
    one_div_div,
    Fintype.prod_eq_mul_prod_subtype_ne
      (fun i : Fin K ↦ (TauCeti.Probability.dirichletChart i₀ y i) ^ (α i - 1)) i₀,
    TauCeti.Probability.dirichletChart_apply_self]
  have hprod :
      (∏ j : {i : Fin K // i ≠ i₀},
          (TauCeti.Probability.dirichletChart i₀ y j) ^ (α j - 1)) =
        ∏ j : {i : Fin K // i ≠ i₀}, y j ^ (α j - 1) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [TauCeti.Probability.dirichletChart_apply_coe]
  rw [hprod]
  ring

/-- Almost every sample drawn from `TauCeti.Probability.dirichletMeasure α` lies in
`Multiobjective.stdSimplexSet K`. -/
theorem ae_mem_stdSimplexSet_dirichletMeasure {K : ℕ} (α : Fin K → ℝ) :
    ∀ᵐ x ∂TauCeti.Probability.dirichletMeasure α,
      (fun i ↦ x i) ∈ Multiobjective.stdSimplexSet K := by
  rw [Multiobjective.stdSimplexSet_eq_range_weights]
  exact TauCeti.Probability.ae_mem_stdSimplex_dirichletMeasure (a := α)

/-- Measure-theoretic representation of `TauCeti.Probability.dirichletMeasure α` (`α_i > 0`) as the
pushforward under `dirichletChart i₀` of `(K - 1)`-dimensional Lebesgue measure on
`dirichletChartRegion i₀` weighted by `dirichletSimplexDensity α`. -/
theorem dirichletMeasure_eq_map_chart_withDensity_dirichletSimplexDensity {K : ℕ} (i₀ : Fin K)
    {α : Fin K → ℝ} (hα : ∀ i, 0 < α i) :
    TauCeti.Probability.dirichletMeasure α =
      ((volume.restrict (TauCeti.Probability.dirichletChartRegion i₀)).withDensity
        (fun y ↦ ENNReal.ofReal
          (dirichletSimplexDensity α (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i)))).map
        (TauCeti.Probability.dirichletChart i₀) := by
  rw [TauCeti.Probability.dirichletMeasure_eq_map_withDensity_dirichletChartPDF hα i₀]
  congr 1
  rw [← withDensity_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion i₀)]
  refine withDensity_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀
  · rw [Set.indicator_of_mem hy,
      dirichletSimplexDensity_dirichletChart_eq_dirichletChartPDFReal i₀ α hy,
      TauCeti.Probability.dirichletChartPDF_eq_ofReal]
  · rw [Set.indicator_of_notMem hy, TauCeti.Probability.dirichletChartPDF_of_notMem α hy]

/-- For positive concentration parameters `α_i > 0`, the real chart density
`TauCeti.Probability.dirichletChartPDFReal α i₀` integrates to `1` against `(K - 1)`-dimensional
Lebesgue measure. -/
theorem integral_dirichletChartPDFReal_eq_one {K : ℕ} (i₀ : Fin K) {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) :
    ∫ y, TauCeti.Probability.dirichletChartPDFReal α i₀ y = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (TauCeti.Probability.dirichletChartPDFReal_nonneg hα i₀))
      (TauCeti.Probability.measurable_dirichletChartPDFReal α i₀).aestronglyMeasurable]
  simp_rw [← TauCeti.Probability.dirichletChartPDF_eq_ofReal]
  rw [TauCeti.Probability.lintegral_dirichletChartPDF_eq_one hα i₀, ENNReal.toReal_one]

/-- Set integral normalization of `dirichletSimplexDensity α` over the `(K - 1)`-dimensional
simplex chart region `TauCeti.Probability.dirichletChartRegion i₀` for `α_i > 0`. -/
theorem setIntegral_dirichletSimplexDensity_chart_eq_one {K : ℕ} (i₀ : Fin K) {α : Fin K → ℝ}
    (hα : ∀ i, 0 < α i) :
    ∫ y in TauCeti.Probability.dirichletChartRegion i₀,
      dirichletSimplexDensity α (fun i ↦ TauCeti.Probability.dirichletChart i₀ y i) = 1 := by
  rw [← integral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion i₀),
    ← integral_dirichletChartPDFReal_eq_one i₀ hα]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀
  · rw [Set.indicator_of_mem hy,
      dirichletSimplexDensity_dirichletChart_eq_dirichletChartPDFReal i₀ α hy]
  · rw [Set.indicator_of_notMem hy, TauCeti.Probability.dirichletChartPDFReal_of_notMem α hy]

/-- At unit parameters `α = (1, ..., 1)` (`1 ≤ K`), `dirichletSimplexDensity` is the constant
`(K - 1)!`, giving the uniform distribution over the unit simplex. -/
theorem dirichletSimplexDensity_ones {K : ℕ} (hK : 1 ≤ K) (x : Fin K → ℝ) :
    dirichletSimplexDensity (fun _ : Fin K ↦ (1 : ℝ)) x = ((K - 1).factorial : ℝ) := by
  rw [dirichletSimplexDensity_def, multivariateBeta_ones hK]
  simp [Real.rpow_zero]

/-- On `dirichletChartRegion i₀`, the chart PDF at `α = (1, ..., 1)` equals the constant
`(K - 1)!`. -/
theorem dirichletChartPDFReal_ones_of_mem {K : ℕ} (i₀ : Fin K)
    {y : {i : Fin K // i ≠ i₀} → ℝ} (hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀) :
    TauCeti.Probability.dirichletChartPDFReal (fun _ : Fin K ↦ (1 : ℝ)) i₀ y =
      ((K - 1).factorial : ℝ) := by
  rw [← dirichletSimplexDensity_dirichletChart_eq_dirichletChartPDFReal i₀ _ hy]
  exact dirichletSimplexDensity_ones (Fin.pos i₀) _

/-- The `(K - 1)`-dimensional Lebesgue volume of `TauCeti.Probability.dirichletChartRegion i₀`
equals `1 / (K - 1)!`. -/
theorem volume_dirichletChartRegion {K : ℕ} (i₀ : Fin K) :
    volume (TauCeti.Probability.dirichletChartRegion i₀) =
      ENNReal.ofReal (1 / ((K - 1).factorial : ℝ)) := by
  have h1 : ∀ _ : Fin K, (0 : ℝ) < 1 := fun _ ↦ one_pos
  have hlint := TauCeti.Probability.lintegral_dirichletChartPDF_eq_one h1 i₀
  have hind :
      TauCeti.Probability.dirichletChartPDF (fun _ : Fin K ↦ (1 : ℝ)) i₀ =
        (TauCeti.Probability.dirichletChartRegion i₀).indicator
          (fun _ ↦ ENNReal.ofReal ((K - 1).factorial : ℝ)) := by
    ext y
    by_cases hy : y ∈ TauCeti.Probability.dirichletChartRegion i₀
    · rw [Set.indicator_of_mem hy, TauCeti.Probability.dirichletChartPDF_eq_ofReal,
        dirichletChartPDFReal_ones_of_mem i₀ hy]
    · rw [Set.indicator_of_notMem hy, TauCeti.Probability.dirichletChartPDF_of_notMem _ hy]
  rw [hind, lintegral_indicator (TauCeti.Probability.measurableSet_dirichletChartRegion i₀),
    lintegral_const, Measure.restrict_apply_univ] at hlint
  have hfac_pos : (0 : ℝ) < ((K - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hne_zero : ENNReal.ofReal ((K - 1).factorial : ℝ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hfac_pos).ne'
  have hne_top : ENNReal.ofReal ((K - 1).factorial : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    volume (TauCeti.Probability.dirichletChartRegion i₀) =
        (ENNReal.ofReal ((K - 1).factorial : ℝ))⁻¹ *
          (ENNReal.ofReal ((K - 1).factorial : ℝ) *
            volume (TauCeti.Probability.dirichletChartRegion i₀)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hne_zero hne_top, one_mul]
    _ = (ENNReal.ofReal ((K - 1).factorial : ℝ))⁻¹ := by rw [hlint, mul_one]
    _ = ENNReal.ofReal (1 / ((K - 1).factorial : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos hfac_pos]

/-! ### Symmetric Dirichlet concentration around the simplex barycenter -/

/-- The barycenter `(1 / K, ..., 1 / K)` of the standard `(K - 1)`-simplex in `ℝ^K`. -/
noncomputable def simplexBarycenter (K : ℕ) : Fin K → ℝ :=
  fun _ ↦ 1 / (K : ℝ)

/-- Definitional unfolding of `simplexBarycenter`. -/
theorem simplexBarycenter_def (K : ℕ) :
    simplexBarycenter K = fun _ ↦ 1 / (K : ℝ) := by
  rfl

/-- Coordinate evaluation of `simplexBarycenter`. -/
@[simp, grind =]
theorem simplexBarycenter_apply (K : ℕ) (i : Fin K) :
    simplexBarycenter K i = 1 / (K : ℝ) := by
  rfl

/-- For `K > 0`, `simplexBarycenter K` belongs to `Multiobjective.stdSimplexSet K`. -/
theorem simplexBarycenter_mem_stdSimplexSet {K : ℕ} (hK : 0 < K) :
    simplexBarycenter K ∈ Multiobjective.stdSimplexSet K := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [Multiobjective.mem_stdSimplexSet_iff]
  refine ⟨fun _ ↦ div_nonneg zero_le_one hK_pos.le, ?_⟩
  simp [div_eq_inv_mul, hK_pos.ne']

/-- For `K > 0`, every coordinate of `simplexBarycenter K` is strictly positive. -/
theorem simplexBarycenter_pos {K : ℕ} (hK : 0 < K) (i : Fin K) :
    0 < simplexBarycenter K i := by
  exact div_pos one_pos (Nat.cast_pos.mpr hK)

/-- Under a symmetric Dirichlet distribution `Dir(c, ..., c)` (`c > 0`), every coordinate `x_i` has
expectation `1 / K`. -/
theorem integral_eval_symmetric_dirichletMeasure {K : ℕ} {c : ℝ} (hc : 0 < c) (i : Fin K) :
    ∫ x, x i ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ c) = 1 / (K : ℝ) := by
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  rw [TauCeti.Probability.integral_eval_dirichletMeasure (fun _ ↦ hc) i]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Mean squared Euclidean distance from a symmetric Dirichlet sample `x ~ Dir(c, ..., c)`
(`K > 0`, `c > 0`) to `simplexBarycenter K`: equals `(1 - 1 / K) / (K * c + 1)`. -/
theorem integral_norm_sub_sq_symmetric_dirichletMeasure {K : ℕ} (hK : 0 < K) {c : ℝ}
    (hc : 0 < c) :
    ∫ x, ‖x - (EuclideanSpace.equiv (Fin K) ℝ).symm (simplexBarycenter K)‖ ^ 2
        ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ c) =
      (1 - 1 / (K : ℝ)) / ((K : ℝ) * c + 1) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let p : Convexity.StdSimplex ℝ (Fin K) := Convexity.StdSimplex.barycenter
  have hp_eq : ⇑p.weights = simplexBarycenter K := by
    ext i
    simp [p, Convexity.StdSimplex.weights_barycenter_apply, one_div]
  have hp_pos : ∀ i : Fin K, 0 < p.weights i := fun i ↦ by
    rw [hp_eq]
    exact simplexBarycenter_pos hK i
  have hparam : (fun i : Fin K ↦ ((K : ℝ) * c) * p.weights i) = fun _ : Fin K ↦ c := by
    ext i
    rw [hp_eq, simplexBarycenter_apply]
    field_simp
  have hsq : (∑ i : Fin K, simplexBarycenter K i ^ 2) = 1 / (K : ℝ) := by
    simp only [simplexBarycenter_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hmain := TauCeti.Probability.integral_norm_sub_sq_dirichletMeasure_smul p hp_pos
    (mul_pos hK_pos hc)
  rwa [hparam, hp_eq, hsq] at hmain

/-- As `c → ∞`, the mean squared Euclidean distance of `Dir(c, ..., c)` from `simplexBarycenter K`
converges to `0`. -/
theorem tendsto_integral_norm_sub_sq_symmetric_dirichlet_atTop {K : ℕ} (hK : 0 < K) :
    Filter.Tendsto
      (fun c : ℝ ↦
        ∫ x, ‖x - (EuclideanSpace.equiv (Fin K) ℝ).symm (simplexBarycenter K)‖ ^ 2
          ∂TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ c))
      Filter.atTop (𝓝 0) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlim :
      Filter.Tendsto (fun c : ℝ ↦ (1 - 1 / (K : ℝ)) / ((K : ℝ) * c + 1)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 1
        (Filter.Tendsto.const_mul_atTop hK_pos Filter.tendsto_id))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
  exact (integral_norm_sub_sq_symmetric_dirichletMeasure hK hc).symm

/-- Weak convergence of the symmetric Dirichlet distribution `Dir(c, ..., c)` to the Dirac point
mass at `simplexBarycenter K` as `c → ∞`. -/
theorem tendsto_symmetric_dirichletMeasure_atTop {K : ℕ} (hK : 0 < K) :
    Filter.Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
      (fun c : Set.Ioi (0 : ℝ) ↦
        ⟨TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ (c : ℝ)),
          have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
          TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ c.2)⟩)
      Filter.atTop
      (𝓝 ⟨Measure.dirac ((EuclideanSpace.equiv (Fin K) ℝ).symm (simplexBarycenter K)),
        inferInstance⟩) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let p : Convexity.StdSimplex ℝ (Fin K) := Convexity.StdSimplex.barycenter
  have hp_eq : ⇑p.weights = simplexBarycenter K := by
    ext i
    simp [p, Convexity.StdSimplex.weights_barycenter_apply, one_div]
  have hp_pos : ∀ i : Fin K, 0 < p.weights i := fun i ↦ by
    rw [hp_eq]
    exact simplexBarycenter_pos hK i
  let scale : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
    fun c ↦ ⟨(K : ℝ) * (c : ℝ), mul_pos hK_pos c.2⟩
  have hscale : Filter.Tendsto scale Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_Ioi_atTop]
    have hcoe : Filter.Tendsto (fun c : Set.Ioi (0 : ℝ) ↦ (c : ℝ)) Filter.atTop Filter.atTop := by
      rw [← Filter.map_val_Ioi_atTop (0 : ℝ)]
      exact Filter.tendsto_map
    exact Filter.Tendsto.const_mul_atTop hK_pos hcoe
  have hmain :=
    (TauCeti.Probability.tendsto_dirichletMeasure_concentration_atTop p hp_pos).comp hscale
  have htarget :
      (⟨Measure.dirac ((EuclideanSpace.equiv (Fin K) ℝ).symm p.weights), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) =
        ⟨Measure.dirac ((EuclideanSpace.equiv (Fin K) ℝ).symm (simplexBarycenter K)),
          inferInstance⟩ := by
    ext1
    simp [hp_eq]
  rw [htarget] at hmain
  refine hmain.congr fun c ↦ ProbabilityMeasure.toMeasure_injective ?_
  change TauCeti.Probability.dirichletMeasure (fun i ↦ ((K : ℝ) * (c : ℝ)) * p.weights i) =
    TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ (c : ℝ))
  congr 1
  ext i
  rw [hp_eq, simplexBarycenter_apply]
  field_simp

/-- The uniform `ℝ≥0`-valued probability vector `(1 / K, ..., 1 / K)` in
`Convexity.StdSimplex ℝ≥0 (Fin K)` for `0 < K`. -/
noncomputable def uniformSimplexNNReal (K : ℕ) (hK : 0 < K) :
    Convexity.StdSimplex ℝ≥0 (Fin K) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (K : ℝ≥0)⁻¹
  nonneg := by exact zero_le
  total := by
    have hK_ne : (K : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp [hK_ne]

/-- Coordinate evaluation of `uniformSimplexNNReal`. -/
@[simp, grind =]
theorem uniformSimplexNNReal_weights_apply {K : ℕ} (hK : 0 < K) (i : Fin K) :
    (uniformSimplexNNReal K hK).weights i = (K : ℝ≥0)⁻¹ := by
  simp [uniformSimplexNNReal]

/-- Weak convergence of the symmetric Dirichlet distribution `Dir(c, ..., c)` as `c → 0⁺` to the
uniform categorical mixture over the `K` standard simplex vertices. -/
theorem tendsto_symmetric_dirichletMeasure_atBot {K : ℕ} (hK : 0 < K) :
    let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    Filter.Tendsto (β := ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
      (fun c : Set.Ioi (0 : ℝ) ↦
        ⟨TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ (c : ℝ)),
          TauCeti.Probability.isProbabilityMeasure_dirichletMeasure (fun _ ↦ c.2)⟩)
      Filter.atBot
      (𝓝 ((TauCeti.Probability.categoricalMeasure (uniformSimplexNNReal K hK)).map
          (EuclideanSpace.basisFun (Fin K) ℝ)).toProbabilityMeasure) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let p : Convexity.StdSimplex ℝ≥0 (Fin K) := uniformSimplexNNReal K hK
  have hp_val : ∀ i : Fin K, (p.weights i : ℝ) = 1 / (K : ℝ) := fun i ↦ by
    simp [p, one_div]
  have hp_pos : ∀ i : Fin K, 0 < p.weights i := fun i ↦ by
    simp only [p, uniformSimplexNNReal_weights_apply]
    exact inv_pos.mpr (Nat.cast_pos.mpr hK)
  let scale : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) :=
    fun c ↦ ⟨(K : ℝ) * (c : ℝ), mul_pos hK_pos c.2⟩
  have hscale : Filter.Tendsto scale Filter.atBot Filter.atBot := by
    rw [Filter.tendsto_atBot]
    intro b
    filter_upwards [Filter.eventually_le_atBot ⟨(b : ℝ) / (K : ℝ), div_pos b.2 hK_pos⟩] with c hc
    have hc_real : (c : ℝ) ≤ (b : ℝ) / (K : ℝ) := hc
    change (K : ℝ) * (c : ℝ) ≤ (b : ℝ)
    calc
      (K : ℝ) * (c : ℝ) ≤ (K : ℝ) * ((b : ℝ) / (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hc_real hK_pos.le
      _ = (b : ℝ) := mul_div_cancel₀ _ hK_pos.ne'
  have hmain :=
    (TauCeti.Probability.tendsto_dirichletMeasure_concentration_atBot p hp_pos).comp hscale
  refine hmain.congr fun c ↦ ProbabilityMeasure.toMeasure_injective ?_
  change TauCeti.Probability.dirichletMeasure (fun i ↦ ((K : ℝ) * (c : ℝ)) * (p.weights i : ℝ)) =
    TauCeti.Probability.dirichletMeasure (fun _ : Fin K ↦ (c : ℝ))
  congr 1
  ext i
  rw [hp_val]
  field_simp

private lemma prod_le_prod_simplexBarycenter {K : ℕ} (hK : 1 ≤ K) {x : Fin K → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_sum : ∑ i, x i = 1) :
    ∏ i, x i ≤ ∏ i, simplexBarycenter K i := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hbar := simplexBarycenter_mem_stdSimplexSet hK
  obtain ⟨hbar_nn, hbar_sum⟩ := Multiobjective.mem_stdSimplexSet_iff.mp hbar
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (simplexBarycenter K) x
    (fun i _ ↦ hbar_nn i) hbar_sum (fun i _ ↦ (hx_pos i).le)
  have harith : (∑ i : Fin K, simplexBarycenter K i * x i) = 1 / (K : ℝ) := by
    simp only [simplexBarycenter_apply, ← Finset.mul_sum, hx_sum, mul_one]
  rw [harith] at hamgm
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hx_pos i).le _) hamgm K
  have hlhs : (∏ i : Fin K, x i ^ simplexBarycenter K i) ^ K = ∏ i : Fin K, x i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hx_pos i).le, simplexBarycenter_apply,
      one_div_mul_cancel hK_pos.ne', Real.rpow_one]
  have hrhs : (1 / (K : ℝ)) ^ K = ∏ i : Fin K, simplexBarycenter K i := by
    simp [simplexBarycenter_apply]
  rwa [hlhs, hrhs] at hpow

/-- Symmetric center-concentration (`c > 1`): on the open standard simplex
`{x | x_i > 0 ∧ ∑ x_i = 1}` (`1 ≤ K`), `dirichletSimplexDensity (c, ..., c)` attains its global
maximum at `simplexBarycenter K`, pushing probability mass toward the center of the simplex. -/
theorem dirichletSimplexDensity_le_barycenter_of_one_lt {K : ℕ} (hK : 1 ≤ K) {c : ℝ}
    (hc : 1 < c) {x : Fin K → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_sum : ∑ i, x i = 1) :
    dirichletSimplexDensity (fun _ : Fin K ↦ c) x ≤
      dirichletSimplexDensity (fun _ : Fin K ↦ c) (simplexBarycenter K) := by
  have hc_pos : 0 < c := zero_lt_one.trans hc
  have hbeta_pos : 0 < 1 / multivariateBeta (fun _ : Fin K ↦ c) :=
    div_pos one_pos (multivariateBeta_pos hK fun _ ↦ hc_pos)
  have hprod := prod_le_prod_simplexBarycenter hK hx_pos hx_sum
  have hrpow :
      (∏ i, x i) ^ (c - 1) ≤ (∏ i, simplexBarycenter K i) ^ (c - 1) :=
    Real.rpow_le_rpow (Finset.prod_pos fun i _ ↦ hx_pos i).le hprod (sub_nonneg.mpr hc.le)
  rw [dirichletSimplexDensity_def, dirichletSimplexDensity_def,
    Real.finsetProd_rpow Finset.univ x (fun i _ ↦ (hx_pos i).le) (c - 1),
    Real.finsetProd_rpow Finset.univ (simplexBarycenter K)
      (fun i _ ↦ (simplexBarycenter_pos hK i).le) (c - 1)]
  exact mul_le_mul_of_nonneg_left hrpow hbeta_pos.le

/-- Symmetric boundary-concentration (`0 < c < 1`): on the open standard simplex
`{x | x_i > 0 ∧ ∑ x_i = 1}` (`1 ≤ K`), `dirichletSimplexDensity (c, ..., c)` attains its global
minimum at `simplexBarycenter K`, pushing probability mass away from the center toward the facets
and vertices of the simplex. -/
theorem dirichletSimplexDensity_barycenter_le_of_lt_one {K : ℕ} (hK : 1 ≤ K) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) {x : Fin K → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_sum : ∑ i, x i = 1) :
    dirichletSimplexDensity (fun _ : Fin K ↦ c) (simplexBarycenter K) ≤
      dirichletSimplexDensity (fun _ : Fin K ↦ c) x := by
  have hbeta_pos : 0 < 1 / multivariateBeta (fun _ : Fin K ↦ c) :=
    div_pos one_pos (multivariateBeta_pos hK fun _ ↦ hc0)
  have hprod_pos : 0 < ∏ i, x i := Finset.prod_pos fun i _ ↦ hx_pos i
  have hbar_pos : 0 < ∏ i, simplexBarycenter K i :=
    Finset.prod_pos fun i _ ↦ simplexBarycenter_pos hK i
  have hprod := prod_le_prod_simplexBarycenter hK hx_pos hx_sum
  have hpow_pos_exp : (∏ i, x i) ^ (1 - c) ≤ (∏ i, simplexBarycenter K i) ^ (1 - c) :=
    Real.rpow_le_rpow hprod_pos.le hprod (sub_nonneg.mpr hc1.le)
  have hrpow :
      (∏ i, simplexBarycenter K i) ^ (c - 1) ≤ (∏ i, x i) ^ (c - 1) := by
    have hneg : c - 1 = -(1 - c) := by ring
    rw [hneg, Real.rpow_neg hbar_pos.le, Real.rpow_neg hprod_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hprod_pos (1 - c)) hpow_pos_exp
  rw [dirichletSimplexDensity_def, dirichletSimplexDensity_def,
    Real.finsetProd_rpow Finset.univ (simplexBarycenter K)
      (fun i _ ↦ (simplexBarycenter_pos hK i).le) (c - 1),
    Real.finsetProd_rpow Finset.univ x (fun i _ ↦ (hx_pos i).le) (c - 1)]
  exact mul_le_mul_of_nonneg_left hrpow hbeta_pos.le

end Papers.arxiv_2410_03931
