module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zhang, Yun Hui Lin, Gerardo
   Berbeglia, "Approximate Resolution of Stochastic Choice-based Discrete Planning",
   arXiv:2409.12436, https://arxiv.org/abs/2409.12436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.PiecewiseLinear.BoxMinCost
public import Papers.arxiv_2409_12436.Defs
public import Papers.arxiv_2409_12436.Formulation
public import Papers.arxiv_2409_12436.BendersInteger

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Benders Separation at Fractional Solutions

Formalization of the reformulated fractional subproblem `[nSP_i]`, its dual `[nDSP_i]`, the
knapsack-duality analytical solution, and the affine fractional Benders optimality cuts from
Section 3.2.2 and Appendix A.1.2–A.1.4 of Jiajie Zhang, Yun Hui Lin, and Gerardo Berbeglia,
*Approximate Resolution of Stochastic Choice-based Discrete Planning* (`arXiv:2409.12436`), under
standard Lean axioms.

## Main declarations

- **Ranking parameter and fractional upper bounds**: `rankParam`, `isBinary_rankParam`,
  `rankParam_nonneg`, `rankParam_le_one`, `rankParam_self_eq_zero`, `rankParam_eq_one_iff`,
  `rankParam_eq_zero_iff`, `nspBeta`, `nspBeta_le_x`, `nspBeta_le_one_sub_rankParam_mul`,
  `le_nspBeta_iff`, `nspBeta_nonneg`, `nspBeta_le_one`, `nspBeta_eq_x_or_exists_eq_one_sub`,
  `one_le_sum_nspBeta`.
- **Reformulated primal subproblem `[nSP_i]` and equivalence at binary points**: `IsNSPFeasible`,
  `isNSPFeasible_iff_isBoxSumFeasible`, `exists_isNSPFeasible_iff`,
  `exists_isNSPFeasible_of_one_le_sum`, `nspOptVal`, `nspOptVal_eq_neg_boxMinCost`,
  `IsSPFeasible.isNSPFeasible`, `spOptVal_le_nspOptVal`, `prop2_isNSPFeasible_iff_isSPFeasible`,
  `prop2_nspOptVal_eq_spOptVal`.
- **Reformulated dual subproblem `[nDSP_i]` and analytical knapsack duality**: `IsNDSPFeasible`,
  `exists_isNDSPFeasible`, `ndspObj`, `ndspOptVal`, `ndspObj_eq_neg_boxMinLine`,
  `spObj_le_ndspObj_of_isBoxSumFeasible`, `spObj_le_ndspObj_of_isNSPFeasible`,
  `spObj_le_ndspObj_of_isSPFeasible`, `nspOptVal_le_ndspObj`, `spOptVal_le_ndspObj`,
  `nspOptVal_le_ndspOptVal`, `IsCriticalIndex`, `existsUnique_isCriticalIndex`, `prop3Lam`,
  `prop3Eta`, `prop3Eta_nonneg`, `prop3_isNDSPFeasible`, `prop3PrimalY`,
  `prop3PrimalY_eq_strict_set`, `prop3_primal_feasible`, `prop3_complementary_slackness`,
  `prop3_ndspObj_eq_spObj`, `prop3_ndsp_optimal`, `prop3_strong_duality`, `betaBendersCut`,
  `nspOptVal_le_betaBendersCut`, `spOptVal_le_betaBendersCut`, `betaBendersCut_eq_nspOptVal`.
- **Affine fractional Benders cuts and literal errata-reference formulas**: `nspBetaArgmin`,
  `nspBetaArgmin_spec`, `prop4LiteralNuPrime`, `prop4LiteralMuPrime`, `prop4LiteralCut`,
  `prop4NuPrime`, `prop4MuPrime`, `fractionalBendersCut`, `fractionalBendersCut_eq_expanded`,
  `ndspObj_nspBeta_le_fractionalBendersCut`, `fractionalBendersCut_eq_ndspObj_at_xbar`,
  `spObj_le_fractionalBendersCut_of_isNSPFeasible`,
  `spObj_le_fractionalBendersCut_of_isSPFeasible`, `nspOptVal_le_fractionalBendersCut`,
  `spOptVal_le_fractionalBendersCut`, `prop4_fractionalBendersCut_valid_and_tight`,
  `isBendersCut_fractionalBendersCut_nsp`, `isBendersCut_fractionalBendersCut_sp`,
  `isBendersCut_fractionalBendersCut`, `IsMPFeasible.theta_le_fractionalBendersCut`.
- **Non-vacuity sanity check**: `threeOptionFractionalBenders_check`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2409.12436`):
- Section 3.2.2, Eqs. `(25a)`–`(25d)` (`[nSP_i]`) and Eq. `(26)`: `rankParam`, `nspBeta`,
  `one_le_sum_nspBeta`, `IsNSPFeasible`, `isNSPFeasible_iff_isBoxSumFeasible`, `nspOptVal`,
  `nspOptVal_eq_neg_boxMinCost`.
- Section 3.2.2, Proposition 2 and Appendix A.1.2, Eqs. `(A.6)`–`(A.7)`:
  `IsSPFeasible.isNSPFeasible`, `spOptVal_le_nspOptVal`, `prop2_isNSPFeasible_iff_isSPFeasible`,
  `prop2_nspOptVal_eq_spOptVal`.
- Section 3.2.2, Eqs. `(27a)`–`(27c)` (`[nDSP_i]`), Proposition 3 (`\label{prop:frac1}`,
  Eqs. `(28)`–`(29)`), Cut `(30)`, and Appendix A.1.3, Eqs. `(A.8)`–`(A.11)`:
  `IsNDSPFeasible`, `ndspObj`, `ndspOptVal`, `ndspObj_eq_neg_boxMinLine`, `IsCriticalIndex`,
  `existsUnique_isCriticalIndex`, `prop3Lam`, `prop3Eta`, `prop3PrimalY`,
  `prop3PrimalY_eq_strict_set`, `prop3_primal_feasible`, `prop3_complementary_slackness`,
  `prop3_ndspObj_eq_spObj`, `prop3_ndsp_optimal`, `prop3_strong_duality`, `betaBendersCut`.
- Section 3.2.2, Proposition 4 (`\label{prop:frac2}`, Eqs. `(31)`–`(33)`) and
  Appendix A.1.4, Eqs. `(A.13)`–`(A.17)`: `nspBetaArgmin`, `prop4LiteralNuPrime`,
  `prop4LiteralMuPrime`, `prop4LiteralCut`, `prop4NuPrime`, `prop4MuPrime`, `fractionalBendersCut`,
  `fractionalBendersCut_eq_expanded`, `ndspObj_nspBeta_le_fractionalBendersCut`,
  `fractionalBendersCut_eq_ndspObj_at_xbar`, `prop4_fractionalBendersCut_valid_and_tight`,
  `isBendersCut_fractionalBendersCut`, `IsMPFeasible.theta_le_fractionalBendersCut`.

## Formalization Notes

Two genuine source discrepancies in Section 3.2.2 (`arXiv:2409.12436`) are repaired here (with
literal
formulas retained for errata verification in `README.md#formalization-notes`):
1. In Proposition 3, the critical-item condition
   `∑_{j' = 1}^{j_i^* - 1} \bar{\beta}_{i\pi_{j'}} < 1 = ∑_{j' = 1}^{j_i^*} \bar{\beta}_{i\pi_{j'}}`
   uses `=` rather than `≤` on the inclusive prefix sum (and mixes 0-based `π_0` with 1-based sum
   bounds). `IsCriticalIndex` replaces `1 = ∑_{t ≤ k*} β_{π_t}` by `1 ≤ ∑_{t ≤ k*} β_{π_t}` on
   0-based `Fin n`.
2. In Proposition 4, Eqs. `(31)`–`(32)` double-count `η_j` whenever
   `β_j = xbar_j` ties with `min_k (1 - δ_{jk} xbar_k)`, Eq. `(33)` / `(A.17)` writes
   `δ_{ijk} μ'_{ijk}` instead of the transposed term `δ_{ikj} μ'_{ikj}` in the coefficient of `x_j`
   (violating cut validity), and Cut `(30)` strictly implies the repaired linear Cut `(33)` rather
   than being equivalent to it. `prop4MuPrime` enforces mutual exclusion
   `nspBeta u xbar j ≠ xbar j`, and `fractionalBendersCut` uses the transposed term
   `rankParam u k j * prop4MuPrime ... k j`.
-/

public section

namespace Papers.arxiv_2409_12436

/-! ### Ranking parameter and fractional upper-bound capacities -/

section RankingAndBeta

/-- Binary utility-ranking parameter equal to `1` if `u k > u j` and `0` otherwise. -/
noncomputable def rankParam {𝒥 : Type*} (u : 𝒥 → ℝ) (j k : 𝒥) : ℝ :=
  @ite ℝ (u k > u j) (Classical.propDecidable _) 1 0

lemma rankParam_def {𝒥 : Type*} (u : 𝒥 → ℝ) (j : 𝒥) :
    rankParam u j = fun k ↦ @ite ℝ (u k > u j) (Classical.propDecidable _) 1 0 := by
  ext k; simp only [rankParam]

@[simp, grind =]
lemma rankParam_apply {𝒥 : Type*} (u : 𝒥 → ℝ) (j k : 𝒥) :
    rankParam u j k = @ite ℝ (u k > u j) (Classical.propDecidable _) 1 0 := by
  simp only [rankParam]

/-- `rankParam u j k` is binary (`0` or `1`). -/
theorem isBinary_rankParam {𝒥 : Type*} (u : 𝒥 → ℝ) (j k : 𝒥) :
    Optimization.IsBinary (rankParam u j k) := by
  rw [rankParam_apply]; exact Optimization.isBinary_ite (u k > u j)

/-- `rankParam u j k` is nonnegative. -/
theorem rankParam_nonneg {𝒥 : Type*} (u : 𝒥 → ℝ) (j k : 𝒥) :
    0 ≤ rankParam u j k :=
  (isBinary_rankParam u j k).nonneg

/-- `rankParam u j k` is at most `1`. -/
theorem rankParam_le_one {𝒥 : Type*} (u : 𝒥 → ℝ) (j k : 𝒥) :
    rankParam u j k ≤ 1 :=
  (isBinary_rankParam u j k).le_one

/-- Comparing an option with itself gives `rankParam u j j = 0`. -/
theorem rankParam_self_eq_zero {𝒥 : Type*} (u : 𝒥 → ℝ) (j : 𝒥) :
    rankParam u j j = 0 := by
  rw [rankParam_apply, ite_eq_right (lt_irrefl (u j))]

/-- `rankParam u j k = 1` if and only if `u k > u j`. -/
theorem rankParam_eq_one_iff {𝒥 : Type*} (u : 𝒥 → ℝ) (j k : 𝒥) :
    rankParam u j k = 1 ↔ u k > u j := by
  rw [rankParam_apply]
  by_cases h : u k > u j
  · rw [ite_eq_left h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun h0 ↦ absurd h0 zero_ne_one, fun hk ↦ absurd hk h⟩

/-- `rankParam u j k = 0` if and only if `u k ≤ u j`. -/
theorem rankParam_eq_zero_iff {𝒥 : Type*} (u : 𝒥 → ℝ) (j k : 𝒥) :
    rankParam u j k = 0 ↔ u k ≤ u j := by
  rw [rankParam_apply]
  by_cases h : u k > u j
  · rw [ite_eq_left h]
    exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun hle ↦ absurd h (not_lt.mpr hle)⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

variable {𝒥 : Type*} [Fintype 𝒥]

/-- Fractional subproblem upper-bound capacity
`min (x j) (inf'_{k ∈ 𝒥} (1 - rankParam u j k * x k))`. -/
noncomputable def nspBeta (u x : 𝒥 → ℝ) (j : 𝒥) : ℝ :=
  min (x j) (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ fun k ↦ 1 - rankParam u j k * x k)

lemma nspBeta_def (u x : 𝒥 → ℝ) :
    nspBeta u x = fun j ↦
      min (x j) (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ fun k ↦ 1 - rankParam u j k * x k) := by
  ext j; simp only [nspBeta]

@[simp, grind =]
lemma nspBeta_apply (u x : 𝒥 → ℝ) (j : 𝒥) :
    nspBeta u x j =
      min (x j) (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ fun k ↦ 1 - rankParam u j k * x k) := by
  simp only [nspBeta]

/-- `nspBeta u x j` is bounded above by `x j`. -/
theorem nspBeta_le_x (u x : 𝒥 → ℝ) (j : 𝒥) : nspBeta u x j ≤ x j := by
  rw [nspBeta_apply]; exact min_le_left _ _

/-- `nspBeta u x j` is bounded above by `1 - rankParam u j k * x k` for every `k : 𝒥`. -/
theorem nspBeta_le_one_sub_rankParam_mul (u x : 𝒥 → ℝ) (j k : 𝒥) :
    nspBeta u x j ≤ 1 - rankParam u j k * x k := by
  rw [nspBeta_apply]
  exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))

/-- Lower-bound characterization of `nspBeta u x j`. -/
theorem le_nspBeta_iff (u x : 𝒥 → ℝ) (j : 𝒥) (a : ℝ) :
    a ≤ nspBeta u x j ↔ a ≤ x j ∧ ∀ k : 𝒥, a ≤ 1 - rankParam u j k * x k :=
  ⟨fun h ↦ ⟨h.trans (nspBeta_le_x u x j),
      fun k ↦ h.trans (nspBeta_le_one_sub_rankParam_mul u x j k)⟩,
    fun ⟨hx, hk⟩ ↦ by
      rw [nspBeta_apply]
      exact le_min hx (Finset.le_inf' _ _ fun k _ ↦ hk k)⟩

/-- Whenever `x ∈ [0, 1]^𝒥`, every capacity `nspBeta u x j` is nonnegative. -/
theorem nspBeta_nonneg {u x : 𝒥 → ℝ} (hx : Optimization.IsUnitIntervalVec x) (j : 𝒥) :
    0 ≤ nspBeta u x j := by
  refine (le_nspBeta_iff u x j 0).mpr ⟨(hx j).1, fun k ↦ ?_⟩
  have hmul : rankParam u j k * x k ≤ 1 := by
    calc rankParam u j k * x k ≤ 1 * 1 :=
          mul_le_mul (rankParam_le_one u j k) (hx k).2 (hx k).1 zero_le_one
      _ = 1 := one_mul 1
  linarith

/-- Every capacity `nspBeta u x j` is unconditionally at most `1`. -/
theorem nspBeta_le_one (u x : 𝒥 → ℝ) (j : 𝒥) : nspBeta u x j ≤ 1 := by
  have h := nspBeta_le_one_sub_rankParam_mul u x j j
  rw [rankParam_self_eq_zero, zero_mul, sub_zero] at h
  exact h

/-- `nspBeta u x j` equals either `x j` or `1 - rankParam u j k * x k` for some `k : 𝒥`. -/
theorem nspBeta_eq_x_or_exists_eq_one_sub (u x : 𝒥 → ℝ) (j : 𝒥) :
    nspBeta u x j = x j ∨ ∃ k : 𝒥, nspBeta u x j = 1 - rankParam u j k * x k := by
  rw [nspBeta_apply]
  rcases min_choice (x j)
      (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ fun k ↦ 1 - rankParam u j k * x k) with h | h
  · exact Or.inl h
  · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' ⟨j, Finset.mem_univ j⟩
      (fun k ↦ 1 - rankParam u j k * x k)
    exact Or.inr ⟨k, h.trans hk⟩

/-- Total capacity lower bound: for any `x ∈ [0, 1]^𝒥` with `1 ≤ ∑ j, x j`, the fractional
capacities satisfy `1 ≤ ∑ j, nspBeta u x j`. -/
theorem one_le_sum_nspBeta {u x : 𝒥 → ℝ} (hx : Optimization.IsUnitIntervalVec x)
    (hsum : 1 ≤ ∑ j : 𝒥, x j) : 1 ≤ ∑ j : 𝒥, nspBeta u x j := by
  classical
  by_cases hall : ∀ j : 𝒥, nspBeta u x j = x j
  · calc (1 : ℝ) ≤ ∑ j : 𝒥, x j := hsum
      _ = ∑ j : 𝒥, nspBeta u x j := Finset.sum_congr rfl fun j _ ↦ (hall j).symm
  · push Not at hall
    let B : Finset 𝒥 := Finset.univ.filter fun j ↦ nspBeta u x j ≠ x j
    obtain ⟨j₁, hj₁⟩ := hall
    have hB_ne : B.Nonempty := ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := Finset.exists_max_image B u hB_ne
    have hj₀_ne : nspBeta u x j₀ ≠ x j₀ := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_lt : nspBeta u x j₀ < x j₀ := lt_of_le_of_ne (nspBeta_le_x u x j₀) hj₀_ne
    obtain ⟨k₀, hk₀_eq⟩ := (nspBeta_eq_x_or_exists_eq_one_sub u x j₀).resolve_left hj₀_ne
    have hu_gt : u k₀ > u j₀ := by
      by_contra hle
      have h0 : rankParam u j₀ k₀ = 0 := (rankParam_eq_zero_iff u j₀ k₀).mpr (not_lt.mp hle)
      rw [h0, zero_mul, sub_zero] at hk₀_eq
      linarith [(hx j₀).2]
    have hrank1 : rankParam u j₀ k₀ = 1 := (rankParam_eq_one_iff u j₀ k₀).mpr hu_gt
    have hj₀_val : nspBeta u x j₀ = 1 - x k₀ := by rw [hk₀_eq, hrank1, one_mul]
    have hne : j₀ ≠ k₀ := fun heq ↦ lt_irrefl (u j₀) (heq ▸ hu_gt)
    have hk₀_notB : k₀ ∉ B := fun hmem ↦ not_le_of_gt hu_gt (hj₀_max k₀ hmem)
    have hk₀_val : nspBeta u x k₀ = x k₀ := by
      by_contra hne_x
      exact hk₀_notB (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hne_x⟩)
    have hpair : ∑ j ∈ ({j₀, k₀} : Finset 𝒥), nspBeta u x j = 1 := by
      rw [Finset.sum_pair hne, hj₀_val, hk₀_val]; ring
    calc (1 : ℝ) = ∑ j ∈ ({j₀, k₀} : Finset 𝒥), nspBeta u x j := hpair.symm
      _ ≤ ∑ j : 𝒥, nspBeta u x j :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ nspBeta_nonneg hx j

end RankingAndBeta

/-! ### Reformulated primal subproblem `[nSP_i]` and equivalence at binary decisions -/

section ReformulatedPrimal

variable {𝒥 : Type*} [Fintype 𝒥]

/-- Primal feasibility predicate for the reformulated fractional scenario subproblem `[nSP_i]`:
`∑ j, y j = 1`, `y j ≤ nspBeta u x j`, and `0 ≤ y j`. -/
def IsNSPFeasible (u x y : 𝒥 → ℝ) : Prop :=
  (∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ nspBeta u x j) ∧ (∀ j : 𝒥, 0 ≤ y j)

lemma isNSPFeasible_def (u x y : 𝒥 → ℝ) :
    IsNSPFeasible u x y =
      ((∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ nspBeta u x j) ∧ (∀ j : 𝒥, 0 ≤ y j)) := by
  simp only [IsNSPFeasible]

@[simp, grind =]
lemma isNSPFeasible_iff {u x y : 𝒥 → ℝ} :
    IsNSPFeasible u x y ↔
      (∑ j : 𝒥, y j = 1) ∧ (∀ j : 𝒥, y j ≤ nspBeta u x j) ∧ (∀ j : 𝒥, 0 ≤ y j) := Iff.rfl

/-- `[nSP_i]` feasibility coincides with box-sum feasibility over `Finset.univ` with capacities
`nspBeta u x` and unit load `1`. -/
theorem isNSPFeasible_iff_isBoxSumFeasible (u x y : 𝒥 → ℝ) :
    IsNSPFeasible u x y ↔ Optimization.IsBoxSumFeasible Finset.univ (nspBeta u x) 1 y := by
  rw [isNSPFeasible_iff, Optimization.isBoxSumFeasible_iff]
  constructor
  · rintro ⟨hsum, hle, hnn⟩
    exact ⟨fun j _ ↦ ⟨hnn j, hle j⟩, hsum⟩
  · rintro ⟨hbox, hsum⟩
    exact ⟨hsum, fun j ↦ (hbox j (Finset.mem_univ j)).2, fun j ↦ (hbox j (Finset.mem_univ j)).1⟩

/-- Exact feasibility characterization of `[nSP_i]` at `x ∈ [0, 1]^𝒥`: a feasible allocation
exists if and only if `1 ≤ ∑ j, nspBeta u x j`. -/
theorem exists_isNSPFeasible_iff {u x : 𝒥 → ℝ} (hx : Optimization.IsUnitIntervalVec x) :
    (∃ y : 𝒥 → ℝ, IsNSPFeasible u x y) ↔ 1 ≤ ∑ j : 𝒥, nspBeta u x j := by
  simp only [isNSPFeasible_iff_isBoxSumFeasible]
  rw [Optimization.exists_isBoxSumFeasible_iff (fun j _ ↦ nspBeta_nonneg hx j) 1]
  simp only [zero_le_one, true_and]

/-- `[nSP_i]` is feasible at every `x ∈ [0, 1]^𝒥` satisfying `1 ≤ ∑ j, x j`. -/
theorem exists_isNSPFeasible_of_one_le_sum {u x : 𝒥 → ℝ} (hx : Optimization.IsUnitIntervalVec x)
    (hsum : 1 ≤ ∑ j : 𝒥, x j) : ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y :=
  (exists_isNSPFeasible_iff hx).mpr (one_le_sum_nspBeta hx hsum)

/-- Optimal value `sSup {v | ∃ y, IsNSPFeasible u x y ∧ v = spObj r y}` of `[nSP_i]` at `x`. -/
noncomputable def nspOptVal (u r x : 𝒥 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y ∧ v = spObj r y}

lemma nspOptVal_def (u r : 𝒥 → ℝ) :
    nspOptVal u r = fun x ↦ sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y ∧ v = spObj r y} := by
  ext x; simp only [nspOptVal]

@[simp, grind =]
lemma nspOptVal_apply (u r x : 𝒥 → ℝ) :
    nspOptVal u r x = sSup {v : ℝ | ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y ∧ v = spObj r y} := by
  simp only [nspOptVal]

/-- Bridge to box-constrained linear minimization: whenever `x ∈ [0, 1]^𝒥` and
`1 ≤ ∑ j, nspBeta u x j`, `nspOptVal u r x` equals the negation of `boxMinCost` for costs `-r`. -/
theorem nspOptVal_eq_neg_boxMinCost {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {x : 𝒥 → ℝ}
    (hx : Optimization.IsUnitIntervalVec x) (hsum : 1 ≤ ∑ j : 𝒥, nspBeta u x j) :
    nspOptVal u r x =
      -Optimization.boxMinCost Finset.univ (fun j ↦ -r j) (nspBeta u x) 1 := by
  obtain ⟨y₀, hy₀_box, hy₀_cost⟩ := Optimization.exists_isBoxSumFeasible_cost_eq_boxMinCost
    (c := fun j ↦ -r j) (fun j _ ↦ nspBeta_nonneg hx j) zero_le_one hsum
  have hneg : ∀ y : 𝒥 → ℝ, ∑ j : 𝒥, (-r j) * y j = -spObj r y := fun y ↦ by
    rw [spObj_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hy₀_feas : IsNSPFeasible u x y₀ := (isNSPFeasible_iff_isBoxSumFeasible u x y₀).mpr hy₀_box
  have hy₀_obj : spObj r y₀ =
      -Optimization.boxMinCost Finset.univ (fun j ↦ -r j) (nspBeta u x) 1 := by
    linarith [hneg y₀, hy₀_cost]
  have hupper : ∀ v ∈ {v : ℝ | ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y ∧ v = spObj r y},
      v ≤ -Optimization.boxMinCost Finset.univ (fun j ↦ -r j) (nspBeta u x) 1 := by
    rintro v ⟨y, hy, rfl⟩
    have hle := Optimization.boxMinCost_le_sum_mul (c := fun j ↦ -r j)
      ((isNSPFeasible_iff_isBoxSumFeasible u x y).mp hy)
    linarith [hneg y]
  rw [nspOptVal_apply]
  exact le_antisymm
    (csSup_le ⟨_, y₀, hy₀_feas, hy₀_obj.symm⟩ hupper)
    (le_csSup ⟨_, hupper⟩ ⟨y₀, hy₀_feas, hy₀_obj.symm⟩)

/-- `[nSP_i]` is a relaxation of `[SP_i]` at every vector `x : 𝒥 → ℝ` (binary or fractional). -/
theorem IsSPFeasible.isNSPFeasible {u x y : 𝒥 → ℝ} (hSP : IsSPFeasible u x y) :
    IsNSPFeasible u x y := by
  obtain ⟨hy_sum, hy_le_x, hy_pref, hy_nn⟩ := isSPFeasible_iff.mp hSP
  refine isNSPFeasible_iff.mpr ⟨hy_sum, fun j ↦ (le_nspBeta_iff u x j (y j)).mpr ⟨hy_le_x j, ?_⟩,
    hy_nn⟩
  intro k
  by_cases hgt : u k > u j
  · have hrank1 : rankParam u j k = 1 := (rankParam_eq_one_iff u j k).mpr hgt
    have hj_mem :
        j ∈ @Finset.filter 𝒥 (fun j' ↦ u j' < u k) (Classical.decPred _) Finset.univ := by
      simp [hgt]
    have hle_sum :
        y j ≤ ∑ j' ∈ @Finset.filter 𝒥 (fun j' ↦ u j' < u k) (Classical.decPred _) Finset.univ,
          y j' :=
      Finset.single_le_sum (f := y) (fun j' _ ↦ hy_nn j') hj_mem
    rw [hrank1, one_mul]
    linarith [hy_pref k]
  · have hrank0 : rankParam u j k = 0 := (rankParam_eq_zero_iff u j k).mpr (not_lt.mp hgt)
    have hle1 : y j ≤ 1 := by
      calc y j ≤ ∑ j' : 𝒥, y j' := Finset.single_le_sum (fun j' _ ↦ hy_nn j') (Finset.mem_univ j)
        _ = 1 := hy_sum
    rw [hrank0, zero_mul, sub_zero]
    exact hle1

/-- Optimal value relaxation at arbitrary `x : 𝒥 → ℝ`: whenever `[SP_i]` is feasible,
`spOptVal u r x ≤ nspOptVal u r x`. -/
theorem spOptVal_le_nspOptVal {u r x : 𝒥 → ℝ} (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible u x y) :
    spOptVal u r x ≤ nspOptVal u r x := by
  obtain ⟨y₀, hy₀⟩ := hSP
  have hne : {v : ℝ | ∃ y : 𝒥 → ℝ, IsSPFeasible u x y ∧ v = spObj r y}.Nonempty :=
    ⟨spObj r y₀, y₀, hy₀, rfl⟩
  have hbdd : BddAbove {v : ℝ | ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y ∧ v = spObj r y} := by
    refine ⟨∑ j : 𝒥, |r j|, ?_⟩
    rintro v ⟨y, hy, rfl⟩
    obtain ⟨hy_sum, _, hy_nn⟩ := isNSPFeasible_iff.mp hy
    rw [spObj_apply]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hy1 : y j ≤ 1 :=
      (Finset.single_le_sum (fun j' _ ↦ hy_nn j') (Finset.mem_univ j)).trans_eq hy_sum
    calc r j * y j ≤ |r j| * y j := mul_le_mul_of_nonneg_right (le_abs_self (r j)) (hy_nn j)
      _ ≤ |r j| * 1 := mul_le_mul_of_nonneg_left hy1 (abs_nonneg (r j))
      _ = |r j| := mul_one |r j|
  rw [spOptVal_apply, nspOptVal_apply]
  refine csSup_le_csSup hbdd hne ?_
  rintro v ⟨y, hy, rfl⟩
  exact ⟨y, hy.isNSPFeasible, rfl⟩

/-- Feasibility equivalence at binary decisions: when `x ∈ {0, 1}^𝒥`, `[nSP_i]` and `[SP_i]`
have the exact same feasible set. -/
theorem prop2_isNSPFeasible_iff_isSPFeasible {u x y : 𝒥 → ℝ}
    (hx_bin : Optimization.IsBinaryVec x) :
    IsNSPFeasible u x y ↔ IsSPFeasible u x y := by
  refine ⟨fun hNSP ↦ ?_, IsSPFeasible.isNSPFeasible⟩
  obtain ⟨hy_sum, hy_le_beta, hy_nn⟩ := isNSPFeasible_iff.mp hNSP
  refine isSPFeasible_iff.mpr ⟨hy_sum, fun j ↦ (hy_le_beta j).trans (nspBeta_le_x u x j),
    fun k ↦ ?_, hy_nn⟩
  rcases Optimization.isBinary_iff (x k) |>.mp (hx_bin k) with h0 | h1
  · rw [h0, add_zero]
    exact (Finset.sum_le_univ_sum_of_nonneg hy_nn).trans_eq hy_sum
  · have hsum0 :
        ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u j < u k) (Classical.decPred _) Finset.univ, y j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hrank1 : rankParam u j k = 1 := (rankParam_eq_one_iff u j k).mpr hj
      have hle0 : y j ≤ 0 := by
        have h := (hy_le_beta j).trans (nspBeta_le_one_sub_rankParam_mul u x j k)
        rw [hrank1, h1] at h
        linarith
      exact le_antisymm hle0 (hy_nn j)
    rw [hsum0, h1, zero_add]

/-- Optimal value equivalence at binary decisions: for every binary `x ∈ {0, 1}^𝒥`,
`nspOptVal u r x = spOptVal u r x`. -/
theorem prop2_nspOptVal_eq_spOptVal {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {x : 𝒥 → ℝ}
    (hx_bin : Optimization.IsBinaryVec x) :
    nspOptVal u r x = spOptVal u r x := by
  rw [nspOptVal_apply, spOptVal_apply]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, prop2_isNSPFeasible_iff_isSPFeasible hx_bin]

end ReformulatedPrimal

/-! ### Reformulated dual subproblem `[nDSP_i]` and analytical knapsack duality -/

section ReformulatedDual

/-- Feasibility predicate for the reformulated dual subproblem `[nDSP_i]`:
`r j - lam' - eta j ≤ 0` and `0 ≤ eta j` for every `j : 𝒥`. -/
def IsNDSPFeasible {𝒥 : Type*} (r : 𝒥 → ℝ) (lam' : ℝ) (eta : 𝒥 → ℝ) : Prop :=
  (∀ j : 𝒥, r j - lam' - eta j ≤ 0) ∧ (∀ j : 𝒥, 0 ≤ eta j)

lemma isNDSPFeasible_def {𝒥 : Type*} (r : 𝒥 → ℝ) (lam' : ℝ) (eta : 𝒥 → ℝ) :
    IsNDSPFeasible r lam' eta = ((∀ j : 𝒥, r j - lam' - eta j ≤ 0) ∧ (∀ j : 𝒥, 0 ≤ eta j)) := by
  simp only [IsNDSPFeasible]

@[simp, grind =]
lemma isNDSPFeasible_iff {𝒥 : Type*} {r : 𝒥 → ℝ} {lam' : ℝ} {eta : 𝒥 → ℝ} :
    IsNDSPFeasible r lam' eta ↔ (∀ j : 𝒥, r j - lam' - eta j ≤ 0) ∧ (∀ j : 𝒥, 0 ≤ eta j) :=
  Iff.rfl

/-- `[nDSP_i]` is unconditionally feasible for any reward vector `r`. -/
theorem exists_isNDSPFeasible {𝒥 : Type*} (r : 𝒥 → ℝ) :
    ∃ (lam' : ℝ) (eta : 𝒥 → ℝ), IsNDSPFeasible r lam' eta :=
  ⟨0, fun j ↦ max (r j) 0,
    isNDSPFeasible_iff.mpr ⟨fun j ↦ by linarith [le_max_left (r j) 0], fun j ↦ le_max_right _ 0⟩⟩

/-- Analytical dual scalar multiplier `r jStar` for `[nDSP_i]`. -/
def prop3Lam {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar : 𝒥) : ℝ := r jStar

lemma prop3Lam_def {𝒥 : Type*} (r : 𝒥 → ℝ) : prop3Lam r = fun jStar ↦ r jStar := by
  ext jStar; simp only [prop3Lam]

@[simp, grind =]
lemma prop3Lam_apply {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar : 𝒥) : prop3Lam r jStar = r jStar := by
  simp only [prop3Lam]

/-- Analytical dual multiplier vector `max (r j - r jStar) 0` for `[nDSP_i]`. -/
noncomputable def prop3Eta {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar j : 𝒥) : ℝ :=
  max (r j - r jStar) 0

lemma prop3Eta_def {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar : 𝒥) :
    prop3Eta r jStar = fun j ↦ max (r j - r jStar) 0 := by
  ext j; simp only [prop3Eta]

@[simp, grind =]
lemma prop3Eta_apply {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar j : 𝒥) :
    prop3Eta r jStar j = max (r j - r jStar) 0 := by
  simp only [prop3Eta]

/-- Every coordinate of `prop3Eta r jStar` is nonnegative. -/
theorem prop3Eta_nonneg {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar j : 𝒥) :
    0 ≤ prop3Eta r jStar j := by
  rw [prop3Eta_apply]; exact le_max_right _ 0

/-- The analytical pair `(prop3Lam r jStar, prop3Eta r jStar)` is feasible for `[nDSP_i]`. -/
theorem prop3_isNDSPFeasible {𝒥 : Type*} (r : 𝒥 → ℝ) (jStar : 𝒥) :
    IsNDSPFeasible r (prop3Lam r jStar) (prop3Eta r jStar) := by
  refine isNDSPFeasible_iff.mpr ⟨fun j ↦ ?_, fun j ↦ prop3Eta_nonneg r jStar j⟩
  rw [prop3Lam_apply, prop3Eta_apply]
  linarith [le_max_left (r j - r jStar) 0]

/-- Repaired critical-item predicate for a descending ordering `π : Fin n ≃ 𝒥` and capacity vector
`beta`: the strict prefix sum before `kStar` is strictly below `1`, while the inclusive prefix sum
up to `kStar` is at least `1`. -/
def IsCriticalIndex {𝒥 : Type*} {n : ℕ} (π : Fin n ≃ 𝒥) (beta : 𝒥 → ℝ) (kStar : Fin n) : Prop :=
  (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t)) < 1 ∧
    1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t ≤ kStar), beta (π t)

lemma isCriticalIndex_def {𝒥 : Type*} {n : ℕ} (π : Fin n ≃ 𝒥) (beta : 𝒥 → ℝ) (kStar : Fin n) :
    IsCriticalIndex π beta kStar =
      ((∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t)) < 1 ∧
        1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t ≤ kStar), beta (π t)) := by
  simp only [IsCriticalIndex]

@[simp, grind =]
lemma isCriticalIndex_iff {𝒥 : Type*} {n : ℕ} {π : Fin n ≃ 𝒥} {beta : 𝒥 → ℝ} {kStar : Fin n} :
    IsCriticalIndex π beta kStar ↔
      (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t)) < 1 ∧
      1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t ≤ kStar), beta (π t) := Iff.rfl

/-- Primal fractional-knapsack allocation induced by ordering `π : Fin n ≃ 𝒥` and critical index
`kStar`: saturates items before `kStar`, assigns the residual weight to `π kStar`, and sets later
items to `0`. -/
def prop3PrimalY {𝒥 : Type*} {n : ℕ} (π : Fin n ≃ 𝒥) (beta : 𝒥 → ℝ) (kStar : Fin n)
    (j : 𝒥) : ℝ :=
  if π.symm j < kStar then beta j
  else if π.symm j = kStar then
    1 - ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t)
  else 0

lemma prop3PrimalY_def {𝒥 : Type*} {n : ℕ} (π : Fin n ≃ 𝒥) (beta : 𝒥 → ℝ) (kStar : Fin n) :
    prop3PrimalY π beta kStar = fun j ↦
      if π.symm j < kStar then beta j
      else if π.symm j = kStar then
        1 - ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t)
      else 0 := by
  ext j; simp only [prop3PrimalY]

@[simp, grind =]
lemma prop3PrimalY_apply {𝒥 : Type*} {n : ℕ} (π : Fin n ≃ 𝒥) (beta : 𝒥 → ℝ) (kStar : Fin n)
    (j : 𝒥) :
    prop3PrimalY π beta kStar j =
      if π.symm j < kStar then beta j
      else if π.symm j = kStar then
        1 - ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t)
      else 0 := by
  simp only [prop3PrimalY]

/-- Complementary slackness between `prop3Eta` and `prop3PrimalY` under any antitone reward
ordering `π`. -/
theorem prop3_complementary_slackness {𝒥 : Type*} {n : ℕ} (π : Fin n ≃ 𝒥) {r : 𝒥 → ℝ}
    (beta : 𝒥 → ℝ) (kStar : Fin n) (hAnti : Antitone (r ∘ π)) (j : 𝒥) :
    prop3Eta r (π kStar) j * (beta j - prop3PrimalY π beta kStar j) = 0 := by
  by_cases hlt : π.symm j < kStar
  · rw [prop3PrimalY_apply, ite_eq_left hlt, sub_self, mul_zero]
  · have hle : r j ≤ r (π kStar) := by
      have h := hAnti (le_of_not_gt hlt)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
    rw [prop3Eta_apply, max_eq_right (sub_nonpos.mpr hle), zero_mul]

variable {𝒥 : Type*} [Fintype 𝒥]

/-- Objective `lam' + ∑ j, eta j * beta j` of `[nDSP_i]`. -/
def ndspObj (beta : 𝒥 → ℝ) (lam' : ℝ) (eta : 𝒥 → ℝ) : ℝ :=
  lam' + ∑ j : 𝒥, eta j * beta j

lemma ndspObj_def (beta : 𝒥 → ℝ) (lam' : ℝ) :
    ndspObj beta lam' = fun eta ↦ lam' + ∑ j : 𝒥, eta j * beta j := by
  ext eta; simp only [ndspObj]

@[simp, grind =]
lemma ndspObj_apply (beta : 𝒥 → ℝ) (lam' : ℝ) (eta : 𝒥 → ℝ) :
    ndspObj beta lam' eta = lam' + ∑ j : 𝒥, eta j * beta j := by
  simp only [ndspObj]

/-- Optimal value `sInf {v | ∃ lam' eta, IsNDSPFeasible r lam' eta ∧ v = ndspObj beta lam' eta}`
of `[nDSP_i]`. -/
noncomputable def ndspOptVal (r beta : 𝒥 → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (lam' : ℝ) (eta : 𝒥 → ℝ), IsNDSPFeasible r lam' eta ∧ v = ndspObj beta lam' eta}

lemma ndspOptVal_def (r : 𝒥 → ℝ) :
    ndspOptVal r = fun beta ↦
      sInf {v : ℝ | ∃ (lam' : ℝ) (eta : 𝒥 → ℝ),
        IsNDSPFeasible r lam' eta ∧ v = ndspObj beta lam' eta} := by
  ext beta; simp only [ndspOptVal]

@[simp, grind =]
lemma ndspOptVal_apply (r beta : 𝒥 → ℝ) :
    ndspOptVal r beta =
      sInf {v : ℝ | ∃ (lam' : ℝ) (eta : 𝒥 → ℝ),
        IsNDSPFeasible r lam' eta ∧ v = ndspObj beta lam' eta} := by
  simp only [ndspOptVal]

/-- Bridge between `[nDSP_i]` objectives with optimal `eta j = max (r j - lam') 0` and supporting
lines `Optimization.boxMinLine` for negated rewards. -/
theorem ndspObj_eq_neg_boxMinLine (r beta : 𝒥 → ℝ) (lam' : ℝ) :
    ndspObj beta lam' (fun j ↦ max (r j - lam') 0) =
      -Optimization.boxMinLine Finset.univ (fun j ↦ -r j) beta (-lam') 1 := by
  rw [ndspObj_apply, Optimization.boxMinLine_def]
  have hsum : ∑ j : 𝒥, max (r j - lam') 0 * beta j =
      ∑ j : 𝒥, max 0 (-lam' - -r j) * beta j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [max_comm]; congr 2; ring
  rw [hsum]; ring

/-- Weak LP duality for box-sum feasible allocations against `[nDSP_i]`. -/
theorem spObj_le_ndspObj_of_isBoxSumFeasible {r beta y : 𝒥 → ℝ} {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hBox : Optimization.IsBoxSumFeasible Finset.univ beta 1 y)
    (hNDSP : IsNDSPFeasible r lam' eta) :
    spObj r y ≤ ndspObj beta lam' eta := by
  obtain ⟨hstat, heta_nn⟩ := isNDSPFeasible_iff.mp hNDSP
  have h1 : spObj r y ≤ ∑ j : 𝒥, (lam' + eta j) * y j := by
    rw [spObj_apply]
    refine Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (by linarith [hstat j]) (hBox.nonneg (Finset.mem_univ j))
  have h2 : ∑ j : 𝒥, (lam' + eta j) * y j = lam' * (∑ j : 𝒥, y j) + ∑ j : 𝒥, eta j * y j := by
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h3 : ∑ j : 𝒥, eta j * y j ≤ ∑ j : 𝒥, eta j * beta j :=
    Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hBox.le_cap (Finset.mem_univ j)) (heta_nn j)
  rw [hBox.sum_eq, mul_one] at h2
  rw [ndspObj_apply]
  linarith

/-- Weak LP duality between `[nSP_i]` and `[nDSP_i]`. -/
theorem spObj_le_ndspObj_of_isNSPFeasible {u r x y : 𝒥 → ℝ} {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hNSP : IsNSPFeasible u x y) (hNDSP : IsNDSPFeasible r lam' eta) :
    spObj r y ≤ ndspObj (nspBeta u x) lam' eta :=
  spObj_le_ndspObj_of_isBoxSumFeasible ((isNSPFeasible_iff_isBoxSumFeasible u x y).mp hNSP) hNDSP

/-- Weak LP duality between the original primal subproblem `[SP_i]` and `[nDSP_i]`. -/
theorem spObj_le_ndspObj_of_isSPFeasible {u r x y : 𝒥 → ℝ} {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hSP : IsSPFeasible u x y) (hNDSP : IsNDSPFeasible r lam' eta) :
    spObj r y ≤ ndspObj (nspBeta u x) lam' eta :=
  spObj_le_ndspObj_of_isNSPFeasible hSP.isNSPFeasible hNDSP

/-- Weak duality upper bound on `nspOptVal u r x` from any `[nDSP_i]`-feasible dual pair. -/
theorem nspOptVal_le_ndspObj {u r x : 𝒥 → ℝ} {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hNSP : ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y) (hNDSP : IsNDSPFeasible r lam' eta) :
    nspOptVal u r x ≤ ndspObj (nspBeta u x) lam' eta := by
  obtain ⟨y₀, hy₀⟩ := hNSP
  rw [nspOptVal_apply]
  refine csSup_le ⟨spObj r y₀, y₀, hy₀, rfl⟩ ?_
  rintro v ⟨y, hy, rfl⟩
  exact spObj_le_ndspObj_of_isNSPFeasible hy hNDSP

/-- Weak duality upper bound on `spOptVal u r x` from any `[nDSP_i]`-feasible dual pair. -/
theorem spOptVal_le_ndspObj {u r x : 𝒥 → ℝ} {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible u x y) (hNDSP : IsNDSPFeasible r lam' eta) :
    spOptVal u r x ≤ ndspObj (nspBeta u x) lam' eta := by
  obtain ⟨y₀, hy₀⟩ := hSP
  rw [spOptVal_apply]
  refine csSup_le ⟨spObj r y₀, y₀, hy₀, rfl⟩ ?_
  rintro v ⟨y, hy, rfl⟩
  exact spObj_le_ndspObj_of_isSPFeasible hy hNDSP

/-- Weak LP duality between optimal values of `[nSP_i]` and `[nDSP_i]`. -/
theorem nspOptVal_le_ndspOptVal {u r x : 𝒥 → ℝ} (hNSP : ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y) :
    nspOptVal u r x ≤ ndspOptVal r (nspBeta u x) := by
  obtain ⟨lam₀, eta₀, hNDSP₀⟩ := exists_isNDSPFeasible r
  rw [ndspOptVal_apply]
  refine le_csInf ⟨ndspObj (nspBeta u x) lam₀ eta₀, lam₀, eta₀, hNDSP₀, rfl⟩ ?_
  rintro v ⟨lam', eta, hFeas, rfl⟩
  exact nspOptVal_le_ndspObj hNSP hFeas

private lemma sum_filter_le_eq_add_filter_lt {n : ℕ} (f : Fin n → ℝ) (kStar : Fin n) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t ≤ kStar), f t =
      f kStar + ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), f t := by
  have hset : Finset.univ.filter (fun t : Fin n ↦ t ≤ kStar) =
      insert kStar (Finset.univ.filter (fun t : Fin n ↦ t < kStar)) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
  have hnot : kStar ∉ Finset.univ.filter (fun t : Fin n ↦ t < kStar) := by simp
  rw [hset, Finset.sum_insert hnot]

/-- Existence and uniqueness of the critical index under nonnegative capacities summing to at
least `1`. -/
theorem existsUnique_isCriticalIndex {n : ℕ} (π : Fin n ≃ 𝒥) {beta : 𝒥 → ℝ}
    (hbeta : ∀ j : 𝒥, 0 ≤ beta j) (hsum : 1 ≤ ∑ j : 𝒥, beta j) :
    ∃! kStar : Fin n, IsCriticalIndex π beta kStar := by
  classical
  have hpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hsum0 : ∑ j : 𝒥, beta j = 0 := by
      rw [← Equiv.sum_comp π beta]; simp
    linarith
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦
    1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t ≤ k), beta (π t)
  let kMax : Fin n := ⟨n - 1, by omega⟩
  have hkMax_mem : kMax ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ kMax, ?_⟩
    have hall : Finset.univ.filter (fun t : Fin n ↦ t ≤ kMax) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, kMax]
      omega
    rw [hall, Equiv.sum_comp π beta]
    exact hsum
  have hS_ne : S.Nonempty := ⟨kMax, hkMax_mem⟩
  let kStar : Fin n := S.min' hS_ne
  have hkStar_mem : kStar ∈ S := Finset.min'_mem S hS_ne
  have hkStar_ge : 1 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t ≤ kStar), beta (π t) :=
    (Finset.mem_filter.mp hkStar_mem).2
  have hkStar_lt : (∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t)) < 1 := by
    by_cases hval : kStar.val = 0
    · have hempty : Finset.univ.filter (fun t : Fin n ↦ t < kStar) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Fin.lt_def]
        omega
      rw [hempty, Finset.sum_empty]; norm_num
    · let kPrev : Fin n := ⟨kStar.val - 1, by omega⟩
      have hkPrev_lt : kPrev < kStar := by simp only [Fin.lt_def, kPrev]; omega
      have hkPrev_notS : kPrev ∉ S := fun hm ↦
        not_le_of_gt hkPrev_lt (Finset.min'_le S kPrev hm)
      have hfilt : Finset.univ.filter (fun t : Fin n ↦ t < kStar) =
          Finset.univ.filter (fun t : Fin n ↦ t ≤ kPrev) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def, kPrev]
        omega
      rw [hfilt]
      by_contra hge
      push Not at hge
      exact hkPrev_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ kPrev, hge⟩)
  refine ⟨kStar, isCriticalIndex_iff.mpr ⟨hkStar_lt, hkStar_ge⟩, fun k hk ↦ ?_⟩
  obtain ⟨hk_lt, hk_ge⟩ := isCriticalIndex_iff.mp hk
  rcases lt_trichotomy k kStar with hlt | rfl | hgt
  · have hsub : Finset.univ.filter (fun t : Fin n ↦ t ≤ k) ⊆
        Finset.univ.filter (fun t : Fin n ↦ t < kStar) := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, lt_of_le_of_lt (Finset.mem_filter.mp ht).2 hlt⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hbeta (π t)
    linarith
  · rfl
  · have hsub : Finset.univ.filter (fun t : Fin n ↦ t ≤ kStar) ⊆
        Finset.univ.filter (fun t : Fin n ↦ t < k) := fun t ht ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ t, lt_of_le_of_lt (Finset.mem_filter.mp ht).2 hgt⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ ↦ hbeta (π t)
    linarith

/-- Under a strictly descending reward ordering `StrictAnti (r ∘ π)`, `prop3PrimalY` matches the
strict upper-level set construction on `{j : r j > r (π kStar)}`. -/
theorem prop3PrimalY_eq_strict_set {n : ℕ} (π : Fin n ≃ 𝒥) {r : 𝒥 → ℝ} (beta : 𝒥 → ℝ)
    (kStar : Fin n) (hStrict : StrictAnti (r ∘ π)) (j : 𝒥) :
    prop3PrimalY π beta kStar j =
      @ite ℝ (r j > r (π kStar)) (Classical.propDecidable _) (beta j)
        (@ite ℝ (j = π kStar) (Classical.propDecidable _)
          (1 - ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ r k > r (π kStar))
            (Classical.decPred _) Finset.univ, beta k)
          0) := by
  have hlt_iff : ∀ k : 𝒥, π.symm k < kStar ↔ r k > r (π kStar) := fun k ↦ by
    have h := (hStrict.lt_iff_gt (a := kStar) (b := π.symm k)).symm
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  have hsum_eq :
      ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t) =
        ∑ k ∈ @Finset.filter 𝒥 (fun k ↦ r k > r (π kStar))
          (Classical.decPred _) Finset.univ, beta k := by
    refine Finset.sum_bij (fun t _ ↦ π t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
      (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hStrict ht
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨π.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt_iff k).mpr hk⟩,
        π.apply_symm_apply k⟩
  rw [prop3PrimalY_apply, hsum_eq]
  by_cases h1 : π.symm j < kStar
  · rw [ite_eq_left h1, ite_eq_left ((hlt_iff j).mp h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun hgt ↦ h1 ((hlt_iff j).mpr hgt))]
    by_cases h2 : π.symm j = kStar
    · rw [ite_eq_left h2, ite_eq_left (π.symm_apply_eq.mp h2)]
    · rw [ite_eq_right h2, ite_eq_right (fun heq ↦ h2 (π.symm_apply_eq.mpr heq))]

private lemma sum_prop3PrimalY {n : ℕ} (π : Fin n ≃ 𝒥) (beta : 𝒥 → ℝ) (kStar : Fin n) :
    ∑ j : 𝒥, prop3PrimalY π beta kStar j = 1 := by
  let R : ℝ := 1 - ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ t < kStar), beta (π t)
  rw [← Equiv.sum_comp π (prop3PrimalY π beta kStar)]
  have hterm : ∀ t : Fin n, prop3PrimalY π beta kStar (π t) =
      (if t < kStar then beta (π t) else 0) + (if t = kStar then R else 0) := fun t ↦ by
    rw [prop3PrimalY_apply, π.symm_apply_apply]
    by_cases hlt : t < kStar
    · rw [ite_eq_left hlt, ite_eq_left hlt, ite_eq_right (ne_of_lt hlt), add_zero]
    · rw [ite_eq_right hlt, ite_eq_right hlt, zero_add]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ kStar)]
  dsimp only [R]; ring

/-- Primal feasibility of `prop3PrimalY` as a box-sum allocation for unit load `1`. -/
theorem prop3_primal_feasible {n : ℕ} (π : Fin n ≃ 𝒥) {beta : 𝒥 → ℝ} {kStar : Fin n}
    (hbeta : ∀ j : 𝒥, 0 ≤ beta j) (hcrit : IsCriticalIndex π beta kStar) :
    Optimization.IsBoxSumFeasible Finset.univ beta 1 (prop3PrimalY π beta kStar) := by
  obtain ⟨hlt, hge⟩ := isCriticalIndex_iff.mp hcrit
  have hsplit := sum_filter_le_eq_add_filter_lt (fun t ↦ beta (π t)) kStar
  refine (Optimization.isBoxSumFeasible_iff Finset.univ beta 1 _).mpr
    ⟨fun j _ ↦ ?_, sum_prop3PrimalY π beta kStar⟩
  rw [prop3PrimalY_apply]
  by_cases h1 : π.symm j < kStar
  · rw [ite_eq_left h1]; exact ⟨hbeta j, le_rfl⟩
  · rw [ite_eq_right h1]
    by_cases h2 : π.symm j = kStar
    · rw [ite_eq_left h2]
      have hj : j = π kStar := π.symm_apply_eq.mp h2
      rw [hj]
      exact ⟨by linarith, by linarith⟩
    · rw [ite_eq_right h2]; exact ⟨le_rfl, hbeta j⟩

/-- Primal-dual objective equality for `(prop3Lam, prop3Eta)` and `prop3PrimalY` under any
antitone reward ordering `π`. -/
theorem prop3_ndspObj_eq_spObj {n : ℕ} (π : Fin n ≃ 𝒥) {r : 𝒥 → ℝ} (beta : 𝒥 → ℝ)
    (kStar : Fin n) (hAnti : Antitone (r ∘ π)) :
    ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) =
      spObj r (prop3PrimalY π beta kStar) := by
  let y := prop3PrimalY π beta kStar
  have hcs_dual : ∀ j : 𝒥, prop3Eta r (π kStar) j * (beta j - y j) = 0 :=
    prop3_complementary_slackness π beta kStar hAnti
  have hcs_primal : ∀ j : 𝒥, (r j - prop3Lam r (π kStar) - prop3Eta r (π kStar) j) * y j = 0 := by
    intro j
    by_cases hle : π.symm j ≤ kStar
    · have hr : r (π kStar) ≤ r j := by
        have h := hAnti hle
        simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
      rw [prop3Lam_apply, prop3Eta_apply, max_eq_left (sub_nonneg.mpr hr)]
      ring
    · have h1 : ¬ (π.symm j < kStar) := fun h ↦ hle h.le
      have h2 : π.symm j ≠ kStar := fun h ↦ hle h.le
      have hy0 : y j = 0 := by
        dsimp only [y]; rw [prop3PrimalY_apply, ite_eq_right h1, ite_eq_right h2]
      rw [hy0, mul_zero]
  have hdiff : ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) - spObj r y =
      ∑ j : 𝒥, (prop3Eta r (π kStar) j * (beta j - y j) -
        (r j - prop3Lam r (π kStar) - prop3Eta r (π kStar) j) * y j) := by
    rw [ndspObj_apply, spObj_apply]
    have hlam : prop3Lam r (π kStar) = ∑ j : 𝒥, prop3Lam r (π kStar) * y j := by
      rw [← Finset.mul_sum, sum_prop3PrimalY π beta kStar, mul_one]
    conv_lhs => rw [hlam]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hzero : ∑ j : 𝒥, (prop3Eta r (π kStar) j * (beta j - y j) -
      (r j - prop3Lam r (π kStar) - prop3Eta r (π kStar) j) * y j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hcs_dual j, hcs_primal j, sub_zero]
  linarith

/-- Analytical optimality of `(prop3Lam, prop3Eta)` for `[nDSP_i]` and identity with negated
`boxMinCost` under any antitone reward ordering `π`, nonnegative capacities `beta`, and critical
index `kStar`. -/
theorem prop3_ndsp_optimal {n : ℕ} (π : Fin n ≃ 𝒥) {r beta : 𝒥 → ℝ} {kStar : Fin n}
    (hAnti : Antitone (r ∘ π)) (hbeta : ∀ j : 𝒥, 0 ≤ beta j)
    (hcrit : IsCriticalIndex π beta kStar) :
    IsNDSPFeasible r (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) ∧
      ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) =
        spObj r (prop3PrimalY π beta kStar) ∧
      (∀ (lam' : ℝ) (eta : 𝒥 → ℝ), IsNDSPFeasible r lam' eta →
        ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) ≤ ndspObj beta lam' eta) ∧
      ndspOptVal r beta = ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) ∧
      ndspOptVal r beta = -Optimization.boxMinCost Finset.univ (fun j ↦ -r j) beta 1 := by
  have hfeas := prop3_isNDSPFeasible r (π kStar)
  have hbox := prop3_primal_feasible π hbeta hcrit
  have heq := prop3_ndspObj_eq_spObj π beta kStar hAnti
  have hmin : ∀ (lam' : ℝ) (eta : 𝒥 → ℝ), IsNDSPFeasible r lam' eta →
      ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) ≤ ndspObj beta lam' eta :=
    fun _ _ hNDSP ↦ heq ▸ spObj_le_ndspObj_of_isBoxSumFeasible hbox hNDSP
  have hopt : ndspOptVal r beta = ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) := by
    rw [ndspOptVal_apply]
    have hmem : ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) ∈
        {v : ℝ | ∃ (lam' : ℝ) (eta : 𝒥 → ℝ),
          IsNDSPFeasible r lam' eta ∧ v = ndspObj beta lam' eta} :=
      ⟨prop3Lam r (π kStar), prop3Eta r (π kStar), hfeas, rfl⟩
    have hlb : ∀ v ∈ {v : ℝ | ∃ (lam' : ℝ) (eta : 𝒥 → ℝ),
        IsNDSPFeasible r lam' eta ∧ v = ndspObj beta lam' eta},
        ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) ≤ v := by
      rintro v ⟨lam', eta, hFeas, rfl⟩; exact hmin lam' eta hFeas
    exact le_antisymm (csInf_le ⟨_, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)
  have hbox_eq : ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) =
      -Optimization.boxMinCost Finset.univ (fun j ↦ -r j) beta 1 := by
    have hneg_y : ∑ j : 𝒥, (-r j) * prop3PrimalY π beta kStar j =
        -spObj r (prop3PrimalY π beta kStar) := by
      rw [spObj_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hle1 : ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) ≤
        -Optimization.boxMinCost Finset.univ (fun j ↦ -r j) beta 1 := by
      have h := Optimization.boxMinCost_le_sum_mul (c := fun j ↦ -r j) hbox
      linarith
    have hle2 : -Optimization.boxMinCost Finset.univ (fun j ↦ -r j) beta 1 ≤
        ndspObj beta (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) := by
      have hline := Optimization.boxMinLine_le_boxMinCost_of_mem_Icc (c := fun j ↦ -r j)
        (fun j _ ↦ hbeta j) zero_le_one hbox.load_le_sum_cap (-prop3Lam r (π kStar))
      have hbridge := ndspObj_eq_neg_boxMinLine r beta (prop3Lam r (π kStar))
      have heta_eq : (fun j ↦ max (r j - prop3Lam r (π kStar)) 0) = prop3Eta r (π kStar) := by
        ext j; rw [prop3Lam_apply, prop3Eta_apply]
      rw [heta_eq] at hbridge
      linarith
    exact le_antisymm hle1 hle2
  exact ⟨hfeas, heq, hmin, hopt, hopt.trans hbox_eq⟩

/-- Strong LP duality between `[nDSP_i]` and `[nSP_i]` at every `x ∈ [0, 1]^𝒥` with
`1 ≤ ∑ j, nspBeta u x j`. -/
theorem prop3_strong_duality {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) {x : 𝒥 → ℝ}
    (hx : Optimization.IsUnitIntervalVec x) (hsum : 1 ≤ ∑ j : 𝒥, nspBeta u x j) :
    ndspOptVal r (nspBeta u x) = nspOptVal u r x := by
  have huniv_ne : (Finset.univ : Finset 𝒥).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ j : 𝒥, nspBeta u x j = 0 := by rw [hempty, Finset.sum_empty]
    linarith
  obtain ⟨j₀, _, hj₀⟩ :=
    Optimization.exists_boxMinCost_eq huniv_ne (fun j ↦ -r j) (nspBeta u x) 1
  have hbridge := ndspObj_eq_neg_boxMinLine r (nspBeta u x) (r j₀)
  have heta_eq : (fun j ↦ max (r j - r j₀) 0) = prop3Eta r j₀ := by
    ext j; rw [prop3Eta_apply]
  rw [heta_eq] at hbridge
  have hval : ndspObj (nspBeta u x) (prop3Lam r j₀) (prop3Eta r j₀) = nspOptVal u r x := by
    rw [prop3Lam_apply, hbridge, ← hj₀, nspOptVal_eq_neg_boxMinCost r hx hsum]
  have hNSP : ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y := (exists_isNSPFeasible_iff hx).mpr hsum
  have hlb : ∀ v ∈ {v : ℝ | ∃ (lam' : ℝ) (eta : 𝒥 → ℝ),
      IsNDSPFeasible r lam' eta ∧ v = ndspObj (nspBeta u x) lam' eta}, nspOptVal u r x ≤ v := by
    rintro v ⟨lam', eta, hFeas, rfl⟩
    exact nspOptVal_le_ndspObj hNSP hFeas
  refine le_antisymm ?_ (nspOptVal_le_ndspOptVal hNSP)
  rw [ndspOptVal_apply, ← hval]
  exact csInf_le ⟨nspOptVal u r x, hlb⟩
    ⟨prop3Lam r j₀, prop3Eta r j₀, prop3_isNDSPFeasible r j₀, rfl⟩

/-- Implicit Benders cut functional in the capacity variables `nspBeta u x`. -/
noncomputable def betaBendersCut (u r : 𝒥 → ℝ) (jStar : 𝒥) (x : 𝒥 → ℝ) : ℝ :=
  ndspObj (nspBeta u x) (prop3Lam r jStar) (prop3Eta r jStar)

lemma betaBendersCut_def (u r : 𝒥 → ℝ) (jStar : 𝒥) :
    betaBendersCut u r jStar =
      fun x ↦ ndspObj (nspBeta u x) (prop3Lam r jStar) (prop3Eta r jStar) := by
  ext x; simp only [betaBendersCut]

@[simp, grind =]
lemma betaBendersCut_apply (u r : 𝒥 → ℝ) (jStar : 𝒥) (x : 𝒥 → ℝ) :
    betaBendersCut u r jStar x =
      ndspObj (nspBeta u x) (prop3Lam r jStar) (prop3Eta r jStar) := by
  simp only [betaBendersCut]

/-- Global validity of `betaBendersCut` against `nspOptVal`. -/
theorem nspOptVal_le_betaBendersCut {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) (jStar : 𝒥) {x : 𝒥 → ℝ}
    (hNSP : ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y) :
    nspOptVal u r x ≤ betaBendersCut u r jStar x := by
  rw [betaBendersCut_apply]
  exact nspOptVal_le_ndspObj hNSP (prop3_isNDSPFeasible r jStar)

/-- Global validity of `betaBendersCut` against `spOptVal`. -/
theorem spOptVal_le_betaBendersCut {u : 𝒥 → ℝ} (r : 𝒥 → ℝ) (jStar : 𝒥) {x : 𝒥 → ℝ}
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible u x y) :
    spOptVal u r x ≤ betaBendersCut u r jStar x := by
  rw [betaBendersCut_apply]
  exact spOptVal_le_ndspObj hSP (prop3_isNDSPFeasible r jStar)

/-- Tightness of `betaBendersCut` at a fractional point `xbar ∈ [0, 1]^𝒥` with critical index
`kStar` under an antitone reward ordering `π`. -/
theorem betaBendersCut_eq_nspOptVal {n : ℕ} (π : Fin n ≃ 𝒥) {u r xbar : 𝒥 → ℝ} {kStar : Fin n}
    (hAnti : Antitone (r ∘ π)) (hxbar : Optimization.IsUnitIntervalVec xbar)
    (hcrit : IsCriticalIndex π (nspBeta u xbar) kStar) :
    betaBendersCut u r (π kStar) xbar = nspOptVal u r xbar := by
  have hopt := prop3_ndsp_optimal π hAnti (nspBeta_nonneg hxbar) hcrit
  have hsum : 1 ≤ ∑ j : 𝒥, nspBeta u xbar j :=
    (prop3_primal_feasible π (nspBeta_nonneg hxbar) hcrit).load_le_sum_cap
  rw [betaBendersCut_apply, ← hopt.2.2.2.1, prop3_strong_duality r hxbar hsum]

end ReformulatedDual

/-! ### Repaired affine fractional Benders cuts and literal errata-reference formulas -/

section FractionalBendersCut

variable {𝒥 ℐ : Type*} [Fintype 𝒥]

/-- Canonical selector choosing an index `k* : 𝒥` attaining
`inf'_{k ∈ 𝒥} (1 - rankParam u j k * xbar k)`. -/
noncomputable def nspBetaArgmin (u xbar : 𝒥 → ℝ) (j : 𝒥) : 𝒥 :=
  Classical.choose
    (Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨j, Finset.mem_univ j⟩
      (fun k ↦ 1 - rankParam u j k * xbar k))

lemma nspBetaArgmin_def (u xbar : 𝒥 → ℝ) :
    nspBetaArgmin u xbar = fun j ↦
      Classical.choose
        (Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨j, Finset.mem_univ j⟩
          (fun k ↦ 1 - rankParam u j k * xbar k)) := by
  ext j; simp only [nspBetaArgmin]

/-- Minimizing specification of `nspBetaArgmin`. -/
theorem nspBetaArgmin_spec (u xbar : 𝒥 → ℝ) (j : 𝒥) :
    1 - rankParam u j (nspBetaArgmin u xbar j) * xbar (nspBetaArgmin u xbar j) =
      Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ (fun k ↦ 1 - rankParam u j k * xbar k) :=
  (Classical.choose_spec
    (Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨j, Finset.mem_univ j⟩
      (fun k ↦ 1 - rankParam u j k * xbar k))).2.symm

/-- Literal affine-cut multiplier `ν'_j` from the source statement: equals `eta j` when
`nspBeta u xbar j = xbar j`, and `0` otherwise. -/
noncomputable def prop4LiteralNuPrime (u xbar eta : 𝒥 → ℝ) (j : 𝒥) : ℝ :=
  @ite ℝ (nspBeta u xbar j = xbar j) (Classical.propDecidable _) (eta j) 0

lemma prop4LiteralNuPrime_def (u xbar eta : 𝒥 → ℝ) :
    prop4LiteralNuPrime u xbar eta = fun j ↦
      @ite ℝ (nspBeta u xbar j = xbar j) (Classical.propDecidable _) (eta j) 0 := by
  ext j; simp only [prop4LiteralNuPrime]

@[simp, grind =]
lemma prop4LiteralNuPrime_apply (u xbar eta : 𝒥 → ℝ) (j : 𝒥) :
    prop4LiteralNuPrime u xbar eta j =
      @ite ℝ (nspBeta u xbar j = xbar j) (Classical.propDecidable _) (eta j) 0 := by
  simp only [prop4LiteralNuPrime]

/-- Literal affine-cut multiplier `μ'_{jk}` from the source statement (without mutual exclusion
at ties where `nspBeta u xbar j = xbar j`): equals `eta j` when
`nspBeta u xbar j = 1 - rankParam u j k * xbar k` and `k = nspBetaArgmin u xbar j`, and `0`
otherwise. -/
noncomputable def prop4LiteralMuPrime (u xbar eta : 𝒥 → ℝ) (j k : 𝒥) : ℝ :=
  @ite ℝ (nspBeta u xbar j = 1 - rankParam u j k * xbar k ∧ k = nspBetaArgmin u xbar j)
    (Classical.propDecidable _) (eta j) 0

lemma prop4LiteralMuPrime_def (u xbar eta : 𝒥 → ℝ) (j : 𝒥) :
    prop4LiteralMuPrime u xbar eta j = fun k ↦
      @ite ℝ (nspBeta u xbar j = 1 - rankParam u j k * xbar k ∧ k = nspBetaArgmin u xbar j)
        (Classical.propDecidable _) (eta j) 0 := by
  ext k; simp only [prop4LiteralMuPrime]

@[simp, grind =]
lemma prop4LiteralMuPrime_apply (u xbar eta : 𝒥 → ℝ) (j k : 𝒥) :
    prop4LiteralMuPrime u xbar eta j k =
      @ite ℝ (nspBeta u xbar j = 1 - rankParam u j k * xbar k ∧ k = nspBetaArgmin u xbar j)
        (Classical.propDecidable _) (eta j) 0 := by
  simp only [prop4LiteralMuPrime]

/-- Literal fractional cut functional from the source statement, retaining the un-transposed
`rankParam u j k * prop4LiteralMuPrime u xbar eta j k` coefficient for errata verification. -/
noncomputable def prop4LiteralCut (u xbar : 𝒥 → ℝ) (lam' : ℝ) (eta x : 𝒥 → ℝ) : ℝ :=
  lam' + ∑ j : 𝒥, ∑ k : 𝒥, prop4LiteralMuPrime u xbar eta j k +
    ∑ j : 𝒥,
      (prop4LiteralNuPrime u xbar eta j -
        ∑ k : 𝒥, rankParam u j k * prop4LiteralMuPrime u xbar eta j k) * x j

lemma prop4LiteralCut_def (u xbar : 𝒥 → ℝ) (lam' : ℝ) (eta : 𝒥 → ℝ) :
    prop4LiteralCut u xbar lam' eta = fun x ↦
      lam' + ∑ j : 𝒥, ∑ k : 𝒥, prop4LiteralMuPrime u xbar eta j k +
        ∑ j : 𝒥,
          (prop4LiteralNuPrime u xbar eta j -
            ∑ k : 𝒥, rankParam u j k * prop4LiteralMuPrime u xbar eta j k) * x j := by
  ext x; simp only [prop4LiteralCut]

@[simp, grind =]
lemma prop4LiteralCut_apply (u xbar : 𝒥 → ℝ) (lam' : ℝ) (eta x : 𝒥 → ℝ) :
    prop4LiteralCut u xbar lam' eta x =
      lam' + ∑ j : 𝒥, ∑ k : 𝒥, prop4LiteralMuPrime u xbar eta j k +
        ∑ j : 𝒥,
          (prop4LiteralNuPrime u xbar eta j -
            ∑ k : 𝒥, rankParam u j k * prop4LiteralMuPrime u xbar eta j k) * x j := by
  simp only [prop4LiteralCut]

/-- Repaired affine-cut multiplier `ν'_j`: equals `eta j` when `nspBeta u xbar j = xbar j`, and
`0` otherwise. -/
noncomputable def prop4NuPrime (u xbar eta : 𝒥 → ℝ) (j : 𝒥) : ℝ :=
  @ite ℝ (nspBeta u xbar j = xbar j) (Classical.propDecidable _) (eta j) 0

lemma prop4NuPrime_def (u xbar eta : 𝒥 → ℝ) :
    prop4NuPrime u xbar eta = fun j ↦
      @ite ℝ (nspBeta u xbar j = xbar j) (Classical.propDecidable _) (eta j) 0 := by
  ext j; simp only [prop4NuPrime]

@[simp, grind =]
lemma prop4NuPrime_apply (u xbar eta : 𝒥 → ℝ) (j : 𝒥) :
    prop4NuPrime u xbar eta j =
      @ite ℝ (nspBeta u xbar j = xbar j) (Classical.propDecidable _) (eta j) 0 := by
  simp only [prop4NuPrime]

/-- Repaired affine-cut multiplier `μ'_{jk}` with mutually exclusive branch selection: equals
`eta j` when `nspBeta u xbar j ≠ xbar j` and `k = nspBetaArgmin u xbar j`, and `0` otherwise. -/
noncomputable def prop4MuPrime (u xbar eta : 𝒥 → ℝ) (j k : 𝒥) : ℝ :=
  @ite ℝ (nspBeta u xbar j ≠ xbar j ∧ k = nspBetaArgmin u xbar j)
    (Classical.propDecidable _) (eta j) 0

lemma prop4MuPrime_def (u xbar eta : 𝒥 → ℝ) (j : 𝒥) :
    prop4MuPrime u xbar eta j = fun k ↦
      @ite ℝ (nspBeta u xbar j ≠ xbar j ∧ k = nspBetaArgmin u xbar j)
        (Classical.propDecidable _) (eta j) 0 := by
  ext k; simp only [prop4MuPrime]

@[simp, grind =]
lemma prop4MuPrime_apply (u xbar eta : 𝒥 → ℝ) (j k : 𝒥) :
    prop4MuPrime u xbar eta j k =
      @ite ℝ (nspBeta u xbar j ≠ xbar j ∧ k = nspBetaArgmin u xbar j)
        (Classical.propDecidable _) (eta j) 0 := by
  simp only [prop4MuPrime]

/-- Repaired affine fractional Benders optimality cut functional in `x`, with mutually exclusive
branch selection and transposed preference coefficients `rankParam u k j * prop4MuPrime ... k j`. -/
noncomputable def fractionalBendersCut (u xbar : 𝒥 → ℝ) (lam' : ℝ) (eta x : 𝒥 → ℝ) : ℝ :=
  lam' + ∑ j : 𝒥, ∑ k : 𝒥, prop4MuPrime u xbar eta j k +
    ∑ j : 𝒥,
      (prop4NuPrime u xbar eta j -
        ∑ k : 𝒥, rankParam u k j * prop4MuPrime u xbar eta k j) * x j

lemma fractionalBendersCut_def (u xbar : 𝒥 → ℝ) (lam' : ℝ) (eta : 𝒥 → ℝ) :
    fractionalBendersCut u xbar lam' eta = fun x ↦
      lam' + ∑ j : 𝒥, ∑ k : 𝒥, prop4MuPrime u xbar eta j k +
        ∑ j : 𝒥,
          (prop4NuPrime u xbar eta j -
            ∑ k : 𝒥, rankParam u k j * prop4MuPrime u xbar eta k j) * x j := by
  ext x; simp only [fractionalBendersCut]

@[simp, grind =]
lemma fractionalBendersCut_apply (u xbar : 𝒥 → ℝ) (lam' : ℝ) (eta x : 𝒥 → ℝ) :
    fractionalBendersCut u xbar lam' eta x =
      lam' + ∑ j : 𝒥, ∑ k : 𝒥, prop4MuPrime u xbar eta j k +
        ∑ j : 𝒥,
          (prop4NuPrime u xbar eta j -
            ∑ k : 𝒥, rankParam u k j * prop4MuPrime u xbar eta k j) * x j := by
  simp only [fractionalBendersCut]

/-- Expanded grouping of `fractionalBendersCut` isolating the `x j` and `1 - δ_{jk} x k` terms. -/
theorem fractionalBendersCut_eq_expanded (u xbar : 𝒥 → ℝ) (lam' : ℝ) (eta x : 𝒥 → ℝ) :
    fractionalBendersCut u xbar lam' eta x =
      lam' + ∑ j : 𝒥, prop4NuPrime u xbar eta j * x j +
        ∑ j : 𝒥, ∑ k : 𝒥, prop4MuPrime u xbar eta j k * (1 - rankParam u j k * x k) := by
  rw [fractionalBendersCut_apply]
  have hsplit :
      ∑ j : 𝒥, (prop4NuPrime u xbar eta j -
          ∑ k : 𝒥, rankParam u k j * prop4MuPrime u xbar eta k j) * x j =
        ∑ j : 𝒥, prop4NuPrime u xbar eta j * x j -
          ∑ j : 𝒥, ∑ k : 𝒥, rankParam u k j * prop4MuPrime u xbar eta k j * x j := by
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  have hswap :
      ∑ j : 𝒥, ∑ k : 𝒥, rankParam u k j * prop4MuPrime u xbar eta k j * x j =
        ∑ j : 𝒥, ∑ k : 𝒥, rankParam u j k * prop4MuPrime u xbar eta j k * x k :=
    Finset.sum_comm
  have hmu :
      ∑ j : 𝒥, ∑ k : 𝒥, prop4MuPrime u xbar eta j k -
          ∑ j : 𝒥, ∑ k : 𝒥, rankParam u j k * prop4MuPrime u xbar eta j k * x k =
        ∑ j : 𝒥, ∑ k : 𝒥, prop4MuPrime u xbar eta j k * (1 - rankParam u j k * x k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

private lemma prop4_term_eq (u xbar eta x : 𝒥 → ℝ) (j : 𝒥) :
    prop4NuPrime u xbar eta j * x j +
        ∑ k : 𝒥, prop4MuPrime u xbar eta j k * (1 - rankParam u j k * x k) =
      @ite ℝ (nspBeta u xbar j = xbar j) (Classical.propDecidable _)
        (eta j * x j)
        (eta j * (1 - rankParam u j (nspBetaArgmin u xbar j) * x (nspBetaArgmin u xbar j))) := by
  classical
  by_cases h : nspBeta u xbar j = xbar j
  · have hmu0 : ∑ k : 𝒥, prop4MuPrime u xbar eta j k * (1 - rankParam u j k * x k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [prop4MuPrime_apply, ite_eq_right (fun hc ↦ hc.1 h), zero_mul]
    rw [prop4NuPrime_apply, ite_eq_left h, hmu0, add_zero, ite_eq_left h]
  · have hnu0 : prop4NuPrime u xbar eta j * x j = 0 := by
      rw [prop4NuPrime_apply, ite_eq_right h, zero_mul]
    have hmu : ∑ k : 𝒥, prop4MuPrime u xbar eta j k * (1 - rankParam u j k * x k) =
        eta j * (1 - rankParam u j (nspBetaArgmin u xbar j) * x (nspBetaArgmin u xbar j)) := by
      have hcongr : ∑ k : 𝒥, prop4MuPrime u xbar eta j k * (1 - rankParam u j k * x k) =
          ∑ k : 𝒥, if k = nspBetaArgmin u xbar j then
            eta j * (1 - rankParam u j k * x k) else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [prop4MuPrime_apply]
        by_cases hk : k = nspBetaArgmin u xbar j
        · rw [ite_eq_left ⟨h, hk⟩, ite_eq_left hk]
        · rw [ite_eq_right (fun hc ↦ hk hc.2), ite_eq_right hk, zero_mul]
      rw [hcongr, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (nspBetaArgmin u xbar j))]
    rw [hnu0, zero_add, hmu, ite_eq_right h]

/-- Global relaxation inequality: for any nonnegative multiplier vector `eta` and arbitrary
`x : 𝒥 → ℝ`, the affine functional `fractionalBendersCut` upper-bounds `ndspObj (nspBeta u x)`. -/
theorem ndspObj_nspBeta_le_fractionalBendersCut (u xbar : 𝒥 → ℝ) (lam' : ℝ) {eta : 𝒥 → ℝ}
    (heta : ∀ j : 𝒥, 0 ≤ eta j) (x : 𝒥 → ℝ) :
    ndspObj (nspBeta u x) lam' eta ≤ fractionalBendersCut u xbar lam' eta x := by
  rw [ndspObj_apply, fractionalBendersCut_eq_expanded, add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [prop4_term_eq]
  by_cases h : nspBeta u xbar j = xbar j
  · rw [ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (nspBeta_le_x u x j) (heta j)
  · rw [ite_eq_right h]
    exact mul_le_mul_of_nonneg_left
      (nspBeta_le_one_sub_rankParam_mul u x j (nspBetaArgmin u xbar j)) (heta j)

/-- Exactness at the separation point: evaluating `fractionalBendersCut` at `xbar` recovers
`ndspObj (nspBeta u xbar) lam' eta`. -/
theorem fractionalBendersCut_eq_ndspObj_at_xbar (u xbar : 𝒥 → ℝ) (lam' : ℝ) (eta : 𝒥 → ℝ) :
    fractionalBendersCut u xbar lam' eta xbar = ndspObj (nspBeta u xbar) lam' eta := by
  rw [fractionalBendersCut_eq_expanded, ndspObj_apply, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [prop4_term_eq]
  by_cases h : nspBeta u xbar j = xbar j
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h, nspBetaArgmin_spec u xbar j]
    have hinf : nspBeta u xbar j =
        Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ (fun k ↦ 1 - rankParam u j k * xbar k) := by
      have hch := min_choice (xbar j)
        (Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ fun k ↦ 1 - rankParam u j k * xbar k)
      rw [← nspBeta_apply] at hch
      exact hch.resolve_left h
    rw [hinf]

/-- Global validity of `fractionalBendersCut` against every `[nSP_i]`-feasible allocation `y`. -/
theorem spObj_le_fractionalBendersCut_of_isNSPFeasible {u r : 𝒥 → ℝ} (xbar : 𝒥 → ℝ) {lam' : ℝ}
    {eta : 𝒥 → ℝ} (hNDSP : IsNDSPFeasible r lam' eta) {x y : 𝒥 → ℝ}
    (hNSP : IsNSPFeasible u x y) :
    spObj r y ≤ fractionalBendersCut u xbar lam' eta x :=
  (spObj_le_ndspObj_of_isNSPFeasible hNSP hNDSP).trans
    (ndspObj_nspBeta_le_fractionalBendersCut u xbar lam' (isNDSPFeasible_iff.mp hNDSP).2 x)

/-- Global validity of `fractionalBendersCut` against every `[SP_i]`-feasible allocation `y`. -/
theorem spObj_le_fractionalBendersCut_of_isSPFeasible {u r : 𝒥 → ℝ} (xbar : 𝒥 → ℝ) {lam' : ℝ}
    {eta : 𝒥 → ℝ} (hNDSP : IsNDSPFeasible r lam' eta) {x y : 𝒥 → ℝ}
    (hSP : IsSPFeasible u x y) :
    spObj r y ≤ fractionalBendersCut u xbar lam' eta x :=
  spObj_le_fractionalBendersCut_of_isNSPFeasible xbar hNDSP hSP.isNSPFeasible

/-- Global validity of `fractionalBendersCut` as an upper bound on `nspOptVal u r x`. -/
theorem nspOptVal_le_fractionalBendersCut {u r : 𝒥 → ℝ} (xbar : 𝒥 → ℝ) {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hNDSP : IsNDSPFeasible r lam' eta) {x : 𝒥 → ℝ}
    (hNSP : ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y) :
    nspOptVal u r x ≤ fractionalBendersCut u xbar lam' eta x :=
  (nspOptVal_le_ndspObj hNSP hNDSP).trans
    (ndspObj_nspBeta_le_fractionalBendersCut u xbar lam' (isNDSPFeasible_iff.mp hNDSP).2 x)

/-- Global validity of `fractionalBendersCut` as an upper bound on `spOptVal u r x`. -/
theorem spOptVal_le_fractionalBendersCut {u r : 𝒥 → ℝ} (xbar : 𝒥 → ℝ) {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hNDSP : IsNDSPFeasible r lam' eta) {x : 𝒥 → ℝ}
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible u x y) :
    spOptVal u r x ≤ fractionalBendersCut u xbar lam' eta x :=
  (spOptVal_le_ndspObj hSP hNDSP).trans
    (ndspObj_nspBeta_le_fractionalBendersCut u xbar lam' (isNDSPFeasible_iff.mp hNDSP).2 x)

/-- Validity and tightness of the repaired affine fractional Benders cut at any fractional point
`xbar ∈ [0, 1]^𝒥` with critical index `kStar` under an antitone reward ordering `π`. -/
theorem prop4_fractionalBendersCut_valid_and_tight {n : ℕ} (π : Fin n ≃ 𝒥) {u r xbar : 𝒥 → ℝ}
    {kStar : Fin n} (hAnti : Antitone (r ∘ π)) (hxbar : Optimization.IsUnitIntervalVec xbar)
    (hcrit : IsCriticalIndex π (nspBeta u xbar) kStar) :
    (∀ (x y : 𝒥 → ℝ), IsNSPFeasible u x y →
      spObj r y ≤ fractionalBendersCut u xbar (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) x) ∧
    (∀ (x y : 𝒥 → ℝ), IsSPFeasible u x y →
      spObj r y ≤ fractionalBendersCut u xbar (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) x) ∧
    (∀ x : 𝒥 → ℝ, (∃ y : 𝒥 → ℝ, IsNSPFeasible u x y) →
      nspOptVal u r x ≤
        fractionalBendersCut u xbar (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) x) ∧
    (∀ x : 𝒥 → ℝ, (∃ y : 𝒥 → ℝ, IsSPFeasible u x y) →
      spOptVal u r x ≤
        fractionalBendersCut u xbar (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) x) ∧
    fractionalBendersCut u xbar (prop3Lam r (π kStar)) (prop3Eta r (π kStar)) xbar =
      nspOptVal u r xbar := by
  have hNDSP := prop3_isNDSPFeasible r (π kStar)
  refine ⟨fun _ _ h ↦ spObj_le_fractionalBendersCut_of_isNSPFeasible xbar hNDSP h,
    fun _ _ h ↦ spObj_le_fractionalBendersCut_of_isSPFeasible xbar hNDSP h,
    fun _ h ↦ nspOptVal_le_fractionalBendersCut xbar hNDSP h,
    fun _ h ↦ spOptVal_le_fractionalBendersCut xbar hNDSP h, ?_⟩
  rw [fractionalBendersCut_eq_ndspObj_at_xbar, ← betaBendersCut_apply,
    betaBendersCut_eq_nspOptVal π hAnti hxbar hcrit]

/-- Bridge to `PaperLib.Optimization.IsBendersCut` for `x ↦ -nspOptVal u r x`. -/
theorem isBendersCut_fractionalBendersCut_nsp {P : Set (𝒥 → ℝ)} {u r : 𝒥 → ℝ} (xbar : 𝒥 → ℝ)
    {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hP : ∀ x ∈ P, ∃ y : 𝒥 → ℝ, IsNSPFeasible u x y)
    (hNDSP : IsNDSPFeasible r lam' eta) :
    PaperLib.Optimization.IsBendersCut P (fun x ↦ -nspOptVal u r x)
      (fun x ↦ -fractionalBendersCut u xbar lam' eta x) :=
  PaperLib.Optimization.isBendersCut_iff.mpr fun x hx ↦
    neg_le_neg (nspOptVal_le_fractionalBendersCut xbar hNDSP (hP x hx))

/-- Bridge to `PaperLib.Optimization.IsBendersCut` for `x ↦ -spOptVal u r x`. -/
theorem isBendersCut_fractionalBendersCut_sp {P : Set (𝒥 → ℝ)} {u r : 𝒥 → ℝ} (xbar : 𝒥 → ℝ)
    {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hP : ∀ x ∈ P, ∃ y : 𝒥 → ℝ, IsSPFeasible u x y)
    (hNDSP : IsNDSPFeasible r lam' eta) :
    PaperLib.Optimization.IsBendersCut P (fun x ↦ -spOptVal u r x)
      (fun x ↦ -fractionalBendersCut u xbar lam' eta x) :=
  PaperLib.Optimization.isBendersCut_iff.mpr fun x hx ↦
    neg_le_neg (spOptVal_le_fractionalBendersCut xbar hNDSP (hP x hx))

/-- Combined bridge to `PaperLib.Optimization.IsBendersCut` for both `-nspOptVal` and
`-spOptVal`. -/
theorem isBendersCut_fractionalBendersCut {P : Set (𝒥 → ℝ)} {u r : 𝒥 → ℝ} (xbar : 𝒥 → ℝ)
    {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hP : ∀ x ∈ P, ∃ y : 𝒥 → ℝ, IsSPFeasible u x y)
    (hNDSP : IsNDSPFeasible r lam' eta) :
    PaperLib.Optimization.IsBendersCut P (fun x ↦ -nspOptVal u r x)
      (fun x ↦ -fractionalBendersCut u xbar lam' eta x) ∧
    PaperLib.Optimization.IsBendersCut P (fun x ↦ -spOptVal u r x)
      (fun x ↦ -fractionalBendersCut u xbar lam' eta x) :=
  ⟨isBendersCut_fractionalBendersCut_nsp xbar
      (fun x hx ↦ let ⟨y, hy⟩ := hP x hx; ⟨y, hy.isNSPFeasible⟩) hNDSP,
    isBendersCut_fractionalBendersCut_sp xbar hP hNDSP⟩

/-- Any master-feasible pair `(x, θ)` whose scenario `i` subproblem is feasible satisfies the
fractional Benders cut inequality `θ i ≤ fractionalBendersCut (u i) xbar lam' eta x`. -/
theorem IsMPFeasible.theta_le_fractionalBendersCut {Ω : Set (𝒥 → ℝ)} {u r : ℐ → 𝒥 → ℝ}
    {x : 𝒥 → ℝ} {θ : ℐ → ℝ} (hMP : IsMPFeasible Ω u r x θ) (i : ℐ)
    (xbar : 𝒥 → ℝ) {lam' : ℝ} {eta : 𝒥 → ℝ}
    (hNDSP : IsNDSPFeasible (r i) lam' eta)
    (hSP : ∃ y : 𝒥 → ℝ, IsSPFeasible (u i) x y) :
    θ i ≤ fractionalBendersCut (u i) xbar lam' eta x :=
  ((isMPFeasible_iff.mp hMP).2 i).trans (spOptVal_le_fractionalBendersCut xbar hNDSP hSP)

end FractionalBendersCut

/-! ### Non-vacuity check on a 3-option fractional instance -/

section NonVacuityCheck

/-- Non-vacuity check on `Fin 3` with `u = ![0, 1, 2]`, `r = ![0, 10, 1]`, fractional incumbent
`xbar = ![1, 4 / 5, 3 / 5]`, and binary assortment `xStar = ![1, 1, 0]`: verifies
`nspBeta u xbar = ![1 / 5, 2 / 5, 3 / 5]`, critical index `kStar = 1` (`jStar = 2`) for the
descending reward ordering `π = ![1, 2, 0]`, exact fractional subproblem value `23 / 5` matched by
the fractional Benders cut at `xbar`, and exact integer subproblem value `10` matched tightly by
the same fractional cut at `xStar`. -/
theorem threeOptionFractionalBenders_check :
    let u : Fin 3 → ℝ := ![0, 1, 2]
    let r : Fin 3 → ℝ := ![0, 10, 1]
    let xbar : Fin 3 → ℝ := ![1, 4 / 5, 3 / 5]
    let xStar : Fin 3 → ℝ := ![1, 1, 0]
    let π : Fin 3 ≃ Fin 3 :=
      { toFun := ![1, 2, 0]
        invFun := ![2, 0, 1]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    nspBeta u xbar = ![1 / 5, 2 / 5, 3 / 5] ∧
      IsCriticalIndex π (nspBeta u xbar) 1 ∧
      nspOptVal u r xbar = 23 / 5 ∧
      fractionalBendersCut u xbar (prop3Lam r 2) (prop3Eta r 2) xbar = 23 / 5 ∧
      spOptVal u r xStar = 10 ∧
      fractionalBendersCut u xbar (prop3Lam r 2) (prop3Eta r 2) xStar = 10 := by
  intro u r xbar xStar π
  have hrank : ∀ j k : Fin 3, rankParam u j k = if (j : ℕ) < (k : ℕ) then 1 else 0 := by
    intro j k
    rw [rankParam_apply]
    fin_cases j <;> fin_cases k <;> simp [u]
  have hbeta_eq : nspBeta u xbar = ![1 / 5, 2 / 5, 3 / 5] := by
    ext j
    fin_cases j
    · refine le_antisymm ?_ ((le_nspBeta_iff u xbar 0 (1 / 5)).mpr ⟨by norm_num [xbar], fun k ↦ ?_⟩)
      · have h := nspBeta_le_one_sub_rankParam_mul u xbar 0 1
        rw [hrank 0 1] at h; norm_num [xbar] at h ⊢; exact h
      · rw [hrank 0 k]; fin_cases k <;> norm_num [xbar]
    · refine le_antisymm ?_ ((le_nspBeta_iff u xbar 1 (2 / 5)).mpr ⟨by norm_num [xbar], fun k ↦ ?_⟩)
      · have h := nspBeta_le_one_sub_rankParam_mul u xbar 1 2
        rw [hrank 1 2] at h; norm_num [xbar] at h ⊢; exact h
      · rw [hrank 1 k]; fin_cases k <;> norm_num [xbar]
    · refine le_antisymm (by have h := nspBeta_le_x u xbar 2; norm_num [xbar] at h ⊢)
        ((le_nspBeta_iff u xbar 2 (3 / 5)).mpr ⟨by norm_num [xbar], fun k ↦ ?_⟩)
      rw [hrank 2 k]; fin_cases k <;> norm_num [xbar]
  have hcrit : IsCriticalIndex π (nspBeta u xbar) 1 := by
    rw [isCriticalIndex_iff, hbeta_eq]
    have hlt1 : Finset.univ.filter (fun t : Fin 3 ↦ t < 1) = {0} := by decide
    have hle1 : Finset.univ.filter (fun t : Fin 3 ↦ t ≤ 1) = {0, 1} := by decide
    rw [hlt1, hle1]
    constructor <;> norm_num [π]
  have hAnti : Antitone (r ∘ π) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [π, r]
  have hxbar_unit : Optimization.IsUnitIntervalVec xbar := fun j ↦ by
    fin_cases j <;> norm_num [xbar]
  have hvalid := prop4_fractionalBendersCut_valid_and_tight π hAnti hxbar_unit hcrit
  have hpi1 : π 1 = 2 := rfl
  rw [hpi1] at hvalid
  have hcut_xbar : fractionalBendersCut u xbar (prop3Lam r 2) (prop3Eta r 2) xbar = 23 / 5 := by
    rw [fractionalBendersCut_eq_ndspObj_at_xbar, ndspObj_apply, hbeta_eq, prop3Lam_apply,
      Fin.sum_univ_three]
    simp only [prop3Eta_apply]
    norm_num [r]
  have hnsp_xbar : nspOptVal u r xbar = 23 / 5 := hvalid.2.2.2.2.symm.trans hcut_xbar
  have hxStar_bin : Optimization.IsBinaryVec xStar := fun j ↦ by
    fin_cases j <;> simp [xStar, Optimization.isBinary_iff]
  have huniq_star : IsUniqueUtilityMaximizer u (offerSet xStar) 1 := by
    refine isUniqueUtilityMaximizer_iff.mpr ⟨by simp [xStar], fun k hk hne ↦ ?_⟩
    fin_cases k <;> [norm_num [u]; exact absurd rfl hne; simp [xStar] at hk]
  have hsp_star : spOptVal u r xStar = 10 := by
    rw [(spOptVal_eq_of_unique r hxStar_bin huniq_star).2.2]; norm_num [r]
  have hargmin1 : nspBetaArgmin u xbar 1 = 2 := by
    have hspec := nspBetaArgmin_spec u xbar 1
    have hle : 1 - rankParam u 1 (nspBetaArgmin u xbar 1) * xbar (nspBetaArgmin u xbar 1) ≤
        1 - rankParam u 1 2 * xbar 2 := by
      rw [hspec]
      exact Finset.inf'_le _ (Finset.mem_univ (2 : Fin 3))
    generalize nspBetaArgmin u xbar 1 = k at hle ⊢
    rw [hrank 1 k, hrank 1 2] at hle
    fin_cases k
    · norm_num [xbar] at hle
    · norm_num [xbar] at hle
    · rfl
  have hcut_xStar : fractionalBendersCut u xbar (prop3Lam r 2) (prop3Eta r 2) xStar = 10 := by
    rw [fractionalBendersCut_eq_expanded, prop3Lam_apply, add_assoc, ← Finset.sum_add_distrib,
      Fin.sum_univ_three]
    have h0 : prop4NuPrime u xbar (prop3Eta r 2) 0 * xStar 0 +
        ∑ k : Fin 3, prop4MuPrime u xbar (prop3Eta r 2) 0 k *
          (1 - rankParam u 0 k * xStar k) = 0 := by
      rw [prop4_term_eq]
      have heta0 : prop3Eta r 2 0 = 0 := by rw [prop3Eta_apply]; norm_num [r]
      rw [heta0]; split_ifs <;> simp
    have h2 : prop4NuPrime u xbar (prop3Eta r 2) 2 * xStar 2 +
        ∑ k : Fin 3, prop4MuPrime u xbar (prop3Eta r 2) 2 k *
          (1 - rankParam u 2 k * xStar k) = 0 := by
      rw [prop4_term_eq]
      have heta2 : prop3Eta r 2 2 = 0 := by rw [prop3Eta_apply]; norm_num [r]
      rw [heta2]; split_ifs <;> simp
    have h1 : prop4NuPrime u xbar (prop3Eta r 2) 1 * xStar 1 +
        ∑ k : Fin 3, prop4MuPrime u xbar (prop3Eta r 2) 1 k *
          (1 - rankParam u 1 k * xStar k) = 9 := by
      rw [prop4_term_eq]
      have hne1 : nspBeta u xbar 1 ≠ xbar 1 := by
        rw [hbeta_eq]; norm_num [xbar]
      rw [ite_eq_right hne1, hargmin1, prop3Eta_apply, hrank 1 2]
      norm_num [r, xStar]
    rw [h0, h1, h2]; norm_num [r]
  exact ⟨hbeta_eq, hcrit, hnsp_xbar, hcut_xbar, hsp_star, hcut_xStar⟩

end NonVacuityCheck

end Papers.arxiv_2409_12436
