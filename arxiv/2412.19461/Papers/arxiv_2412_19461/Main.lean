module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxi Nie, "On Tight Tree‐Complete
   Hypergraph Ramsey Numbers", arXiv:2412.19461, https://arxiv.org/abs/2412.19461, DOI:
   https://doi.org/10.1002/jgt.70054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2412_19461.CooperMubayi
public import Papers.arxiv_2412_19461.FourUniform
public import Papers.arxiv_2412_19461.UpperBound

import Mathlib.Tactic.FinCases

/-!
# Tight Tree–Complete Hypergraph Ramsey Numbers: Main Theorem and Concrete Witnesses

This module assembles the upper bounds from `UpperBound`, the `3`-uniform Cooper–Mubayi lower bound
from `CooperMubayi`, and the `4`-uniform asymmetric signed-lexicographic grid lower bound from
`FourUniform` to establish the main result of Jiaxi Nie, *On tight tree-complete hypergraph Ramsey
numbers* (`arXiv:2412.19461`), together with explicit-constant corollaries, asymptotic `Θ(n^{r-1})`
formulations, and concrete path and branching tight-tree witnesses under standard Lean axioms:

1. **Main polynomial Ramsey bounds (`exists_tightTree_ramseyNumber_bounds`)**: for `r = 3` or
   `r = 4` and every non-trivial tight `r`-tree `T`, there exist constants `c₁, c₂ > 0` such that
   `c₁ * n ^ (r - 1) ≤ ramseyNumber T n ≤ c₂ * n ^ (r - 1)` for all integers `n ≥ 1`, together with
   the `r = 3` and `r = 4` specializations, explicit two-sided bounds
   (`tightTree_ramseyNumber_explicit_bounds_three`, `tightTree_ramseyNumber_explicit_bounds_four`),
   asymptotic `=Θ[Filter.atTop]` characterizations (`ramseyNumber_isTheta_pow`,
   `ramseyNumber_isTheta_sq_three`, `ramseyNumber_isTheta_cube_four`), and the unified
   `r ∈ {2, 3, 4}` synthesis incorporating Chvátal's `2`-tree theorem.
2. **Path and branching non-trivial tight `3`-tree witnesses**: proof of
   `isNontrivial_branchingTightTreeThreeFin6` and two-sided existential, explicit-constant, and
   `Θ(n^2)` instantiations on both `tightPath 3 6` and `branchingTightTreeThreeFin6` (two
   non-isomorphic `4`-edge non-trivial tight `3`-trees on `Fin 6`).
3. **Path and branching non-trivial tight `4`-tree witnesses**: construction of the `5`-edge
   branching tight `4`-tree `branchingTightTreeFourFin8` on `Fin 8`, proof that it is a non-trivial
   tight `4`-tree covering `Fin 8` and non-isomorphic to `tightPath 4 8`, and two-sided existential,
   explicit-constant, and `Θ(n^3)` instantiations on both `tightPath 4 8` and
   `branchingTightTreeFourFin8`.
4. **Trivial tight-tree sharpness witnesses**: `not_isNontrivial_tightPath_three_four` and
   `not_isNontrivial_tightPath_four_five` on `2`-edge tight `3`- and `4`-paths, together with the
   `4`-edge branching tight `4`-tree `branchingTightTreeFourFin7` on `Fin 7` demonstrating that
   `r + 1 = 5` hyperedges is sharp for `IsNontrivial` among tight `4`-trees.

## Main declarations

- `Papers.arxiv_2412_19461.exists_tightTree_ramseyNumber_bounds_three`,
  `exists_tightTree_ramseyNumber_bounds_four`, `exists_tightTree_ramseyNumber_bounds`,
  `exists_tightTree_ramseyNumber_bounds_two_three_four`
- `Papers.arxiv_2412_19461.tightTree_ramseyNumber_explicit_bounds_three`,
  `tightTree_ramseyNumber_explicit_bounds_four`
- `Papers.arxiv_2412_19461.ramseyNumber_isTheta_pow`, `ramseyNumber_isTheta_sq_three`,
  `ramseyNumber_isTheta_cube_four`
- `Papers.arxiv_2412_19461.isNontrivial_branchingTightTreeThreeFin6`,
  `exists_ramseyNumber_bounds_tightPath_three_six`,
  `ramseyNumber_explicit_bounds_tightPath_three_six`,
  `exists_ramseyNumber_bounds_branchingTightTreeThreeFin6`,
  `ramseyNumber_explicit_bounds_branchingTightTreeThreeFin6`
- `Papers.arxiv_2412_19461.branchingTightTreeFourFin8`,
  `isNontrivial_branchingTightTreeFourFin8`, `branchingTightTreeFourFin8_isTightTree`,
  `exists_ramseyNumber_bounds_tightPath_four_eight`,
  `ramseyNumber_explicit_bounds_tightPath_four_eight`,
  `exists_ramseyNumber_bounds_branchingTightTreeFourFin8`,
  `ramseyNumber_explicit_bounds_branchingTightTreeFourFin8`
- `Papers.arxiv_2412_19461.not_isNontrivial_tightPath_three_four`,
  `not_isNontrivial_tightPath_four_five`, `branchingTightTreeFourFin7`,
  `branchingTightTreeFourFin7_isTightTree_and_not_isNontrivial`

## Source correspondence

All references below refer to `main.tex`:

- Abstract, line 74: `ramseyNumber_isTheta_pow`, `ramseyNumber_isTheta_sq_three`,
  `ramseyNumber_isTheta_cube_four`.
- Section 1, line 82 & Theorem 1.1 (`\label{thm:main}`, lines 93–98):
  `exists_tightTree_ramseyNumber_bounds`, `exists_tightTree_ramseyNumber_bounds_three`,
  `exists_tightTree_ramseyNumber_bounds_four`,
  `exists_tightTree_ramseyNumber_bounds_two_three_four`,
  `tightTree_ramseyNumber_explicit_bounds_three`, `tightTree_ramseyNumber_explicit_bounds_four`.
- Section 1, line 108: `not_isNontrivial_tightPath_three_four`,
  `not_isNontrivial_tightPath_four_five`, `branchingTightTreeFourFin7`,
  `branchingTightTreeFourFin7_isTightTree_and_not_isNontrivial`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2412_19461

/-! ### 1. Main two-sided Ramsey bounds and `Θ(n ^ (r - 1))` asymptotics -/

section MainTheorem

/-- **Two-sided quadratic Ramsey bounds for non-trivial tight `3`-trees**: for every non-trivial
tight `3`-tree `T`, there exist positive constants `c₁, c₂ > 0` such that
`c₁ * n ^ 2 ≤ ramseyNumber T n ≤ c₂ * n ^ 2` for every positive integer `n ≥ 1`. -/
theorem exists_tightTree_ramseyNumber_bounds_three {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 3 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ 2 ≤ (ramseyNumber T n : ℝ) ∧
          (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ 2 := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_ramseyNumber_lower_bound_three hT hnt
  obtain ⟨c₂, hc₂, hup⟩ := exists_ramseyNumber_upper_bound_three hT hnt
  exact ⟨c₁, c₂, hc₁, hc₂, fun n hn ↦ ⟨hlow n hn, hup n hn⟩⟩

/-- **Two-sided cubic Ramsey bounds for non-trivial tight `4`-trees**: for every non-trivial tight
`4`-tree `T`, there exist positive constants `c₁, c₂ > 0` such that
`c₁ * n ^ 3 ≤ ramseyNumber T n ≤ c₂ * n ^ 3` for every positive integer `n ≥ 1`. -/
theorem exists_tightTree_ramseyNumber_bounds_four {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 4 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ 3 ≤ (ramseyNumber T n : ℝ) ∧
          (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ 3 := by
  obtain ⟨c₁, hc₁, hlow⟩ := exists_ramseyNumber_lower_bound_four hT hnt
  obtain ⟨c₂, hc₂, hup⟩ := exists_ramseyNumber_upper_bound_four hT hnt
  exact ⟨c₁, c₂, hc₁, hc₂, fun n hn ↦ ⟨hlow n hn, hup n hn⟩⟩

/-- **Main Theorem (`r = 3` or `r = 4`)**: for `r = 3` or `r = 4` and any non-trivial tight `r`-tree
`T`, there exist positive constants `c₁, c₂ > 0` such that for every positive integer `n ≥ 1`,
`c₁ * n ^ (r - 1) ≤ ramseyNumber T n ≤ c₂ * n ^ (r - 1)`. -/
theorem exists_tightTree_ramseyNumber_bounds {r : ℕ} {U : Type*} [DecidableEq U]
    (hr : r = 3 ∨ r = 4) {T : TauCeti.UniformHypergraph r U}
    (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ (r - 1) ≤ (ramseyNumber T n : ℝ) ∧
          (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1) := by
  rcases hr with rfl | rfl
  · exact exists_tightTree_ramseyNumber_bounds_three hT hnt
  · exact exists_tightTree_ramseyNumber_bounds_four hT hnt

/-- **Explicit two-sided Ramsey bounds for non-trivial tight `3`-trees**: for every non-trivial
tight `3`-tree `T` and every `1 ≤ n`,
`(1 / 5) * n ^ 2 ≤ ramseyNumber T n ≤ 2 * (#T.edges - 1) * e ^ 2 * n ^ 2`. -/
theorem tightTree_ramseyNumber_explicit_bounds_three {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 3 U} (hT : T.IsTightTree) (hnt : IsNontrivial T)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / 5 : ℝ) * (n : ℝ) ^ 2 ≤ (ramseyNumber T n : ℝ) ∧
      (ramseyNumber T n : ℝ) ≤
        2 * ((#T.edges - 1 : ℕ) : ℝ) * Real.exp 1 ^ 2 * (n : ℝ) ^ 2 := by
  refine ⟨one_fifth_mul_sq_le_ramseyNumber_three hT hnt hn, ?_⟩
  refine (ramseyNumber_le_upperBoundFormula_of_isNontrivial_of_le_seven
    (by decide) (by decide) hT hnt hn).trans_eq ?_
  rw [upperBoundFormula_eq_const_mul_pow, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
  change (2 * ((#T.edges - 1 : ℕ) : ℝ) * (2 * Real.exp 1 / 2) ^ 2) * (n : ℝ) ^ 2 =
    2 * ((#T.edges - 1 : ℕ) : ℝ) * Real.exp 1 ^ 2 * (n : ℝ) ^ 2
  ring

/-- **Explicit two-sided Ramsey bounds for non-trivial tight `4`-trees**: for every non-trivial
tight `4`-tree `T` and every `1 ≤ n`,
`(1 / 8000) * n ^ 3 ≤ ramseyNumber T n ≤ 2 * (#T.edges - 1) * (2 * e / 3) ^ 3 * n ^ 3`. -/
theorem tightTree_ramseyNumber_explicit_bounds_four {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 4 U} (hT : T.IsTightTree) (hnt : IsNontrivial T)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / 8000 : ℝ) * (n : ℝ) ^ 3 ≤ (ramseyNumber T n : ℝ) ∧
      (ramseyNumber T n : ℝ) ≤
        2 * ((#T.edges - 1 : ℕ) : ℝ) * (2 * Real.exp 1 / 3) ^ 3 * (n : ℝ) ^ 3 := by
  refine ⟨one_div_8000_mul_cube_le_ramseyNumber_four hT hnt hn, ?_⟩
  refine (ramseyNumber_le_upperBoundFormula_of_isNontrivial_of_le_seven
    (by decide) (by decide) hT hnt hn).trans_eq ?_
  rw [upperBoundFormula_eq_const_mul_pow, show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num]

/-- **Asymptotic `Θ(n ^ (r - 1))` growth of tight-tree Ramsey numbers**: for `r = 3` or `r = 4`
and every non-trivial tight `r`-tree `T`, `ramseyNumber T n = Θ(n ^ (r - 1))` along
`Filter.atTop`. -/
theorem ramseyNumber_isTheta_pow {r : ℕ} {U : Type*} [DecidableEq U]
    (hr : r = 3 ∨ r = 4) {T : TauCeti.UniformHypergraph r U}
    (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    (fun n : ℕ ↦ (ramseyNumber T n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (r - 1)) := by
  obtain ⟨c₁, c₂, hc₁, -, hb⟩ := exists_tightTree_ramseyNumber_bounds hr hT hnt
  refine Asymptotics.IsBigO.antisymm ?_ ?_
  · refine Asymptotics.IsBigO.of_bound c₂ (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact (hb n hn).2
  · refine Asymptotics.IsBigO.of_bound c₁⁻¹ (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (n : ℝ) ^ (r - 1)
        = c₁⁻¹ * (c₁ * (n : ℝ) ^ (r - 1)) := by field_simp [hc₁.ne']
      _ ≤ c₁⁻¹ * (ramseyNumber T n : ℝ) :=
          mul_le_mul_of_nonneg_left (hb n hn).1 (inv_nonneg.mpr hc₁.le)

/-- Quadratic `Θ(n ^ 2)` asymptotics of `ramseyNumber T n` for every non-trivial tight `3`-tree
`T`. -/
theorem ramseyNumber_isTheta_sq_three {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 3 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    (fun n : ℕ ↦ (ramseyNumber T n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  ramseyNumber_isTheta_pow (Or.inl rfl) hT hnt

/-- Cubic `Θ(n ^ 3)` asymptotics of `ramseyNumber T n` for every non-trivial tight `4`-tree `T`. -/
theorem ramseyNumber_isTheta_cube_four {U : Type*} [DecidableEq U]
    {T : TauCeti.UniformHypergraph 4 U} (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    (fun n : ℕ ↦ (ramseyNumber T n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) :=
  ramseyNumber_isTheta_pow (Or.inr rfl) hT hnt

/-- **Unified `r ∈ {2, 3, 4}` polynomial tight-tree Ramsey bounds**: combining Chvátal's exact
`2`-tree theorem with the `3`- and `4`-uniform bounds yields `c₁ * n ^ (r - 1) ≤ ramseyNumber T n ≤
c₂ * n ^ (r - 1)` for all `r ∈ {2, 3, 4}` and every non-trivial tight `r`-tree `T`. -/
theorem exists_tightTree_ramseyNumber_bounds_two_three_four {r : ℕ} {U : Type*} [DecidableEq U]
    (hr : r = 2 ∨ r = 3 ∨ r = 4) {T : TauCeti.UniformHypergraph r U}
    (hT : T.IsTightTree) (hnt : IsNontrivial T) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ (r - 1) ≤ (ramseyNumber T n : ℝ) ∧
          (ramseyNumber T n : ℝ) ≤ c₂ * (n : ℝ) ^ (r - 1) := by
  rcases hr with rfl | hr34
  · have hk1 : 1 ≤ #T.edges := hT.one_le_card_edges
    refine ⟨1, (#T.edges : ℝ) + 1, zero_lt_one, by positivity, fun n hn ↦ ?_⟩
    rw [ramseyNumber_eq_of_isTightTree_two hT hn, pow_one, one_mul]
    have hlow_nat : n ≤ #T.edges * (n - 1) + 1 := by
      calc n = 1 * (n - 1) + 1 := by omega
        _ ≤ #T.edges * (n - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk1) 1
    have hup_nat : #T.edges * (n - 1) + 1 ≤ (#T.edges + 1) * n := by
      calc #T.edges * (n - 1) + 1 ≤ #T.edges * n + n :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le n 1)) hn
        _ = (#T.edges + 1) * n := by ring
    exact ⟨by exact_mod_cast hlow_nat, by exact_mod_cast hup_nat⟩
  · exact exists_tightTree_ramseyNumber_bounds hr34 hT hnt

end MainTheorem

/-! ### 2. Non-degenerate `3`-uniform path and branching tight-tree witnesses -/

section ThreeUniformWitnesses

/-- The `4`-edge branching tight `3`-tree `branchingTightTreeThreeFin6` on `Fin 6` (with central
edge `{0, 1, 2}` and pendant edges `{0, 1, 3}`, `{0, 2, 4}`, `{1, 2, 5}`) is non-trivial. -/
theorem isNontrivial_branchingTightTreeThreeFin6 :
    IsNontrivial TauCeti.UniformHypergraph.branchingTightTreeThreeFin6 := by
  rw [isNontrivial_iff, TauCeti.UniformHypergraph.edges_branchingTightTreeThreeFin6]
  exact ⟨insert_nonempty _ _, fun u ↦ by fin_cases u <;> decide⟩

/-- Two-sided quadratic Ramsey bounds instantiated on the `4`-edge tight `3`-path
`tightPath 3 6` on `Fin 6`. -/
theorem exists_ramseyNumber_bounds_tightPath_three_six :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ 2 ≤
            (ramseyNumber (TauCeti.UniformHypergraph.tightPath 3 6) n : ℝ) ∧
          (ramseyNumber (TauCeti.UniformHypergraph.tightPath 3 6) n : ℝ) ≤
            c₂ * (n : ℝ) ^ 2 := by
  obtain ⟨hT, hnt, -⟩ := isTightTree_and_isNontrivial_tightPath_two_mul (by decide : 1 ≤ 3)
  exact exists_tightTree_ramseyNumber_bounds (Or.inl rfl) hT hnt

/-- Explicit two-sided quadratic Ramsey bounds on `tightPath 3 6` (`4` hyperedges):
`(1 / 5) * n ^ 2 ≤ ramseyNumber (tightPath 3 6) n ≤ 6 * e ^ 2 * n ^ 2` for every `1 ≤ n`. -/
theorem ramseyNumber_explicit_bounds_tightPath_three_six {n : ℕ} (hn : 1 ≤ n) :
    (1 / 5 : ℝ) * (n : ℝ) ^ 2 ≤
        (ramseyNumber (TauCeti.UniformHypergraph.tightPath 3 6) n : ℝ) ∧
      (ramseyNumber (TauCeti.UniformHypergraph.tightPath 3 6) n : ℝ) ≤
        6 * Real.exp 1 ^ 2 * (n : ℝ) ^ 2 := by
  obtain ⟨hT, hnt, hk⟩ := isTightTree_and_isNontrivial_tightPath_two_mul (by decide : 1 ≤ 3)
  obtain ⟨hlow, hup⟩ := tightTree_ramseyNumber_explicit_bounds_three hT hnt hn
  exact ⟨hlow, hup.trans_eq (by rw [hk]; norm_num)⟩

/-- Asymptotic `Θ(n ^ 2)` growth of `ramseyNumber (tightPath 3 6) n`. -/
theorem ramseyNumber_isTheta_tightPath_three_six :
    (fun n : ℕ ↦ (ramseyNumber (TauCeti.UniformHypergraph.tightPath 3 6) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  obtain ⟨hT, hnt, -⟩ := isTightTree_and_isNontrivial_tightPath_two_mul (by decide : 1 ≤ 3)
  exact ramseyNumber_isTheta_pow (Or.inl rfl) hT hnt

/-- Two-sided quadratic Ramsey bounds instantiated on the `4`-edge branching tight `3`-tree
`branchingTightTreeThreeFin6` on `Fin 6` (non-isomorphic to `tightPath 3 6`). -/
theorem exists_ramseyNumber_bounds_branchingTightTreeThreeFin6 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ 2 ≤
            (ramseyNumber TauCeti.UniformHypergraph.branchingTightTreeThreeFin6 n : ℝ) ∧
          (ramseyNumber TauCeti.UniformHypergraph.branchingTightTreeThreeFin6 n : ℝ) ≤
            c₂ * (n : ℝ) ^ 2 :=
  exists_tightTree_ramseyNumber_bounds (Or.inl rfl)
    TauCeti.UniformHypergraph.branchingTightTreeThreeFin6_isTightTree.1
    isNontrivial_branchingTightTreeThreeFin6

/-- Explicit two-sided quadratic Ramsey bounds on `branchingTightTreeThreeFin6` (`4` hyperedges):
`(1 / 5) * n ^ 2 ≤ ramseyNumber branchingTightTreeThreeFin6 n ≤ 6 * e ^ 2 * n ^ 2` for `1 ≤ n`. -/
theorem ramseyNumber_explicit_bounds_branchingTightTreeThreeFin6 {n : ℕ} (hn : 1 ≤ n) :
    (1 / 5 : ℝ) * (n : ℝ) ^ 2 ≤
        (ramseyNumber TauCeti.UniformHypergraph.branchingTightTreeThreeFin6 n : ℝ) ∧
      (ramseyNumber TauCeti.UniformHypergraph.branchingTightTreeThreeFin6 n : ℝ) ≤
        6 * Real.exp 1 ^ 2 * (n : ℝ) ^ 2 := by
  obtain ⟨hT, hk, -, -⟩ := TauCeti.UniformHypergraph.branchingTightTreeThreeFin6_isTightTree
  obtain ⟨hlow, hup⟩ :=
    tightTree_ramseyNumber_explicit_bounds_three hT isNontrivial_branchingTightTreeThreeFin6 hn
  exact ⟨hlow, hup.trans_eq (by rw [hk]; norm_num)⟩

/-- Asymptotic `Θ(n ^ 2)` growth of `ramseyNumber branchingTightTreeThreeFin6 n`. -/
theorem ramseyNumber_isTheta_branchingTightTreeThreeFin6 :
    (fun n : ℕ ↦
      (ramseyNumber TauCeti.UniformHypergraph.branchingTightTreeThreeFin6 n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  ramseyNumber_isTheta_pow (Or.inl rfl)
    TauCeti.UniformHypergraph.branchingTightTreeThreeFin6_isTightTree.1
    isNontrivial_branchingTightTreeThreeFin6

end ThreeUniformWitnesses

/-! ### 3. Non-degenerate `4`-uniform path and branching tight-tree witnesses -/

section FourUniformWitnesses

/-- Branching `5`-edge non-trivial tight `4`-tree on `Fin 8` with central hyperedge `{0, 1, 2, 3}`
and four pendant hyperedges `{0, 1, 2, 4}`, `{0, 1, 3, 5}`, `{0, 2, 3, 6}`, and `{1, 2, 3, 7}`
attached to the four `3`-element facets of `{0, 1, 2, 3}`. -/
def branchingTightTreeFourFin8 : TauCeti.UniformHypergraph 4 (Fin 8) where
  edges := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 2, 3, 6}, {1, 2, 3, 7}}
  edge_card e he := by fin_cases he <;> decide

/-- Definitional unfolding of `branchingTightTreeFourFin8`. -/
lemma branchingTightTreeFourFin8_def :
    branchingTightTreeFourFin8 =
      { edges := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 2, 3, 6}, {1, 2, 3, 7}}
        edge_card := fun e he ↦ by fin_cases he <;> decide } := by rfl

/-- The hyperedge finset of `branchingTightTreeFourFin8`. -/
@[simp, grind =] lemma edges_branchingTightTreeFourFin8 :
    branchingTightTreeFourFin8.edges =
      {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 2, 3, 6}, {1, 2, 3, 7}} := by rfl

/-- `branchingTightTreeFourFin8` is a non-trivial `4`-uniform hypergraph. -/
theorem isNontrivial_branchingTightTreeFourFin8 : IsNontrivial branchingTightTreeFourFin8 := by
  rw [isNontrivial_iff, edges_branchingTightTreeFourFin8]
  exact ⟨insert_nonempty _ _, fun u ↦ by fin_cases u <;> decide⟩

/-- `branchingTightTreeFourFin8` is a `5`-edge non-trivial tight `4`-tree covering all of `Fin 8`
that is not isomorphic to the `5`-edge tight `4`-path `tightPath 4 8`. -/
theorem branchingTightTreeFourFin8_isTightTree :
    branchingTightTreeFourFin8.IsTightTree ∧
      IsNontrivial branchingTightTreeFourFin8 ∧
      #branchingTightTreeFourFin8.edges = 5 ∧
      branchingTightTreeFourFin8.edges.biUnion id = Finset.univ ∧
      ¬ branchingTightTreeFourFin8.IsIso (TauCeti.UniformHypergraph.tightPath 4 8) := by
  let seq : Fin 5 → Finset (Fin 8) := fun i ↦ match i with
    | ⟨0, _⟩ => {0, 1, 2, 3} | ⟨1, _⟩ => {0, 1, 2, 4} | ⟨2, _⟩ => {0, 1, 3, 5}
    | ⟨3, _⟩ => {0, 2, 3, 6} | ⟨4, _⟩ => {1, 2, 3, 7}
  have hT : branchingTightTreeFourFin8.IsTightTree := by
    refine TauCeti.UniformHypergraph.isTightTree_iff.mpr
      ⟨5, seq, TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mpr ⟨by decide, ?_, fun i hi ↦ ?_⟩⟩
    · ext e; rw [edges_branchingTightTreeFourFin8]
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, seq], ?_⟩
      rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
    · fin_cases i
      · exact absurd hi (Nat.lt_irrefl 0)
      · refine ⟨4, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
        fin_cases h <;> first | exact absurd hh (by decide) | decide
      · refine ⟨5, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
        fin_cases h <;> first | exact absurd hh (by decide) | decide
      · refine ⟨6, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
        fin_cases h <;> first | exact absurd hh (by decide) | decide
      · refine ⟨7, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
        fin_cases h <;> first | exact absurd hh (by decide) | decide
  refine ⟨hT, isNontrivial_branchingTightTreeFourFin8,
    by rw [edges_branchingTightTreeFourFin8]; decide,
    by rw [edges_branchingTightTreeFourFin8]; decide, ?_⟩
  rw [TauCeti.UniformHypergraph.isIso_iff]; rintro ⟨φ⟩
  have hdeg : ∀ u : Fin 8, branchingTightTreeFourFin8.degree u = 4 ∨
      branchingTightTreeFourFin8.degree u = 1 := fun u ↦ by
    rw [TauCeti.UniformHypergraph.degree_def, TauCeti.UniformHypergraph.incEdges_def,
      edges_branchingTightTreeFourFin8]
    fin_cases u <;> decide
  have hinc : (TauCeti.UniformHypergraph.tightPath 4 8).incEdges 1 =
      {TauCeti.UniformHypergraph.tightPathEdge 4 8 0,
       TauCeti.UniformHypergraph.tightPathEdge 4 8 1} := by
    ext f; simp only [TauCeti.UniformHypergraph.mem_incEdges_iff,
      TauCeti.UniformHypergraph.mem_tightPath_edges_iff, mem_insert, mem_singleton]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨⟨k, hk, rfl⟩, h1f⟩
      have hk' := TauCeti.UniformHypergraph.mem_tightPathEdge_iff.mp h1f
      rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> simp
    · rcases h with rfl | rfl <;>
        exact ⟨_, by omega, rfl⟩ |> fun h ↦
          ⟨h, TauCeti.UniformHypergraph.mem_tightPathEdge_iff.mpr ⟨by omega, by omega⟩⟩
  have hne01 : TauCeti.UniformHypergraph.tightPathEdge 4 8 0 ≠
      TauCeti.UniformHypergraph.tightPathEdge 4 8 1 := fun hEq ↦ by
    have := TauCeti.UniformHypergraph.tightPathEdge_injective
      (by omega : 1 ≤ 4) (by omega) (by omega) hEq
    omega
  have hdeg1 : (TauCeti.UniformHypergraph.tightPath 4 8).degree 1 = 2 := by
    rw [TauCeti.UniformHypergraph.degree_def, hinc, card_pair hne01]
  have hiso := φ.degree_eq (φ.toEquiv.symm 1)
  rw [← TauCeti.UniformHypergraph.Iso.coe_toEquiv, φ.toEquiv.apply_symm_apply, hdeg1] at hiso
  rcases hdeg (φ.toEquiv.symm 1) with h4 | h1 <;> omega

/-- Two-sided cubic Ramsey bounds instantiated on the `5`-edge tight `4`-path `tightPath 4 8` on
`Fin 8`. -/
theorem exists_ramseyNumber_bounds_tightPath_four_eight :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ 3 ≤
            (ramseyNumber (TauCeti.UniformHypergraph.tightPath 4 8) n : ℝ) ∧
          (ramseyNumber (TauCeti.UniformHypergraph.tightPath 4 8) n : ℝ) ≤
            c₂ * (n : ℝ) ^ 3 := by
  obtain ⟨hT, hnt, -⟩ := isTightTree_and_isNontrivial_tightPath_two_mul (by decide : 1 ≤ 4)
  exact exists_tightTree_ramseyNumber_bounds (Or.inr rfl) hT hnt

/-- Explicit two-sided cubic Ramsey bounds on `tightPath 4 8` (`5` hyperedges):
`(1 / 8000) * n ^ 3 ≤ ramseyNumber (tightPath 4 8) n ≤ 8 * (2 * e / 3) ^ 3 * n ^ 3` for `1 ≤ n`. -/
theorem ramseyNumber_explicit_bounds_tightPath_four_eight {n : ℕ} (hn : 1 ≤ n) :
    (1 / 8000 : ℝ) * (n : ℝ) ^ 3 ≤
        (ramseyNumber (TauCeti.UniformHypergraph.tightPath 4 8) n : ℝ) ∧
      (ramseyNumber (TauCeti.UniformHypergraph.tightPath 4 8) n : ℝ) ≤
        8 * (2 * Real.exp 1 / 3) ^ 3 * (n : ℝ) ^ 3 := by
  obtain ⟨hT, hnt, hk⟩ := isTightTree_and_isNontrivial_tightPath_two_mul (by decide : 1 ≤ 4)
  obtain ⟨hlow, hup⟩ := tightTree_ramseyNumber_explicit_bounds_four hT hnt hn
  exact ⟨hlow, hup.trans_eq (by rw [hk]; norm_num)⟩

/-- Asymptotic `Θ(n ^ 3)` growth of `ramseyNumber (tightPath 4 8) n`. -/
theorem ramseyNumber_isTheta_tightPath_four_eight :
    (fun n : ℕ ↦ (ramseyNumber (TauCeti.UniformHypergraph.tightPath 4 8) n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  obtain ⟨hT, hnt, -⟩ := isTightTree_and_isNontrivial_tightPath_two_mul (by decide : 1 ≤ 4)
  exact ramseyNumber_isTheta_pow (Or.inr rfl) hT hnt

/-- Two-sided cubic Ramsey bounds instantiated on the `5`-edge branching tight `4`-tree
`branchingTightTreeFourFin8` on `Fin 8` (non-isomorphic to `tightPath 4 8`). -/
theorem exists_ramseyNumber_bounds_branchingTightTreeFourFin8 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ n : ℕ, 1 ≤ n →
        c₁ * (n : ℝ) ^ 3 ≤ (ramseyNumber branchingTightTreeFourFin8 n : ℝ) ∧
          (ramseyNumber branchingTightTreeFourFin8 n : ℝ) ≤ c₂ * (n : ℝ) ^ 3 :=
  exists_tightTree_ramseyNumber_bounds (Or.inr rfl)
    branchingTightTreeFourFin8_isTightTree.1 isNontrivial_branchingTightTreeFourFin8

/-- Explicit two-sided cubic Ramsey bounds on `branchingTightTreeFourFin8` (`5` hyperedges):
`(1 / 8000) * n ^ 3 ≤ ramseyNumber branchingTightTreeFourFin8 n ≤ 8 * (2 * e / 3) ^ 3 * n ^ 3` for
`1 ≤ n`. -/
theorem ramseyNumber_explicit_bounds_branchingTightTreeFourFin8 {n : ℕ} (hn : 1 ≤ n) :
    (1 / 8000 : ℝ) * (n : ℝ) ^ 3 ≤ (ramseyNumber branchingTightTreeFourFin8 n : ℝ) ∧
      (ramseyNumber branchingTightTreeFourFin8 n : ℝ) ≤
        8 * (2 * Real.exp 1 / 3) ^ 3 * (n : ℝ) ^ 3 := by
  obtain ⟨hT, hnt, hk, -, -⟩ := branchingTightTreeFourFin8_isTightTree
  obtain ⟨hlow, hup⟩ := tightTree_ramseyNumber_explicit_bounds_four hT hnt hn
  exact ⟨hlow, hup.trans_eq (by rw [hk]; norm_num)⟩

/-- Asymptotic `Θ(n ^ 3)` growth of `ramseyNumber branchingTightTreeFourFin8 n`. -/
theorem ramseyNumber_isTheta_branchingTightTreeFourFin8 :
    (fun n : ℕ ↦ (ramseyNumber branchingTightTreeFourFin8 n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 3) :=
  ramseyNumber_isTheta_pow (Or.inr rfl)
    branchingTightTreeFourFin8_isTightTree.1 isNontrivial_branchingTightTreeFourFin8

end FourUniformWitnesses

/-! ### 4. Trivial tight-tree sharpness witnesses -/

section TrivialSharpnessWitnesses

/-- The `2`-edge `3`-uniform tight path `tightPath 3 4` on `Fin 4` is trivial (`¬ IsNontrivial`),
confirming that `2`-edge tight `3`-trees fall outside the `IsNontrivial` hypothesis. -/
theorem not_isNontrivial_tightPath_three_four :
    ¬ IsNontrivial (TauCeti.UniformHypergraph.tightPath 3 4) := by
  have hT := TauCeti.UniformHypergraph.tightPath_isTightTree (r := 3) (l := 4)
    (by decide) (by decide)
  have hk := TauCeti.UniformHypergraph.card_edges_tightPath (r := 3) (l := 4)
    (by decide) (by decide)
  exact not_isNontrivial_of_isTightTree_of_card_edges_le_two (by decide) hT hk.le

/-- The `2`-edge `4`-uniform tight path `tightPath 4 5` on `Fin 5` is trivial (`¬ IsNontrivial`),
confirming that `2`-edge tight `4`-trees fall outside the `IsNontrivial` hypothesis. -/
theorem not_isNontrivial_tightPath_four_five :
    ¬ IsNontrivial (TauCeti.UniformHypergraph.tightPath 4 5) := by
  have hT := TauCeti.UniformHypergraph.tightPath_isTightTree (r := 4) (l := 5)
    (by decide) (by decide)
  have hk := TauCeti.UniformHypergraph.card_edges_tightPath (r := 4) (l := 5)
    (by decide) (by decide)
  exact not_isNontrivial_of_isTightTree_of_card_edges_le_two (by decide) hT hk.le

/-- Branching `4`-edge tight `4`-tree on `Fin 7` with central hyperedge `{0, 1, 2, 3}` and three
pendant hyperedges `{0, 1, 2, 4}`, `{0, 1, 3, 5}`, and `{1, 2, 3, 6}`: vertex `1` belongs to all
four hyperedges, illustrating sharpness of the `r + 1 = 5` edge threshold for `IsNontrivial`. -/
def branchingTightTreeFourFin7 : TauCeti.UniformHypergraph 4 (Fin 7) where
  edges := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {1, 2, 3, 6}}
  edge_card e he := by fin_cases he <;> decide

/-- Definitional unfolding of `branchingTightTreeFourFin7`. -/
lemma branchingTightTreeFourFin7_def :
    branchingTightTreeFourFin7 =
      { edges := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {1, 2, 3, 6}}
        edge_card := fun e he ↦ by fin_cases he <;> decide } := by rfl

/-- The hyperedge finset of `branchingTightTreeFourFin7`. -/
@[simp, grind =] lemma edges_branchingTightTreeFourFin7 :
    branchingTightTreeFourFin7.edges =
      {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {1, 2, 3, 6}} := by rfl

/-- `branchingTightTreeFourFin7` is a `4`-edge tight `4`-tree on `Fin 7` that is still trivial
(`¬ IsNontrivial`, since vertex `1` belongs to every hyperedge), showing that `5` hyperedges is
sharp for non-triviality among tight `4`-trees. -/
theorem branchingTightTreeFourFin7_isTightTree_and_not_isNontrivial :
    branchingTightTreeFourFin7.IsTightTree ∧
      #branchingTightTreeFourFin7.edges = 4 ∧
      ¬ IsNontrivial branchingTightTreeFourFin7 := by
  let seq : Fin 4 → Finset (Fin 7) := fun i ↦ match i with
    | ⟨0, _⟩ => {0, 1, 2, 3} | ⟨1, _⟩ => {0, 1, 2, 4}
    | ⟨2, _⟩ => {0, 1, 3, 5} | ⟨3, _⟩ => {1, 2, 3, 6}
  have hT : branchingTightTreeFourFin7.IsTightTree := by
    refine TauCeti.UniformHypergraph.isTightTree_iff.mpr
      ⟨4, seq, TauCeti.UniformHypergraph.isTightTreeOrdering_iff.mpr ⟨by decide, ?_, fun i hi ↦ ?_⟩⟩
    · ext e; rw [edges_branchingTightTreeFourFin7]
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi, seq], ?_⟩
      rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · fin_cases i
      · exact absurd hi (Nat.lt_irrefl 0)
      · refine ⟨4, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
        fin_cases h <;> first | exact absurd hh (by decide) | decide
      · refine ⟨5, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
        fin_cases h <;> first | exact absurd hh (by decide) | decide
      · refine ⟨6, 0, by decide, by decide, fun h hh ↦ ?_, by decide⟩
        fin_cases h <;> first | exact absurd hh (by decide) | decide
  have hk : #branchingTightTreeFourFin7.edges = 4 := by
    rw [edges_branchingTightTreeFourFin7]; decide
  refine ⟨hT, hk, fun hnt ↦ ?_⟩
  have h5 := rank_add_one_le_card_edges_of_isTightTree_of_isNontrivial (by decide : 1 ≤ 4) hT hnt
  omega

end TrivialSharpnessWitnesses

end Papers.arxiv_2412_19461
