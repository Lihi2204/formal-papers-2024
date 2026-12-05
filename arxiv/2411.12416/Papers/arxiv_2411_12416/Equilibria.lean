/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo M. Colombo, Luca Giuzzi, Francesca
   Marcellini, "Nash Equilibria in Traffic Networks with Multiple Populations and
   Origins-Destinations", arXiv:2411.12416, https://arxiv.org/abs/2411.12416, DOI:
   https://doi.org/10.1007/s10957-025-02706-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2411_12416.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Monotonicity, Characterizations, and Global-Optimality Criteria for Nash Equilibria

Analytical properties, equivalence results, and global-minimization criteria for Nash equilibria in
the two-population multi-origin-destination traffic model of Colombo, Giuzzi, and Marcellini
(`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`,
Sections 2 and 4):

1. Quadratic-form row dominance for `0`/`1` matrices weighted by nonnegative diagonals
   (`transpose_diagonal_mul_self_le_diag`).
2. Route-shift monotonicity and local finiteness of route travel times (`hatTravelTime_shift_le`,
   `checkTravelTime_shift_le`, `le_hatTravelTime_shift_and_ne_top`,
   `le_checkTravelTime_shift_and_ne_top`, `le_hatTravelTime_shift_and_ne_top_of_pos`,
   `le_checkTravelTime_shift_and_ne_top_of_pos`) together with segment monotonicity toward simplex
   vertices (`monotoneOn_hatTravelTime_segment`, `monotoneOn_checkTravelTime_segment`).
3. Equivalence between Nash equilibria and `ε`-Nash equilibria under road-cost regularity
   (`TrafficNetwork.IsEpsNashEquilibrium.isNashEquilibrium`,
   `TrafficNetwork.IsNashEquilibrium.isEpsNashEquilibrium_of_isRoadCostPair`,
   `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1RoadCostPair`,
   `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC2RoadCostPair`,
   `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1OrC2`).
4. Sufficient conditions for global mean-travel-time minimizers to be Nash equilibria, paired with
   counterexamples showing the necessity of the non-overlapping third-route and finiteness
   hypotheses (`TrafficNetwork.IsEquilibriumState.isNashEquilibrium_of_isMinOn`,
   `exists_counterexample_globNash_ne1`,
   `TrafficNetwork.isNashEquilibrium_of_mem_extremePoints_of_isMinOn`,
   `exists_counterexample_globNash_ne2`).

## Main declarations

In `namespace Papers.arxiv_2411_12416`:
- `Papers.arxiv_2411_12416.transpose_diagonal_mul_self_le_diag`.
- `Papers.arxiv_2411_12416.TrafficNetwork.hatTravelTime_shift_le`,
  `Papers.arxiv_2411_12416.TrafficNetwork.checkTravelTime_shift_le`,
  `Papers.arxiv_2411_12416.TrafficNetwork.le_hatTravelTime_shift_and_ne_top`,
  `Papers.arxiv_2411_12416.TrafficNetwork.le_checkTravelTime_shift_and_ne_top`,
  `Papers.arxiv_2411_12416.TrafficNetwork.le_hatTravelTime_shift_and_ne_top_of_pos`,
  `Papers.arxiv_2411_12416.TrafficNetwork.le_checkTravelTime_shift_and_ne_top_of_pos`.
- `Papers.arxiv_2411_12416.TrafficNetwork.monotoneOn_hatTravelTime_segment`,
  `Papers.arxiv_2411_12416.TrafficNetwork.monotoneOn_checkTravelTime_segment`.
- `Papers.arxiv_2411_12416.TrafficNetwork.IsEpsNashEquilibrium.isNashEquilibrium`,
  `TrafficNetwork.IsNashEquilibrium.isEpsNashEquilibrium_of_isRoadCostPair`,
  `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isRoadCostPair`,
  `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1RoadCostPair`,
  `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC2RoadCostPair`,
  `Papers.arxiv_2411_12416.TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1OrC2`.
- `Papers.arxiv_2411_12416.TrafficNetwork.IsEquilibriumState.isNashEquilibrium_of_isMinOn`,
  `Papers.arxiv_2411_12416.exists_counterexample_globNash_ne1`,
  `Papers.arxiv_2411_12416.TrafficNetwork.isNashEquilibrium_of_mem_extremePoints_of_isMinOn`,
  `Papers.arxiv_2411_12416.exists_counterexample_globNash_ne2`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`):
- `\label{lem:gamma}` (lines 1915–1943): `transpose_diagonal_mul_self_le_diag`.
- `\label{lem:mono}`, `\eqref{eq:21}`, `\eqref{eq:27}`, `\eqref{eq:39}` (lines 574–610, 1945–1967):
  `TrafficNetwork.hatTravelTime_shift_le`, `TrafficNetwork.checkTravelTime_shift_le`,
  `TrafficNetwork.le_hatTravelTime_shift_and_ne_top`,
  `TrafficNetwork.le_checkTravelTime_shift_and_ne_top`,
  `TrafficNetwork.le_hatTravelTime_shift_and_ne_top_of_pos`,
  `TrafficNetwork.le_checkTravelTime_shift_and_ne_top_of_pos`.
- `\label{lem:monotone}` (lines 1971–2043):
  `TrafficNetwork.monotoneOn_hatTravelTime_segment`,
  `TrafficNetwork.monotoneOn_checkTravelTime_segment`.
- `\label{thm:convex}` (lines 663–673, 2045–2180):
  `TrafficNetwork.IsEpsNashEquilibrium.isNashEquilibrium`,
  `TrafficNetwork.IsNashEquilibrium.isEpsNashEquilibrium_of_isRoadCostPair`,
  `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1RoadCostPair`,
  `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC2RoadCostPair`,
  `TrafficNetwork.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1OrC2`.
- `\label{prop:GlobNash}`, `\eqref{eq:29}` (lines 678–701,
  2182–2269): `TrafficNetwork.IsEquilibriumState.isNashEquilibrium_of_isMinOn`,
  `exists_counterexample_globNash_ne1`,
  `TrafficNetwork.isNashEquilibrium_of_mem_extremePoints_of_isMinOn`,
  `exists_counterexample_globNash_ne2`.

## Formalization Notes

In `\label{prop:GlobNash}` (lines 678–701 and proof lines 2182–2269 of
`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`), two statement discrepancies arise
under the paper's standing assumptions:

1. In item `(NE1)`, line 2214 of the proof writes
   `T̂_ℓ(θ̂*, θ̌*) = T̂_ℓ(θ̂^ε, θ̌*)` for routes `ℓ ≠ i, j` when `ε` drivers shift from route `i`
   to route `j`. When `nHat ≥ 3` (or `nCheck ≥ 3`) and a positive-weight route `ℓ` shares roads
   with route `i` or route `j`, shifting traffic between `i` and `j` alters road loads along `ℓ`
   and can lower `T̂_ℓ(θ̂^ε, θ̌*)`. As verified in `exists_counterexample_globNash_ne1` on a
   4-junction, 5-road Wheatstone network satisfying `ConditionIR`, `IsC1RoadCostPair`, and
   `IsC2RoadCostPair`, the state `θ* = (![1/2, 1/2, 0], ![1/2, 1/2, 0])` is a finite-cost
   equilibrium state minimizing both mean travel times (`15`), yet the unused zigzag route has
   travel time `12 < 15`. Adding `n ≤ 2` or pairwise road-disjointness of routes repairs `(NE1)`
   (`TrafficNetwork.IsEquilibriumState.isNashEquilibrium_of_isMinOn`).
2. In item `(NE2)` — and likewise `(NE1)` when `⊤` costs occur — road costs in
   `(C1)` may take value `⊤`. At an extreme point no third route carries positive weight, so no
   route-disjointness condition is needed; however, if every simplex state incurs infinite mean
   travel time `⊤`, `\eqref{eq:29}` holds trivially while an unused route at `θ*` can still have
   finite travel time, preventing cancellation of `(1 - ε) T_M(θ*)` on lines 2258–2267. This is
   demonstrated in `exists_counterexample_globNash_ne2` on a parallel 2-road network satisfying
   `ConditionIR` and `IsC1RoadCostPair` at `θ* = (![1, 0], ![1, 0])`. Requiring finite mean travel
   times `hatMeanTravelTime ≠ ⊤` and `checkMeanTravelTime ≠ ⊤` at `θ*` repairs `(NE2)`
   (`TrafficNetwork.isNashEquilibrium_of_mem_extremePoints_of_isMinOn`).
-/

@[expose] public section

open Filter Finset Matrix Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2411_12416

/-! ### 1. Incidence Quadratic-Form Dominance -/

/-- For any `0`/`1` matrix `Γ` and nonnegative diagonal weights `d`, every entry `(j, i)` of
`Γᵀ * Matrix.diagonal d * Γ` is bounded above by the diagonal entry `(j, j)`. -/
theorem transpose_diagonal_mul_self_le_diag {N n : ℕ} (Γ : Matrix (Fin N) (Fin n) ℝ)
    (hΓ : ∀ k i, Γ k i = 0 ∨ Γ k i = 1) (d : Fin N → ℝ) (hd : ∀ k, 0 ≤ d k)
    (i j : Fin n) :
    (Γᵀ * Matrix.diagonal d * Γ) j i ≤ (Γᵀ * Matrix.diagonal d * Γ) j j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hdk := hd k
  rcases hΓ k i with hi | hi <;> rcases hΓ k j with hj | hj <;>
    simp only [hi, hj, mul_zero, zero_mul, mul_one] <;> linarith

/-! ### 2. Route-Shift Monotonicity and Segment Monotonicity -/

private lemma shift_sub_add_eq {m : ℕ} (w : Fin m → ℝ) (ε : ℝ) (i j : Fin m) :
    w + ε • Pi.single j (1 : ℝ) - ε • Pi.single i (1 : ℝ) =
      w - ε • Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ) := by
  abel

private lemma shift_mem_simplex {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ simplex m) {i j : Fin m}
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ w i) :
    w - ε • Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ) ∈ simplex m := by
  refine mem_simplex_iff.mpr ⟨fun k ↦ ?_, ?_⟩
  · have hwk : 0 ≤ w k := nonneg_of_mem_simplex hw k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j
      · subst hkj; simp only [Pi.single_eq_same, mul_one]; linarith
      · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hkj, mul_one, mul_zero, add_zero]
        linarith
    · by_cases hkj : k = j
      · subst hkj
        simp only [Pi.single_eq_of_ne hki, Pi.single_eq_same, mul_zero, sub_zero, mul_one]
        linarith
      · simp only [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, mul_zero, sub_zero, add_zero]
        exact hwk
  · simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_eq_one_of_mem_simplex hw]

private lemma norm_shift_sub_le {m : ℕ} (w : Fin m → ℝ) (i j : Fin m) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖(w - ε • Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ)) - w‖ ≤ ε := by
  refine (pi_norm_le_iff_of_nonneg hε).mpr fun k ↦ ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  by_cases hki : k = i
  · subst hki
    by_cases hkj : k = j
    · subst hkj; simpa using hε
    · simp [Pi.single_eq_of_ne hkj, abs_of_nonneg hε]
  · by_cases hkj : k = j
    · subst hkj; simp [Pi.single_eq_of_ne hki, abs_of_nonneg hε]
    · simpa [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj] using hε

private lemma mulVec_shift_apply {N m : ℕ} (M : Matrix (Fin N) (Fin m) ℝ) (w : Fin m → ℝ)
    (ε : ℝ) (i j : Fin m) (h : Fin N) :
    (M *ᵥ (w - ε • Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ))) h =
      (M *ᵥ w) h + ε * (M h j - M h i) := by
  simp only [mulVec_add, mulVec_sub, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
  ring

private lemma mulVec_shift_le_of_mem {J N m : ℕ} {src dst : Fin N → Fin J}
    (routes : Fin m → RoadRoute src dst) (M : Matrix (Fin N) (Fin m) ℝ)
    (hM : ∀ h k, M h k = if h ∈ (routes k).roads then 1 else 0)
    (w : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (i j : Fin m) {h : Fin N}
    (hh : h ∈ (routes i).roads) :
    (M *ᵥ (w - ε • Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ))) h ≤ (M *ᵥ w) h := by
  rw [mulVec_shift_apply]
  have hi : M h i = 1 := by simp [hM, hh]
  have hj : M h j ≤ 1 := by by_cases hhj : h ∈ (routes j).roads <;> simp [hM, hhj]
  nlinarith

private lemma le_mulVec_shift_of_mem {J N m : ℕ} {src dst : Fin N → Fin J}
    (routes : Fin m → RoadRoute src dst) (M : Matrix (Fin N) (Fin m) ℝ)
    (hM : ∀ h k, M h k = if h ∈ (routes k).roads then 1 else 0)
    (w : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (i j : Fin m) {h : Fin N}
    (hh : h ∈ (routes j).roads) :
    (M *ᵥ w) h ≤ (M *ᵥ (w - ε • Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ))) h := by
  rw [mulVec_shift_apply]
  have hj : M h j = 1 := by simp [hM, hh]
  have hi : M h i ≤ 1 := by by_cases hhi : h ∈ (routes i).roads <;> simp [hM, hhi]
  nlinarith

namespace TrafficNetwork

section Monotonicity

variable {J N nHat nCheck : ℕ}

private lemma hatTravelTime_shift_le_of_mem
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcosts : IsRoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) {i j : Fin nHat} {ε : ℝ} (hε : 0 ≤ ε)
    (hmem : θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nHat) :
    net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) i ≤
      net.hatTravelTime costs θ i := by
  rw [net.hatTravelTime_eq_sum_toFinset, net.hatTravelTime_eq_sum_toFinset]
  refine Finset.sum_le_sum fun h hh ↦
    (hcosts h).1.isWeaklyIncreasingBoth.mono_fst (net.hatIncidence_mulVec_mem_Icc hmem h)
      (net.hatIncidence_mulVec_mem_Icc hθ.1 h) (net.checkIncidence_mulVec_mem_Icc hθ.2 h) ?_
  exact mulVec_shift_le_of_mem net.hatRoutes net.hatIncidence net.hatIncidence_apply θ.1 hε i j
    (List.mem_toFinset.mp hh)

private lemma checkTravelTime_shift_le_of_mem
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcosts : IsRoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) {i j : Fin nCheck} {ε : ℝ} (hε : 0 ≤ ε)
    (hmem : θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nCheck) :
    net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) i ≤
      net.checkTravelTime costs θ i := by
  rw [net.checkTravelTime_eq_sum_toFinset, net.checkTravelTime_eq_sum_toFinset]
  refine Finset.sum_le_sum fun h hh ↦
    (hcosts h).2.isWeaklyIncreasingBoth.mono_snd (net.hatIncidence_mulVec_mem_Icc hθ.1 h)
      (net.checkIncidence_mulVec_mem_Icc hmem h) (net.checkIncidence_mulVec_mem_Icc hθ.2 h) ?_
  exact mulVec_shift_le_of_mem net.checkRoutes net.checkIncidence net.checkIncidence_apply θ.2 hε
    i j (List.mem_toFinset.mp hh)

private lemma le_hatTravelTime_shift_of_mem
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcosts : IsRoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) {i j : Fin nHat} {ε : ℝ} (hε : 0 ≤ ε)
    (hmem : θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nHat) :
    net.hatTravelTime costs θ j ≤
      net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) j := by
  rw [net.hatTravelTime_eq_sum_toFinset, net.hatTravelTime_eq_sum_toFinset]
  refine Finset.sum_le_sum fun h hh ↦
    (hcosts h).1.isWeaklyIncreasingBoth.mono_fst (net.hatIncidence_mulVec_mem_Icc hθ.1 h)
      (net.hatIncidence_mulVec_mem_Icc hmem h) (net.checkIncidence_mulVec_mem_Icc hθ.2 h) ?_
  exact le_mulVec_shift_of_mem net.hatRoutes net.hatIncidence net.hatIncidence_apply θ.1 hε i j
    (List.mem_toFinset.mp hh)

private lemma le_checkTravelTime_shift_of_mem
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcosts : IsRoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) {i j : Fin nCheck} {ε : ℝ} (hε : 0 ≤ ε)
    (hmem : θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nCheck) :
    net.checkTravelTime costs θ j ≤
      net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) j := by
  rw [net.checkTravelTime_eq_sum_toFinset, net.checkTravelTime_eq_sum_toFinset]
  refine Finset.sum_le_sum fun h hh ↦
    (hcosts h).2.isWeaklyIncreasingBoth.mono_snd (net.hatIncidence_mulVec_mem_Icc hθ.1 h)
      (net.checkIncidence_mulVec_mem_Icc hθ.2 h) (net.checkIncidence_mulVec_mem_Icc hmem h) ?_
  exact le_mulVec_shift_of_mem net.checkRoutes net.checkIncidence net.checkIncidence_apply θ.2 hε
    i j (List.mem_toFinset.mp hh)

/-- Under Condition `(C1)`, shifting a sufficiently small nonnegative fraction `ε` of hat drivers
from a positive-weight finite-cost route `i` to route `j` preserves `simplex nHat` and does not
increase the hat travel time along route `i`. -/
theorem hatTravelTime_shift_le (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hC1 : IsC1RoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) {i j : Fin nHat}
    (hθi : 0 < θ.1 i) (hfin : net.hatTravelTime costs θ i ≠ ⊤) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ,
      θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nHat ∧
        net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) i ≤
          net.hatTravelTime costs θ i := by
  refine ⟨θ.1 i, hθi, fun ε hε ↦ ?_⟩
  have hmem : θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nHat :=
    shift_mem_simplex hθ.1 hε.1 hε.2
  have hle := net.hatTravelTime_shift_le_of_mem costs hC1.isRoadCostPair hθ hε.1 hmem
  have hfin' : net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) i ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hle
  exact ⟨hmem, (ENNReal.toReal_le_toReal hfin' hfin).mp (ENNReal.toReal_mono hfin hle)⟩

/-- Under Condition `(C1)`, shifting a sufficiently small nonnegative fraction `ε` of check drivers
from a positive-weight finite-cost route `i` to route `j` preserves `simplex nCheck` and does not
increase the check travel time along route `i`. -/
theorem checkTravelTime_shift_le (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hC1 : IsC1RoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) {i j : Fin nCheck}
    (hθi : 0 < θ.2 i) (hfin : net.checkTravelTime costs θ i ≠ ⊤) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ,
      θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nCheck ∧
        net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) i ≤
          net.checkTravelTime costs θ i := by
  refine ⟨θ.2 i, hθi, fun ε hε ↦ ?_⟩
  have hmem : θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nCheck :=
    shift_mem_simplex hθ.2 hε.1 hε.2
  have hle := net.checkTravelTime_shift_le_of_mem costs hC1.isRoadCostPair hθ hε.1 hmem
  have hfin' :
      net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) i ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hle
  exact ⟨hmem, (ENNReal.toReal_le_toReal hfin' hfin).mp (ENNReal.toReal_mono hfin hle)⟩

/-- Under Condition `(C1)`, when `θ.1 j < 1` and `net.hatTravelTime costs θ j ≠ ⊤`, every
sufficiently small simplex-preserving shift `θ.1 + ε • Pi.single j 1 - ε • Pi.single i 1` weakly
increases `hatTravelTime` along route `j` while keeping it finite. -/
theorem le_hatTravelTime_shift_and_ne_top (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (hC1 : IsC1RoadCostPair costs)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck)
    {i j : Fin nHat} (hθj : θ.1 j < 1) (hfin : net.hatTravelTime costs θ j ≠ ⊤) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ,
      θ.1 + ε • Pi.single j 1 - ε • Pi.single i 1 ∈ simplex nHat →
        net.hatTravelTime costs θ j ≤
          net.hatTravelTime costs (θ.1 + ε • Pi.single j 1 - ε • Pi.single i 1, θ.2) j ∧
        net.hatTravelTime costs (θ.1 + ε • Pi.single j 1 - ε • Pi.single i 1, θ.2) j ≠ ⊤ := by
  have hev : ∀ᶠ θ' in 𝓝[simplex nHat ×ˢ simplex nCheck] θ, net.hatTravelTime costs θ' j ≠ ⊤ :=
    (net.continuousOn_hatTravelTime costs hC1.isRoadCostPair.isContinuousRoadCostPair j) θ hθ
      (ENNReal.isOpen_ne_top.mem_nhds hfin)
  obtain ⟨r, hr, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  refine ⟨min (r / 2) (1 - θ.1 j), lt_min (half_pos hr) (sub_pos.mpr hθj), fun ε hε hmem ↦ ?_⟩
  rw [shift_sub_add_eq] at hmem ⊢
  refine ⟨net.le_hatTravelTime_shift_of_mem costs hC1.isRoadCostPair hθ hε.1 hmem, hball ⟨?_,
    ⟨hmem, hθ.2⟩⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
  exact (norm_shift_sub_le θ.1 i j hε.1).trans_lt
    (lt_of_le_of_lt (hε.2.trans (min_le_left _ _)) (half_lt_self hr))

/-- Under Condition `(C1)`, when `θ.2 j < 1` and `net.checkTravelTime costs θ j ≠ ⊤`, every
sufficiently small simplex-preserving shift `θ.2 + ε • Pi.single j 1 - ε • Pi.single i 1` weakly
increases `checkTravelTime` along route `j` while keeping it finite. -/
theorem le_checkTravelTime_shift_and_ne_top (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (hC1 : IsC1RoadCostPair costs)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck)
    {i j : Fin nCheck} (hθj : θ.2 j < 1) (hfin : net.checkTravelTime costs θ j ≠ ⊤) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ,
      θ.2 + ε • Pi.single j 1 - ε • Pi.single i 1 ∈ simplex nCheck →
        net.checkTravelTime costs θ j ≤
          net.checkTravelTime costs (θ.1, θ.2 + ε • Pi.single j 1 - ε • Pi.single i 1) j ∧
        net.checkTravelTime costs (θ.1, θ.2 + ε • Pi.single j 1 - ε • Pi.single i 1) j ≠ ⊤ := by
  have hev : ∀ᶠ θ' in 𝓝[simplex nHat ×ˢ simplex nCheck] θ, net.checkTravelTime costs θ' j ≠ ⊤ :=
    (net.continuousOn_checkTravelTime costs hC1.isRoadCostPair.isContinuousRoadCostPair j) θ hθ
      (ENNReal.isOpen_ne_top.mem_nhds hfin)
  obtain ⟨r, hr, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  refine ⟨min (r / 2) (1 - θ.2 j), lt_min (half_pos hr) (sub_pos.mpr hθj), fun ε hε hmem ↦ ?_⟩
  rw [shift_sub_add_eq] at hmem ⊢
  refine ⟨net.le_checkTravelTime_shift_of_mem costs hC1.isRoadCostPair hθ hε.1 hmem, hball ⟨?_,
    ⟨hθ.1, hmem⟩⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
  exact (norm_shift_sub_le θ.2 i j hε.1).trans_lt
    (lt_of_le_of_lt (hε.2.trans (min_le_left _ _)) (half_lt_self hr))

/-- Under Condition `(C1)`, when `0 < θ.1 i` and `net.hatTravelTime costs θ j ≠ ⊤`, every
sufficiently small nonnegative shift `θ.1 + ε • Pi.single j 1 - ε • Pi.single i 1` lies in
`simplex nHat`, weakly increases `hatTravelTime` along route `j`, and keeps it finite. -/
theorem le_hatTravelTime_shift_and_ne_top_of_pos (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (hC1 : IsC1RoadCostPair costs)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck)
    {i j : Fin nHat} (hθi : 0 < θ.1 i) (hfin : net.hatTravelTime costs θ j ≠ ⊤) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ,
      θ.1 + ε • Pi.single j 1 - ε • Pi.single i 1 ∈ simplex nHat ∧
        net.hatTravelTime costs θ j ≤
          net.hatTravelTime costs (θ.1 + ε • Pi.single j 1 - ε • Pi.single i 1, θ.2) j ∧
        net.hatTravelTime costs (θ.1 + ε • Pi.single j 1 - ε • Pi.single i 1, θ.2) j ≠ ⊤ := by
  have hev : ∀ᶠ θ' in 𝓝[simplex nHat ×ˢ simplex nCheck] θ, net.hatTravelTime costs θ' j ≠ ⊤ :=
    (net.continuousOn_hatTravelTime costs hC1.isRoadCostPair.isContinuousRoadCostPair j) θ hθ
      (ENNReal.isOpen_ne_top.mem_nhds hfin)
  obtain ⟨r, hr, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  refine ⟨min (r / 2) (θ.1 i), lt_min (half_pos hr) hθi, fun ε hε ↦ ?_⟩
  rw [shift_sub_add_eq]
  have hmem : θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nHat :=
    shift_mem_simplex hθ.1 hε.1 (hε.2.trans (min_le_right _ _))
  refine ⟨hmem, net.le_hatTravelTime_shift_of_mem costs hC1.isRoadCostPair hθ hε.1 hmem,
    hball ⟨?_, ⟨hmem, hθ.2⟩⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
  exact (norm_shift_sub_le θ.1 i j hε.1).trans_lt
    (lt_of_le_of_lt (hε.2.trans (min_le_left _ _)) (half_lt_self hr))

/-- Under Condition `(C1)`, when `0 < θ.2 i` and `net.checkTravelTime costs θ j ≠ ⊤`, every
sufficiently small nonnegative shift `θ.2 + ε • Pi.single j 1 - ε • Pi.single i 1` lies in
`simplex nCheck`, weakly increases `checkTravelTime` along route `j`, and keeps it finite. -/
theorem le_checkTravelTime_shift_and_ne_top_of_pos (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (hC1 : IsC1RoadCostPair costs)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck)
    {i j : Fin nCheck} (hθi : 0 < θ.2 i) (hfin : net.checkTravelTime costs θ j ≠ ⊤) :
    ∃ δ > 0, ∀ ε ∈ Set.Icc (0 : ℝ) δ,
      θ.2 + ε • Pi.single j 1 - ε • Pi.single i 1 ∈ simplex nCheck ∧
        net.checkTravelTime costs θ j ≤
          net.checkTravelTime costs (θ.1, θ.2 + ε • Pi.single j 1 - ε • Pi.single i 1) j ∧
        net.checkTravelTime costs (θ.1, θ.2 + ε • Pi.single j 1 - ε • Pi.single i 1) j ≠ ⊤ := by
  have hev : ∀ᶠ θ' in 𝓝[simplex nHat ×ˢ simplex nCheck] θ, net.checkTravelTime costs θ' j ≠ ⊤ :=
    (net.continuousOn_checkTravelTime costs hC1.isRoadCostPair.isContinuousRoadCostPair j) θ hθ
      (ENNReal.isOpen_ne_top.mem_nhds hfin)
  obtain ⟨r, hr, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev
  refine ⟨min (r / 2) (θ.2 i), lt_min (half_pos hr) hθi, fun ε hε ↦ ?_⟩
  rw [shift_sub_add_eq]
  have hmem : θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1 ∈ simplex nCheck :=
    shift_mem_simplex hθ.2 hε.1 (hε.2.trans (min_le_right _ _))
  refine ⟨hmem, net.le_checkTravelTime_shift_of_mem costs hC1.isRoadCostPair hθ hε.1 hmem,
    hball ⟨?_, ⟨hθ.1, hmem⟩⟩⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
  exact (norm_shift_sub_le θ.2 i j hε.1).trans_lt
    (lt_of_le_of_lt (hε.2.trans (min_le_left _ _)) (half_lt_self hr))

private lemma mulVec_segment_le {J N m : ℕ} {src dst : Fin N → Fin J}
    (routes : Fin m → RoadRoute src dst) (M : Matrix (Fin N) (Fin m) ℝ)
    (hM : ∀ h k, M h k = if h ∈ (routes k).roads then 1 else 0)
    {w : Fin m → ℝ} (hw : w ∈ simplex m) (j : Fin m) {h : Fin N} (hh : h ∈ (routes j).roads)
    {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) :
    (M *ᵥ (σ₁ • Pi.single j (1 : ℝ) + (1 - σ₁) • w)) h ≤
      (M *ᵥ (σ₂ • Pi.single j (1 : ℝ) + (1 - σ₂) • w)) h := by
  have hj : M h j = 1 := by simp [hM, hh]
  have hw_le : (M *ᵥ w) h ≤ 1 := by
    rw [Matrix.mulVec, dotProduct]
    calc ∑ k, M h k * w k
        ≤ ∑ k, 1 * w k := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (by by_cases hhk : h ∈ (routes k).roads <;> simp [hM, hhk])
            (nonneg_of_mem_simplex hw k)
      _ = 1 := by simpa using sum_eq_one_of_mem_simplex hw
  simp only [mulVec_add, mulVec_smul, mulVec_single_one, Pi.add_apply, Pi.smul_apply,
    Matrix.col_apply, smul_eq_mul, hj]
  nlinarith

/-- Under Condition `(C1)`, moving the hat population distribution linearly from `θ.1` toward the
pure-route vertex `Pi.single j 1` weakly increases `hatTravelTime` along route `j` on `[0, 1]`. -/
theorem monotoneOn_hatTravelTime_segment (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (hC1 : IsC1RoadCostPair costs)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck)
    (j : Fin nHat) :
    MonotoneOn
      (fun σ : ℝ ↦ net.hatTravelTime costs (σ • Pi.single j 1 + (1 - σ) • θ.1, θ.2) j)
      (Set.Icc 0 1) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hσ
  dsimp only
  have hm₁ : σ₁ • Pi.single j 1 + (1 - σ₁) • θ.1 ∈ simplex nHat :=
    (convex_simplex nHat) (single_mem_simplex j) hθ.1 hσ₁.1 (sub_nonneg.mpr hσ₁.2)
      (add_sub_cancel σ₁ 1)
  have hm₂ : σ₂ • Pi.single j 1 + (1 - σ₂) • θ.1 ∈ simplex nHat :=
    (convex_simplex nHat) (single_mem_simplex j) hθ.1 hσ₂.1 (sub_nonneg.mpr hσ₂.2)
      (add_sub_cancel σ₂ 1)
  rw [net.hatTravelTime_eq_sum_toFinset, net.hatTravelTime_eq_sum_toFinset]
  refine Finset.sum_le_sum fun h hh ↦
    (hC1.isRoadCostPair h).1.isWeaklyIncreasingBoth.mono_fst
      (net.hatIncidence_mulVec_mem_Icc hm₁ h) (net.hatIncidence_mulVec_mem_Icc hm₂ h)
      (net.checkIncidence_mulVec_mem_Icc hθ.2 h) ?_
  exact mulVec_segment_le net.hatRoutes net.hatIncidence net.hatIncidence_apply hθ.1 j
    (List.mem_toFinset.mp hh) hσ

/-- Under Condition `(C1)`, moving the check population distribution linearly from `θ.2` toward
the pure-route vertex `Pi.single i 1` weakly increases `checkTravelTime` along route `i` on
`[0, 1]`. -/
theorem monotoneOn_checkTravelTime_segment (net : TrafficNetwork J N nHat nCheck)
    (costs : RoadCostPair N) (hC1 : IsC1RoadCostPair costs)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)} (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck)
    (i : Fin nCheck) :
    MonotoneOn
      (fun σ : ℝ ↦ net.checkTravelTime costs (θ.1, σ • Pi.single i 1 + (1 - σ) • θ.2) i)
      (Set.Icc 0 1) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hσ
  dsimp only
  have hm₁ : σ₁ • Pi.single i 1 + (1 - σ₁) • θ.2 ∈ simplex nCheck :=
    (convex_simplex nCheck) (single_mem_simplex i) hθ.2 hσ₁.1 (sub_nonneg.mpr hσ₁.2)
      (add_sub_cancel σ₁ 1)
  have hm₂ : σ₂ • Pi.single i 1 + (1 - σ₂) • θ.2 ∈ simplex nCheck :=
    (convex_simplex nCheck) (single_mem_simplex i) hθ.2 hσ₂.1 (sub_nonneg.mpr hσ₂.2)
      (add_sub_cancel σ₂ 1)
  rw [net.checkTravelTime_eq_sum_toFinset, net.checkTravelTime_eq_sum_toFinset]
  refine Finset.sum_le_sum fun h hh ↦
    (hC1.isRoadCostPair h).2.isWeaklyIncreasingBoth.mono_snd
      (net.hatIncidence_mulVec_mem_Icc hθ.1 h) (net.checkIncidence_mulVec_mem_Icc hm₁ h)
      (net.checkIncidence_mulVec_mem_Icc hm₂ h) ?_
  exact mulVec_segment_le net.checkRoutes net.checkIncidence net.checkIncidence_apply hθ.2 i
    (List.mem_toFinset.mp hh) hσ

end Monotonicity

/-! ### 3. Equivalence of Nash and `ε`-Nash Equilibria -/

section EpsNashEquivalence

variable {J N nHat nCheck : ℕ}

private lemma le_hatTravelTime_of_eventually_shift_le
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcont : IsContinuousRoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) {i j : Fin nHat} {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ θ.1 i) {c : ℝ≥0∞}
    (hle : ∀ ε ∈ Set.Ioc (0 : ℝ) δ,
      c ≤ net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) j) :
    c ≤ net.hatTravelTime costs θ j := by
  let γ : ℝ → (Fin nHat → ℝ) × (Fin nCheck → ℝ) :=
    fun ε ↦ (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2)
  have hγ0 : γ 0 = θ := by ext <;> simp [γ]
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_tendsto : Tendsto γ (𝓝[>] 0) (𝓝[simplex nHat ×ˢ simplex nCheck] θ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hγ0 ▸ hγ_cont.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
    exact ⟨shift_mem_simplex hθ.1 hε.1.le (hε.2.trans hδ_le), hθ.2⟩
  have hT_tendsto :
      Tendsto (fun ε ↦ net.hatTravelTime costs (γ ε) j) (𝓝[>] 0)
        (𝓝 (net.hatTravelTime costs θ j)) :=
    ((net.continuousOn_hatTravelTime costs hcont j) θ hθ).tendsto.comp hγ_tendsto
  exact ge_of_tendsto hT_tendsto (Filter.eventually_of_mem (Ioc_mem_nhdsGT hδ) hle)

private lemma le_checkTravelTime_of_eventually_shift_le
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcont : IsContinuousRoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : θ ∈ simplex nHat ×ˢ simplex nCheck) {i j : Fin nCheck} {δ : ℝ} (hδ : 0 < δ)
    (hδ_le : δ ≤ θ.2 i) {c : ℝ≥0∞}
    (hle : ∀ ε ∈ Set.Ioc (0 : ℝ) δ,
      c ≤ net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) j) :
    c ≤ net.checkTravelTime costs θ j := by
  let γ : ℝ → (Fin nHat → ℝ) × (Fin nCheck → ℝ) :=
    fun ε ↦ (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1)
  have hγ0 : γ 0 = θ := by ext <;> simp [γ]
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_tendsto : Tendsto γ (𝓝[>] 0) (𝓝[simplex nHat ×ˢ simplex nCheck] θ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hγ0 ▸ hγ_cont.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT hδ] with ε hε
    exact ⟨hθ.1, shift_mem_simplex hθ.2 hε.1.le (hε.2.trans hδ_le)⟩
  have hT_tendsto :
      Tendsto (fun ε ↦ net.checkTravelTime costs (γ ε) j) (𝓝[>] 0)
        (𝓝 (net.checkTravelTime costs θ j)) :=
    ((net.continuousOn_checkTravelTime costs hcont j) θ hθ).tendsto.comp hγ_tendsto
  exact ge_of_tendsto hT_tendsto (Filter.eventually_of_mem (Ioc_mem_nhdsGT hδ) hle)

/-- Under continuous road travel times on `[0, 1]²`, every `ε`-Nash equilibrium is a Nash
equilibrium. -/
theorem IsEpsNashEquilibrium.isNashEquilibrium
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsEpsNashEquilibrium costs θ) (hcont : IsContinuousRoadCostPair costs) :
    net.IsNashEquilibrium costs θ := by
  obtain ⟨heq, εBar, hεBar, hshift⟩ := (net.isEpsNashEquilibrium_iff costs θ).mp hθ
  refine (net.isNashEquilibrium_iff_forall_le costs θ).mpr ⟨heq.mem_prod, fun j ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨i, hi⟩ := exists_pos_of_mem_simplex heq.hat_mem_simplex
    rw [← heq.hatTravelTime_eq_hatMeanTravelTime hi.ne']
    exact net.le_hatTravelTime_of_eventually_shift_le costs hcont heq.mem_prod
      (lt_min hεBar hi) (min_le_right _ _) fun ε hε ↦
        (hshift ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩).1 i j
          (shift_mem_simplex heq.hat_mem_simplex hε.1.le (hε.2.trans (min_le_right _ _)))
  · obtain ⟨i, hi⟩ := exists_pos_of_mem_simplex heq.check_mem_simplex
    rw [← heq.checkTravelTime_eq_checkMeanTravelTime hi.ne']
    exact net.le_checkTravelTime_of_eventually_shift_le costs hcont heq.mem_prod
      (lt_min hεBar hi) (min_le_right _ _) fun ε hε ↦
        (hshift ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩).2 i j
          (shift_mem_simplex heq.check_mem_simplex hε.1.le (hε.2.trans (min_le_right _ _)))

/-- When all road costs belong to `\mathcal{C}` (`IsRoadCostPair`), every Nash equilibrium is an
`ε`-Nash equilibrium. -/
theorem IsNashEquilibrium.isEpsNashEquilibrium_of_isRoadCostPair
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsNashEquilibrium costs θ) (hcosts : IsRoadCostPair costs) :
    net.IsEpsNashEquilibrium costs θ := by
  refine (net.isEpsNashEquilibrium_iff costs θ).mpr
    ⟨hθ.isEquilibriumState, 1, zero_lt_one, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · intro i j hmem
    by_cases hij : i = j
    · subst hij; simp
    · have hi_pos : 0 < θ.1 i := by
        have hnonneg := nonneg_of_mem_simplex hmem i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hij, mul_one, mul_zero, add_zero] at hnonneg
        linarith [hε.1]
      calc net.hatTravelTime costs θ i
          = net.hatMeanTravelTime costs θ :=
            hθ.isEquilibriumState.hatTravelTime_eq_hatMeanTravelTime hi_pos.ne'
        _ ≤ net.hatTravelTime costs θ j := hθ.hatMeanTravelTime_le j
        _ ≤ net.hatTravelTime costs (θ.1 - ε • Pi.single i 1 + ε • Pi.single j 1, θ.2) j :=
            net.le_hatTravelTime_shift_of_mem costs hcosts hθ.isEquilibriumState.mem_prod
              hε.1.le hmem
  · intro i j hmem
    by_cases hij : i = j
    · subst hij; simp
    · have hi_pos : 0 < θ.2 i := by
        have hnonneg := nonneg_of_mem_simplex hmem i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
          Pi.single_eq_of_ne hij, mul_one, mul_zero, add_zero] at hnonneg
        linarith [hε.1]
      calc net.checkTravelTime costs θ i
          = net.checkMeanTravelTime costs θ :=
            hθ.isEquilibriumState.checkTravelTime_eq_checkMeanTravelTime hi_pos.ne'
        _ ≤ net.checkTravelTime costs θ j := hθ.checkMeanTravelTime_le j
        _ ≤ net.checkTravelTime costs (θ.1, θ.2 - ε • Pi.single i 1 + ε • Pi.single j 1) j :=
            net.le_checkTravelTime_shift_of_mem costs hcosts hθ.isEquilibriumState.mem_prod
              hε.1.le hmem

/-- For road cost pairs in `\mathcal{C}`, Nash equilibria and `ε`-Nash equilibria coincide. -/
theorem isNashEquilibrium_iff_isEpsNashEquilibrium_of_isRoadCostPair
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hcosts : IsRoadCostPair costs) (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) :
    net.IsNashEquilibrium costs θ ↔ net.IsEpsNashEquilibrium costs θ :=
  ⟨fun h ↦ h.isEpsNashEquilibrium_of_isRoadCostPair hcosts,
    fun h ↦ h.isNashEquilibrium hcosts.isContinuousRoadCostPair⟩

/-- Under Condition `(C1)`, Nash equilibria and `ε`-Nash equilibria coincide. -/
theorem isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1RoadCostPair
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hC1 : IsC1RoadCostPair costs) (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) :
    net.IsNashEquilibrium costs θ ↔ net.IsEpsNashEquilibrium costs θ :=
  net.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isRoadCostPair costs hC1.isRoadCostPair θ

/-- Under Condition `(C2)`, Nash equilibria and `ε`-Nash equilibria coincide. -/
theorem isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC2RoadCostPair
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hC2 : IsC2RoadCostPair costs) (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) :
    net.IsNashEquilibrium costs θ ↔ net.IsEpsNashEquilibrium costs θ :=
  net.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isRoadCostPair costs hC2.isRoadCostPair θ

/-- When each hat and check road cost satisfies either Condition `(C1)` or Condition `(C2)`, Nash
equilibria and `ε`-Nash equilibria coincide. -/
theorem isNashEquilibrium_iff_isEpsNashEquilibrium_of_isC1OrC2
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hmix : ∀ h : Fin N, (IsC1RoadCost (costs.hat h) ∨ IsC2RoadCost (costs.hat h)) ∧
      (IsC1RoadCost (costs.check h) ∨ IsC2RoadCost (costs.check h)))
    (θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)) :
    net.IsNashEquilibrium costs θ ↔ net.IsEpsNashEquilibrium costs θ :=
  net.isNashEquilibrium_iff_isEpsNashEquilibrium_of_isRoadCostPair costs
    (fun h ↦ ⟨(hmix h).1.elim IsC1RoadCost.isRoadCost IsC2RoadCost.isRoadCost,
      (hmix h).2.elim IsC1RoadCost.isRoadCost IsC2RoadCost.isRoadCost⟩) θ

end EpsNashEquivalence

end TrafficNetwork

/-! ### 4. Global Mean-Travel-Time Minimizers and Sharpness Counterexamples -/

private lemma le_of_isMinOn_meanSum {m : ℕ} {w : Fin m → ℝ} (hw : w ∈ simplex m)
    (T : (Fin m → ℝ) → Fin m → ℝ≥0∞) {M : ℝ≥0∞} (hFin : M ≠ ⊤)
    (heq : ∀ ℓ : Fin m, w ℓ ≠ 0 → T w ℓ = M)
    (hMin : ∀ w' ∈ simplex m, M ≤ ∑ ℓ : Fin m, ENNReal.ofReal (w' ℓ) * T w' ℓ)
    {i j : Fin m} (hi : 0 < w i) (hj0 : w j = 0)
    (hTi : ∀ ε ∈ Set.Ioc (0 : ℝ) (w i),
      T (w - ε • Pi.single i 1 + ε • Pi.single j 1) i ≤ T w i)
    (hOther : ∀ ε ∈ Set.Ioc (0 : ℝ) (w i), ∀ ℓ : Fin m, ℓ ≠ i → ℓ ≠ j → w ℓ ≠ 0 →
      T (w - ε • Pi.single i 1 + ε • Pi.single j 1) ℓ = T w ℓ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) (w i)) :
    M ≤ T (w - ε • Pi.single i 1 + ε • Pi.single j 1) j := by
  have hij : i ≠ j := fun h ↦ by linarith [h ▸ hj0]
  let w' : Fin m → ℝ := w - ε • Pi.single i 1 + ε • Pi.single j 1
  have hw' : w' ∈ simplex m := shift_mem_simplex hw hε.1.le hε.2
  have hw'j : w' j = ε := by
    simp [w', hj0, Pi.single_eq_of_ne hij.symm]
  have h1ε_nonneg : 0 ≤ 1 - ε := by linarith [hε.2, le_one_of_mem_simplex hw i]
  have herase_sum : ∑ ℓ ∈ Finset.univ.erase j, w' ℓ = 1 - ε := by
    linarith [Finset.add_sum_erase Finset.univ w' (Finset.mem_univ j),
      sum_eq_one_of_mem_simplex hw', hw'j]
  have hterm : ∀ ℓ ∈ Finset.univ.erase j,
      ENNReal.ofReal (w' ℓ) * T w' ℓ ≤ ENNReal.ofReal (w' ℓ) * M := by
    intro ℓ hℓ
    have hℓj : ℓ ≠ j := (Finset.mem_erase.mp hℓ).1
    by_cases hℓi : ℓ = i
    · subst hℓi
      exact mul_le_mul_right ((hTi ε hε).trans_eq (heq ℓ hi.ne')) _
    · have hw'ℓ : w' ℓ = w ℓ := by
        simp [w', Pi.single_eq_of_ne hℓi, Pi.single_eq_of_ne hℓj]
      by_cases hwℓ : w ℓ = 0
      · simp [hw'ℓ, hwℓ]
      · rw [hOther ε hε ℓ hℓi hℓj hwℓ, heq ℓ hwℓ]
  have herase_le :
      ∑ ℓ ∈ Finset.univ.erase j, ENNReal.ofReal (w' ℓ) * T w' ℓ ≤
        ENNReal.ofReal (1 - ε) * M := by
    calc ∑ ℓ ∈ Finset.univ.erase j, ENNReal.ofReal (w' ℓ) * T w' ℓ
        ≤ ∑ ℓ ∈ Finset.univ.erase j, ENNReal.ofReal (w' ℓ) * M := Finset.sum_le_sum hterm
      _ = (∑ ℓ ∈ Finset.univ.erase j, ENNReal.ofReal (w' ℓ)) * M := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (1 - ε) * M := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ _ ↦ nonneg_of_mem_simplex hw' ℓ), herase_sum]
  have hM_split : ENNReal.ofReal (1 - ε) * M + ENNReal.ofReal ε * M = M := by
    rw [← add_mul, ← ENNReal.ofReal_add h1ε_nonneg hε.1.le, sub_add_cancel, ENNReal.ofReal_one,
      one_mul]
  have hsum_le :
      ENNReal.ofReal (1 - ε) * M + ENNReal.ofReal ε * M ≤
        ENNReal.ofReal (1 - ε) * M + ENNReal.ofReal ε * T w' j := by
    calc ENNReal.ofReal (1 - ε) * M + ENNReal.ofReal ε * M
        = M := hM_split
      _ ≤ ∑ ℓ : Fin m, ENNReal.ofReal (w' ℓ) * T w' ℓ := hMin w' hw'
      _ = ENNReal.ofReal (w' j) * T w' j +
            ∑ ℓ ∈ Finset.univ.erase j, ENNReal.ofReal (w' ℓ) * T w' ℓ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      _ ≤ ENNReal.ofReal ε * T w' j + ENNReal.ofReal (1 - ε) * M := by
          rw [hw'j]; exact add_le_add_right herase_le _
      _ = ENNReal.ofReal (1 - ε) * M + ENNReal.ofReal ε * T w' j := add_comm _ _
  have hcancel1 : ENNReal.ofReal ε * M ≤ ENNReal.ofReal ε * T w' j :=
    (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin)).mp hsum_le
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hε.1).ne' ENNReal.ofReal_ne_top).mp
    hcancel1

private lemma third_route_invariant {J N m : ℕ} {src dst : Fin N → Fin J}
    (routes : Fin m → RoadRoute src dst) (M : Matrix (Fin N) (Fin m) ℝ)
    (hM : ∀ h k, M h k = if h ∈ (routes k).roads then 1 else 0)
    (hDisj : m ≤ 2 ∨ ∀ p q : Fin m, p ≠ q →
      Disjoint (routes p).roads.toFinset (routes q).roads.toFinset)
    (w : Fin m → ℝ) (ε : ℝ) {i j ℓ : Fin m} (hij : i ≠ j) (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j)
    {h : Fin N} (hh : h ∈ (routes ℓ).roads) :
    (M *ᵥ (w - ε • Pi.single i (1 : ℝ) + ε • Pi.single j (1 : ℝ))) h = (M *ᵥ w) h := by
  rcases hDisj with hm | hdisj
  · exfalso
    have hi := i.isLt; have hj := j.isLt; have hℓ := ℓ.isLt
    have hij' : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hℓi' : ℓ.val ≠ i.val := Fin.val_ne_of_ne hℓi
    have hℓj' : ℓ.val ≠ j.val := Fin.val_ne_of_ne hℓj
    omega
  · rw [mulVec_shift_apply]
    have hni : h ∉ (routes i).roads := fun hhi ↦
      Finset.disjoint_left.mp (hdisj ℓ i hℓi) (List.mem_toFinset.mpr hh)
        (List.mem_toFinset.mpr hhi)
    have hnj : h ∉ (routes j).roads := fun hhj ↦
      Finset.disjoint_left.mp (hdisj ℓ j hℓj) (List.mem_toFinset.mpr hh)
        (List.mem_toFinset.mpr hhj)
    simp [hM, hni, hnj]

namespace TrafficNetwork

section GlobalMinNash

variable {J N nHat nCheck : ℕ}

/-- Under Condition `(C1)`, an equilibrium state with finite mean travel times that globally
minimizes each population's mean travel time over its simplex (holding the other population fixed)
is a Nash equilibrium whenever each population has at most two routes or pairwise road-disjoint
routes. -/
theorem IsEquilibriumState.isNashEquilibrium_of_isMinOn
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (heq : net.IsEquilibriumState costs θ) (hC1 : IsC1RoadCostPair costs)
    (hMinHat : IsMinOn (fun θHat ↦ net.hatMeanTravelTime costs (θHat, θ.2)) (simplex nHat) θ.1)
    (hMinCheck : IsMinOn (fun θCheck ↦ net.checkMeanTravelTime costs (θ.1, θCheck))
      (simplex nCheck) θ.2)
    (hFinHat : net.hatMeanTravelTime costs θ ≠ ⊤)
    (hFinCheck : net.checkMeanTravelTime costs θ ≠ ⊤)
    (hHatDisj : nHat ≤ 2 ∨ ∀ i j : Fin nHat, i ≠ j →
      Disjoint (net.hatRoutes i).roads.toFinset (net.hatRoutes j).roads.toFinset)
    (hCheckDisj : nCheck ≤ 2 ∨ ∀ i j : Fin nCheck, i ≠ j →
      Disjoint (net.checkRoutes i).roads.toFinset (net.checkRoutes j).roads.toFinset) :
    net.IsNashEquilibrium costs θ := by
  have hcosts := hC1.isRoadCostPair
  refine (net.isNashEquilibrium_iff costs θ).mpr ⟨heq, fun j hj0 ↦ ?_, fun j hj0 ↦ ?_⟩
  · obtain ⟨i, hi⟩ := exists_pos_of_mem_simplex heq.hat_mem_simplex
    have hij : i ≠ j := fun h ↦ by linarith [h ▸ hj0]
    refine net.le_hatTravelTime_of_eventually_shift_le costs hcosts.isContinuousRoadCostPair
      heq.mem_prod hi le_rfl fun ε hε ↦ ?_
    exact le_of_isMinOn_meanSum heq.hat_mem_simplex
      (fun w ↦ net.hatTravelTime costs (w, θ.2)) hFinHat
      (fun ℓ hℓ ↦ heq.hatTravelTime_eq_hatMeanTravelTime hℓ)
      (fun w' hw' ↦ hMinHat hw') hi hj0
      (fun ε' hε' ↦ net.hatTravelTime_shift_le_of_mem costs hcosts heq.mem_prod hε'.1.le
        (shift_mem_simplex heq.hat_mem_simplex hε'.1.le hε'.2))
      (fun ε' _ ℓ hℓi hℓj _ ↦ by
        rw [net.hatTravelTime_eq_sum_toFinset, net.hatTravelTime_eq_sum_toFinset]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        rw [third_route_invariant net.hatRoutes net.hatIncidence net.hatIncidence_apply
          hHatDisj θ.1 ε' hij hℓi hℓj (List.mem_toFinset.mp hh)])
      hε
  · obtain ⟨i, hi⟩ := exists_pos_of_mem_simplex heq.check_mem_simplex
    have hij : i ≠ j := fun h ↦ by linarith [h ▸ hj0]
    refine net.le_checkTravelTime_of_eventually_shift_le costs hcosts.isContinuousRoadCostPair
      heq.mem_prod hi le_rfl fun ε hε ↦ ?_
    exact le_of_isMinOn_meanSum heq.check_mem_simplex
      (fun w ↦ net.checkTravelTime costs (θ.1, w)) hFinCheck
      (fun ℓ hℓ ↦ heq.checkTravelTime_eq_checkMeanTravelTime hℓ)
      (fun w' hw' ↦ hMinCheck hw') hi hj0
      (fun ε' hε' ↦ net.checkTravelTime_shift_le_of_mem costs hcosts heq.mem_prod hε'.1.le
        (shift_mem_simplex heq.check_mem_simplex hε'.1.le hε'.2))
      (fun ε' _ ℓ hℓi hℓj _ ↦ by
        rw [net.checkTravelTime_eq_sum_toFinset, net.checkTravelTime_eq_sum_toFinset]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        rw [third_route_invariant net.checkRoutes net.checkIncidence net.checkIncidence_apply
          hCheckDisj θ.2 ε' hij hℓi hℓj (List.mem_toFinset.mp hh)])
      hε

/-- Under Condition `(C1)`, any pair of extreme points of `simplex nHat` and `simplex nCheck` with
finite mean travel times that globally minimizes each population's mean travel time over its
simplex (holding the other population fixed) is a Nash equilibrium. -/
theorem isNashEquilibrium_of_mem_extremePoints_of_isMinOn
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    (hC1 : IsC1RoadCostPair costs) {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hExtHat : θ.1 ∈ (simplex nHat).extremePoints ℝ)
    (hExtCheck : θ.2 ∈ (simplex nCheck).extremePoints ℝ)
    (hMinHat : IsMinOn (fun θHat ↦ net.hatMeanTravelTime costs (θHat, θ.2)) (simplex nHat) θ.1)
    (hMinCheck : IsMinOn (fun θCheck ↦ net.checkMeanTravelTime costs (θ.1, θCheck))
      (simplex nCheck) θ.2)
    (hFinHat : net.hatMeanTravelTime costs θ ≠ ⊤)
    (hFinCheck : net.checkMeanTravelTime costs θ ≠ ⊤) :
    net.IsNashEquilibrium costs θ := by
  have heq : net.IsEquilibriumState costs θ :=
    IsEquilibriumState.of_mem_extremePoints net costs hExtHat hExtCheck
  have hcosts := hC1.isRoadCostPair
  obtain ⟨i₀, hi₀⟩ := mem_extremePoints_simplex_iff.mp hExtHat
  obtain ⟨k₀, hk₀⟩ := mem_extremePoints_simplex_iff.mp hExtCheck
  refine (net.isNashEquilibrium_iff costs θ).mpr ⟨heq, fun j hj0 ↦ ?_, fun j hj0 ↦ ?_⟩
  · have hi₀_pos : 0 < θ.1 i₀ := by simp [hi₀]
    refine net.le_hatTravelTime_of_eventually_shift_le costs hcosts.isContinuousRoadCostPair
      heq.mem_prod hi₀_pos le_rfl fun ε hε ↦ ?_
    exact le_of_isMinOn_meanSum heq.hat_mem_simplex
      (fun w ↦ net.hatTravelTime costs (w, θ.2)) hFinHat
      (fun ℓ hℓ ↦ heq.hatTravelTime_eq_hatMeanTravelTime hℓ)
      (fun w' hw' ↦ hMinHat hw') hi₀_pos hj0
      (fun ε' hε' ↦ net.hatTravelTime_shift_le_of_mem costs hcosts heq.mem_prod hε'.1.le
        (shift_mem_simplex heq.hat_mem_simplex hε'.1.le hε'.2))
      (fun _ _ ℓ hℓi₀ _ hℓ0 ↦ absurd (by simp [hi₀, Pi.single_eq_of_ne hℓi₀]) hℓ0)
      hε
  · have hk₀_pos : 0 < θ.2 k₀ := by simp [hk₀]
    refine net.le_checkTravelTime_of_eventually_shift_le costs hcosts.isContinuousRoadCostPair
      heq.mem_prod hk₀_pos le_rfl fun ε hε ↦ ?_
    exact le_of_isMinOn_meanSum heq.check_mem_simplex
      (fun w ↦ net.checkTravelTime costs (θ.1, w)) hFinCheck
      (fun ℓ hℓ ↦ heq.checkTravelTime_eq_checkMeanTravelTime hℓ)
      (fun w' hw' ↦ hMinCheck hw') hk₀_pos hj0
      (fun ε' hε' ↦ net.checkTravelTime_shift_le_of_mem costs hcosts heq.mem_prod hε'.1.le
        (shift_mem_simplex heq.check_mem_simplex hε'.1.le hε'.2))
      (fun _ _ ℓ hℓk₀ _ hℓ0 ↦ absurd (by simp [hk₀, Pi.single_eq_of_ne hℓk₀]) hℓ0)
      hε

end GlobalMinNash

end TrafficNetwork

section Counterexamples

private lemma isC1_and_isC2_ofReal_affine {τ : ℝ × ℝ → ℝ≥0∞} (a b c : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hτ : ∀ p, τ p = ENNReal.ofReal (a * p.1 + b * p.2 + c)) :
    IsC1RoadCost τ ∧ IsC2RoadCost τ := by
  have hτ_eq : τ = fun p : ℝ × ℝ ↦ ENNReal.ofReal (a * p.1 + b * p.2 + c) := funext hτ
  subst hτ_eq
  let f : ℝ × ℝ → ℝ := fun p ↦ a * p.1 + b * p.2 + c
  have hf_nonneg : ∀ p ∈ unitSquare, 0 ≤ f p := fun p hp ↦ by
    have ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := mem_unitSquare_iff.mp hp
    nlinarith
  have hf_cont : Continuous f := by fun_prop
  have hrc : IsRoadCost (fun p ↦ ENNReal.ofReal (f p)) := by
    refine ⟨(ENNReal.continuous_ofReal.comp hf_cont).continuousOn, ⟨?_, ?_⟩⟩
    · intro ηHat _ η₁ _ η₂ _ hle
      exact ENNReal.ofReal_le_ofReal (by dsimp [f]; nlinarith)
    · intro η₁ _ η₂ _ ηCheck _ hle
      exact ENNReal.ofReal_le_ofReal (by dsimp [f]; nlinarith)
  have hf_cd : ContDiff ℝ 1 f :=
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add contDiff_const
  refine ⟨⟨hrc, fun p hp _ ↦ ?_⟩, ⟨hrc, fun p hp q hq u v hu hv huv ↦ ?_⟩⟩
  · exact (hf_cd.contDiffAt.contDiffWithinAt (s := unitSquare)).congr
      (fun q hq ↦ ENNReal.toReal_ofReal (hf_nonneg q hq))
      (ENNReal.toReal_ofReal (hf_nonneg p hp))
  · have hlin : f (u • p + v • q) = u * f p + v * f q := by
      dsimp [f]
      linarith [show u * c + v * c = c by linear_combination c * huv]
    change ENNReal.ofReal (f (u • p + v • q)) ≤
      ENNReal.ofReal u * ENNReal.ofReal (f p) + ENNReal.ofReal v * ENNReal.ofReal (f q)
    rw [hlin, ENNReal.ofReal_add (mul_nonneg hu (hf_nonneg p hp))
      (mul_nonneg hv (hf_nonneg q hq)), ENNReal.ofReal_mul hu, ENNReal.ofReal_mul hv]

private def braessSrc : Fin 5 → Fin 4 := ![0, 0, 1, 2, 1]

private def braessDst : Fin 5 → Fin 4 := ![2, 1, 3, 3, 2]

private def braessRoutes : Fin 3 → RoadRoute braessSrc braessDst
  | 0 => ⟨[1, 2], by simp, by decide, by decide⟩
  | 1 => ⟨[0, 3], by simp, by decide, by decide⟩
  | 2 => ⟨[1, 4, 3], by simp, by decide, by decide⟩

private def braessNet : TrafficNetwork 4 5 3 3 where
  src := braessSrc
  dst := braessDst
  hatOrigin := 0
  hatDest := 3
  checkOrigin := 0
  checkDest := 3
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes := braessRoutes
  checkRoutes := braessRoutes
  hatRoutes_origin i := by fin_cases i <;> rfl
  hatRoutes_dest i := by fin_cases i <;> rfl
  checkRoutes_origin i := by fin_cases i <;> rfl
  checkRoutes_dest i := by fin_cases i <;> rfl

private noncomputable def braessCosts : RoadCostPair 5 where
  hat h p := match h with
    | 0 => ENNReal.ofReal 10
    | 1 => ENNReal.ofReal (10 * p.1)
    | 2 => ENNReal.ofReal 10
    | 3 => ENNReal.ofReal (10 * p.1)
    | 4 => ENNReal.ofReal 2
  check h p := match h with
    | 0 => ENNReal.ofReal 10
    | 1 => ENNReal.ofReal (10 * p.2)
    | 2 => ENNReal.ofReal 10
    | 3 => ENNReal.ofReal (10 * p.2)
    | 4 => ENNReal.ofReal 2

private lemma braess_hatLoad (w : Fin 3 → ℝ) :
    (braessNet.hatIncidence *ᵥ w) 0 = w 1 ∧
      (braessNet.hatIncidence *ᵥ w) 1 = w 0 + w 2 ∧
      (braessNet.hatIncidence *ᵥ w) 2 = w 0 ∧
      (braessNet.hatIncidence *ᵥ w) 3 = w 1 + w 2 ∧
      (braessNet.hatIncidence *ᵥ w) 4 = w 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [braessNet.hatIncidence_mulVec_apply, Fin.sum_univ_three]
      simp [braessNet, braessRoutes]

private lemma braess_checkLoad (w : Fin 3 → ℝ) :
    (braessNet.checkIncidence *ᵥ w) 0 = w 1 ∧
      (braessNet.checkIncidence *ᵥ w) 1 = w 0 + w 2 ∧
      (braessNet.checkIncidence *ᵥ w) 2 = w 0 ∧
      (braessNet.checkIncidence *ᵥ w) 3 = w 1 + w 2 ∧
      (braessNet.checkIncidence *ᵥ w) 4 = w 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [braessNet.checkIncidence_mulVec_apply, Fin.sum_univ_three]
      simp [braessNet, braessRoutes]

private lemma braess_hatTravelTime_eq {w v : Fin 3 → ℝ} (hw : w ∈ simplex 3) :
    braessNet.hatTravelTime braessCosts (w, v) 0 = ENNReal.ofReal (10 * (w 0 + w 2) + 10) ∧
      braessNet.hatTravelTime braessCosts (w, v) 1 = ENNReal.ofReal (10 + 10 * (w 1 + w 2)) ∧
      braessNet.hatTravelTime braessCosts (w, v) 2 =
        ENNReal.ofReal (10 * (w 0 + w 2) + 2 + 10 * (w 1 + w 2)) := by
  have hw0 := nonneg_of_mem_simplex hw 0
  have hw1 := nonneg_of_mem_simplex hw 1
  have hw2 := nonneg_of_mem_simplex hw 2
  obtain ⟨_, hl1, _, hl3, _⟩ := braess_hatLoad w
  have hr0 : (braessNet.hatRoutes 0).roads = [1, 2] := rfl
  have hr1 : (braessNet.hatRoutes 1).roads = [0, 3] := rfl
  have hr2 : (braessNet.hatRoutes 2).roads = [1, 4, 3] := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [braessNet.hatTravelTime_eq_sum_toFinset, hr0]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [braessCosts]
    rw [hl1, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  · rw [braessNet.hatTravelTime_eq_sum_toFinset, hr1]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [braessCosts]
    rw [hl3, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
  · rw [braessNet.hatTravelTime_eq_sum_toFinset, hr2]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [braessCosts]
    rw [hl1, hl3, ← ENNReal.ofReal_add (by norm_num) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith), add_assoc]

private lemma braess_checkTravelTime_eq {u w : Fin 3 → ℝ} (hw : w ∈ simplex 3) :
    braessNet.checkTravelTime braessCosts (u, w) 0 = ENNReal.ofReal (10 * (w 0 + w 2) + 10) ∧
      braessNet.checkTravelTime braessCosts (u, w) 1 = ENNReal.ofReal (10 + 10 * (w 1 + w 2)) ∧
      braessNet.checkTravelTime braessCosts (u, w) 2 =
        ENNReal.ofReal (10 * (w 0 + w 2) + 2 + 10 * (w 1 + w 2)) := by
  have hw0 := nonneg_of_mem_simplex hw 0
  have hw1 := nonneg_of_mem_simplex hw 1
  have hw2 := nonneg_of_mem_simplex hw 2
  obtain ⟨_, hl1, _, hl3, _⟩ := braess_checkLoad w
  have hr0 : (braessNet.checkRoutes 0).roads = [1, 2] := rfl
  have hr1 : (braessNet.checkRoutes 1).roads = [0, 3] := rfl
  have hr2 : (braessNet.checkRoutes 2).roads = [1, 4, 3] := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [braessNet.checkTravelTime_eq_sum_toFinset, hr0]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [braessCosts]
    rw [hl1, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  · rw [braessNet.checkTravelTime_eq_sum_toFinset, hr1]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [braessCosts]
    rw [hl3, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
  · rw [braessNet.checkTravelTime_eq_sum_toFinset, hr2]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [braessCosts]
    rw [hl1, hl3, ← ENNReal.ofReal_add (by norm_num) (by linarith),
      ← ENNReal.ofReal_add (by linarith) (by linarith), add_assoc]

private lemma braess_poly_ge_15 {w : Fin 3 → ℝ} (hw : w ∈ simplex 3) :
    (15 : ℝ) ≤ w 0 * (10 * (w 0 + w 2) + 10) + w 1 * (10 + 10 * (w 1 + w 2)) +
      w 2 * (10 * (w 0 + w 2) + 2 + 10 * (w 1 + w 2)) := by
  have hw2 : 0 ≤ w 2 := nonneg_of_mem_simplex hw 2
  have hsum : w 0 + w 1 + w 2 = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using sum_eq_one_of_mem_simplex hw
  have hw1 : w 1 = 1 - w 0 - w 2 := by linarith
  rw [hw1]
  nlinarith [sq_nonneg (2 * w 0 + w 2 - 1), sq_nonneg (w 2)]

/-- Under Condition `(C1)`, Condition `(C2)`, and Condition `(IR)`, a finite-cost equilibrium
state minimizing each population's mean travel time over its strategy simplex when the other
population is fixed need not be a Nash equilibrium when three routes share roads. -/
theorem exists_counterexample_globNash_ne1 :
    ∃ (net : TrafficNetwork 4 5 3 3) (costs : RoadCostPair 5)
      (θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)),
      net.ConditionIR ∧
        IsC1RoadCostPair costs ∧
        IsC2RoadCostPair costs ∧
        net.IsEquilibriumState costs θ ∧
        net.hatMeanTravelTime costs θ ≠ ⊤ ∧
        net.checkMeanTravelTime costs θ ≠ ⊤ ∧
        IsMinOn (fun θHat ↦ net.hatMeanTravelTime costs (θHat, θ.2)) (simplex 3) θ.1 ∧
        IsMinOn (fun θCheck ↦ net.checkMeanTravelTime costs (θ.1, θCheck)) (simplex 3) θ.2 ∧
        ¬ net.IsNashEquilibrium costs θ := by
  let w₀ : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  have hw₀ : w₀ ∈ simplex 3 := by
    refine mem_simplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> simp [w₀]
    · simp [Fin.sum_univ_three, w₀]; norm_num
  have hIR : braessNet.ConditionIR := by
    refine braessNet.conditionIR_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · refine ⟨2, by simp [braessNet, braessRoutes], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [braessNet, braessRoutes] at hj ⊢
      · refine ⟨0, by simp [braessNet, braessRoutes], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [braessNet, braessRoutes] at hj ⊢
      · refine ⟨4, by simp [braessNet, braessRoutes], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [braessNet, braessRoutes] at hj ⊢
    · fin_cases i
      · refine ⟨2, by simp [braessNet, braessRoutes], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [braessNet, braessRoutes] at hj ⊢
      · refine ⟨0, by simp [braessNet, braessRoutes], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [braessNet, braessRoutes] at hj ⊢
      · refine ⟨4, by simp [braessNet, braessRoutes], fun j hj ↦ ?_⟩
        fin_cases j <;> simp [braessNet, braessRoutes] at hj ⊢
  have h10 := isC1_and_isC2_ofReal_affine (τ := fun _ ↦ ENNReal.ofReal 10)
    0 0 10 le_rfl le_rfl (by norm_num) (fun _ ↦ by congr 1; ring)
  have h2 := isC1_and_isC2_ofReal_affine (τ := fun _ ↦ ENNReal.ofReal 2)
    0 0 2 le_rfl le_rfl (by norm_num) (fun _ ↦ by congr 1; ring)
  have hp1 := isC1_and_isC2_ofReal_affine (τ := fun p ↦ ENNReal.ofReal (10 * p.1))
    10 0 0 (by norm_num) le_rfl le_rfl (fun p ↦ by congr 1; ring)
  have hp2 := isC1_and_isC2_ofReal_affine (τ := fun p ↦ ENNReal.ofReal (10 * p.2))
    0 10 0 le_rfl (by norm_num) le_rfl (fun p ↦ by congr 1; ring)
  have hC12 : IsC1RoadCostPair braessCosts ∧ IsC2RoadCostPair braessCosts := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · fin_cases h <;> dsimp only [braessCosts]
      · exact ⟨h10.1, h10.1⟩
      · exact ⟨hp1.1, hp2.1⟩
      · exact ⟨h10.1, h10.1⟩
      · exact ⟨hp1.1, hp2.1⟩
      · exact ⟨h2.1, h2.1⟩
    · fin_cases h <;> dsimp only [braessCosts]
      · exact ⟨h10.2, h10.2⟩
      · exact ⟨hp1.2, hp2.2⟩
      · exact ⟨h10.2, h10.2⟩
      · exact ⟨hp1.2, hp2.2⟩
      · exact ⟨h2.2, h2.2⟩
  obtain ⟨ht0, ht1, ht2⟩ := braess_hatTravelTime_eq (v := w₀) hw₀
  obtain ⟨ct0, ct1, _⟩ := braess_checkTravelTime_eq (u := w₀) hw₀
  have ht0' : braessNet.hatTravelTime braessCosts (w₀, w₀) 0 = ENNReal.ofReal 15 := by
    rw [ht0]; congr 1; simp [w₀]; norm_num
  have ht1' : braessNet.hatTravelTime braessCosts (w₀, w₀) 1 = ENNReal.ofReal 15 := by
    rw [ht1]; congr 1; simp [w₀]; norm_num
  have ht2' : braessNet.hatTravelTime braessCosts (w₀, w₀) 2 = ENNReal.ofReal 12 := by
    rw [ht2]; congr 1; simp [w₀]; norm_num
  have ct0' : braessNet.checkTravelTime braessCosts (w₀, w₀) 0 = ENNReal.ofReal 15 := by
    rw [ct0]; congr 1; simp [w₀]; norm_num
  have ct1' : braessNet.checkTravelTime braessCosts (w₀, w₀) 1 = ENNReal.ofReal 15 := by
    rw [ct1]; congr 1; simp [w₀]; norm_num
  have heq : braessNet.IsEquilibriumState braessCosts (w₀, w₀) := by
    refine (braessNet.isEquilibriumState_iff braessCosts (w₀, w₀)).mpr ⟨⟨hw₀, hw₀⟩, ?_, ?_⟩
    · intro i j hi hj
      have hi2 : i ≠ 2 := fun h ↦ hi (by simp [h, w₀])
      have hj2 : j ≠ 2 := fun h ↦ hj (by simp [h, w₀])
      fin_cases i <;> fin_cases j
      · rfl
      · exact ht0'.trans ht1'.symm
      · exact absurd rfl hj2
      · exact ht1'.trans ht0'.symm
      · rfl
      · exact absurd rfl hj2
      · exact absurd rfl hi2
      · exact absurd rfl hi2
      · exact absurd rfl hi2
    · intro i j hi hj
      have hi2 : i ≠ 2 := fun h ↦ hi (by simp [h, w₀])
      have hj2 : j ≠ 2 := fun h ↦ hj (by simp [h, w₀])
      fin_cases i <;> fin_cases j
      · rfl
      · exact ct0'.trans ct1'.symm
      · exact absurd rfl hj2
      · exact ct1'.trans ct0'.symm
      · rfl
      · exact absurd rfl hj2
      · exact absurd rfl hi2
      · exact absurd rfl hi2
      · exact absurd rfl hi2
  have hMeanHat₀ : braessNet.hatMeanTravelTime braessCosts (w₀, w₀) = ENNReal.ofReal 15 :=
    (heq.hatTravelTime_eq_hatMeanTravelTime (i := 0) (by simp [w₀])).symm.trans ht0'
  have hMeanCheck₀ : braessNet.checkMeanTravelTime braessCosts (w₀, w₀) = ENNReal.ofReal 15 :=
    (heq.checkTravelTime_eq_checkMeanTravelTime (i := 0) (by simp [w₀])).symm.trans ct0'
  have hMinHat :
      IsMinOn (fun w ↦ braessNet.hatMeanTravelTime braessCosts (w, w₀)) (simplex 3) w₀ := by
    intro w hw
    change braessNet.hatMeanTravelTime braessCosts (w₀, w₀) ≤
      braessNet.hatMeanTravelTime braessCosts (w, w₀)
    rw [hMeanHat₀, braessNet.hatMeanTravelTime_apply, Fin.sum_univ_three]
    obtain ⟨hw_t0, hw_t1, hw_t2⟩ := braess_hatTravelTime_eq (v := w₀) hw
    have hw0 := nonneg_of_mem_simplex hw 0
    have hw1 := nonneg_of_mem_simplex hw 1
    have hw2 := nonneg_of_mem_simplex hw 2
    rw [hw_t0, hw_t1, hw_t2, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw1,
      ← ENNReal.ofReal_mul hw2,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (braess_poly_ge_15 hw)
  have hMinCheck :
      IsMinOn (fun w ↦ braessNet.checkMeanTravelTime braessCosts (w₀, w)) (simplex 3) w₀ := by
    intro w hw
    change braessNet.checkMeanTravelTime braessCosts (w₀, w₀) ≤
      braessNet.checkMeanTravelTime braessCosts (w₀, w)
    rw [hMeanCheck₀, braessNet.checkMeanTravelTime_apply, Fin.sum_univ_three]
    obtain ⟨hw_t0, hw_t1, hw_t2⟩ := braess_checkTravelTime_eq (u := w₀) hw
    have hw0 := nonneg_of_mem_simplex hw 0
    have hw1 := nonneg_of_mem_simplex hw 1
    have hw2 := nonneg_of_mem_simplex hw 2
    rw [hw_t0, hw_t1, hw_t2, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw1,
      ← ENNReal.ofReal_mul hw2,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (braess_poly_ge_15 hw)
  have hNotNash : ¬ braessNet.IsNashEquilibrium braessCosts (w₀, w₀) := fun hN ↦ by
    have hle := hN.hatMeanTravelTime_le 2
    rw [hMeanHat₀, ht2', ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hle
    norm_num at hle
  exact ⟨braessNet, braessCosts, (w₀, w₀), hIR, hC12.1, hC12.2, heq,
    by rw [hMeanHat₀]; exact ENNReal.ofReal_ne_top,
    by rw [hMeanCheck₀]; exact ENNReal.ofReal_ne_top, hMinHat, hMinCheck, hNotNash⟩

private noncomputable def blowupCost (x : ℝ) : ℝ≥0∞ :=
  if x < 1 / 2 then ENNReal.ofReal (x / (1 / 2 - x)) else ⊤

private lemma blowupCost_of_lt {x : ℝ} (hx : x < 1 / 2) :
    blowupCost x = ENNReal.ofReal (x / (1 / 2 - x)) := by
  unfold blowupCost
  split_ifs with h
  · rfl
  · exact absurd hx h

private lemma blowupCost_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : blowupCost x = ⊤ := by
  unfold blowupCost
  split_ifs with h
  · exact absurd h (not_lt.mpr hx)
  · rfl

private lemma continuous_blowupCost : Continuous blowupCost := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x (1 / 2) with hx_lt | rfl | hx_gt
  · have hc : ContinuousAt (fun y : ℝ ↦ ENNReal.ofReal (y / (1 / 2 - y))) x :=
      ENNReal.continuous_ofReal.continuousAt.comp
        (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by linarith))
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx_lt] with y hy
    exact blowupCost_of_lt hy
  · change Tendsto blowupCost (𝓝 (1 / 2 : ℝ)) (𝓝 (blowupCost (1 / 2)))
    rw [blowupCost_of_ge le_rfl, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    let δ : ℝ := min (1 / 4) (1 / (4 * ((M : ℝ) + 1)))
    have hM_pos : 0 < (M : ℝ) + 1 := by positivity
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (1 / 2 : ℝ) hδ_pos] with y hy
    by_cases hy_lt : y < 1 / 2
    · rw [blowupCost_of_lt hy_lt]
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hy_sub_pos : 0 < 1 / 2 - y := sub_pos.mpr hy_lt
      have hy_sub_lt : 1 / 2 - y < 1 / (4 * ((M : ℝ) + 1)) := by
        linarith [hy.1, min_le_right (1 / 4) (1 / (4 * ((M : ℝ) + 1)))]
      have hy_gt_quarter : 1 / 4 < y := by
        linarith [hy.1, min_le_left (1 / 4) (1 / (4 * ((M : ℝ) + 1)))]
      have hmul : ((M : ℝ) + 1) * (1 / 2 - y) < y := by
        calc ((M : ℝ) + 1) * (1 / 2 - y)
            < ((M : ℝ) + 1) * (1 / (4 * ((M : ℝ) + 1))) :=
              mul_lt_mul_of_pos_left hy_sub_lt hM_pos
          _ = 1 / 4 := by field_simp
          _ < y := hy_gt_quarter
      have hdiv : (M : ℝ) < y / (1 / 2 - y) := by
        have hlt := (lt_div_iff₀ hy_sub_pos).mpr hmul
        linarith
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (NNReal.coe_nonneg M) hdiv)).mpr hdiv
    · rw [blowupCost_of_ge (not_lt.mp hy_lt)]
      exact ENNReal.coe_lt_top
  · refine (continuousAt_const (y := (⊤ : ℝ≥0∞))).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx_gt] with y hy
    exact blowupCost_of_ge (le_of_lt hy)

private lemma blowupCost_mono {x y : ℝ} (hxy : x ≤ y) :
    blowupCost x ≤ blowupCost y := by
  by_cases hy : y < 1 / 2
  · have hx_lt : x < 1 / 2 := lt_of_le_of_lt hxy hy
    rw [blowupCost_of_lt hx_lt, blowupCost_of_lt hy]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [blowupCost_of_ge (not_lt.mp hy)]
    exact le_top

private lemma isC1RoadCost_blowup_fst : IsC1RoadCost (fun p : ℝ × ℝ ↦ blowupCost p.1) := by
  refine ⟨⟨(continuous_blowupCost.comp continuous_fst).continuousOn,
    ⟨fun _ _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ _ hle ↦ blowupCost_mono hle⟩⟩, ?_⟩
  intro p hp hfin
  have hp_lt : p.1 < 1 / 2 := by
    by_contra hge; exact hfin (blowupCost_of_ge (not_lt.mp hge))
  have hcd : ContDiffWithinAt ℝ 1 (fun q : ℝ × ℝ ↦ q.1 / (1 / 2 - q.1)) unitSquare p :=
    (contDiffAt_fst.div (contDiffAt_const.sub contDiffAt_fst) (by linarith)).contDiffWithinAt
  refine hcd.congr_of_eventuallyEq ?_ ?_
  · have hopen : IsOpen {q : ℝ × ℝ | q.1 < 1 / 2} := isOpen_lt continuous_fst continuous_const
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hp_lt), self_mem_nhdsWithin] with q hq1 hq2
    have hq0 : 0 ≤ q.1 := (mem_unitSquare_iff.mp hq2).1.1
    rw [blowupCost_of_lt hq1]
    exact ENNReal.toReal_ofReal (div_nonneg hq0 (by linarith [show q.1 < 1 / 2 from hq1]))
  · dsimp only
    rw [blowupCost_of_lt hp_lt]
    exact ENNReal.toReal_ofReal (div_nonneg (mem_unitSquare_iff.mp hp).1.1 (by linarith))

private lemma isC1RoadCost_blowup_snd : IsC1RoadCost (fun p : ℝ × ℝ ↦ blowupCost p.2) := by
  let swap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearMap
  have hmaps : Set.MapsTo (fun q : ℝ × ℝ ↦ swap q) unitSquare unitSquare := fun _ hq ↦ ⟨hq.2, hq.1⟩
  refine ⟨⟨(continuous_blowupCost.comp continuous_snd).continuousOn,
    ⟨fun _ _ _ _ _ _ hle ↦ blowupCost_mono hle, fun _ _ _ _ _ _ _ ↦ le_rfl⟩⟩,
    fun p hp hfin ↦ ?_⟩
  exact (isC1RoadCost_blowup_fst.contDiffWithinAt (hmaps hp) (by simpa [swap] using hfin)).comp
    p swap.contDiff.contDiffWithinAt hmaps

private def parallelNet : TrafficNetwork 2 2 2 2 where
  src _ := 0
  dst _ := 1
  hatOrigin := 0
  hatDest := 1
  checkOrigin := 0
  checkDest := 1
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes i := ⟨[i], by simp, by simp, by simp⟩
  checkRoutes i := ⟨[i], by simp, by simp, by simp⟩
  hatRoutes_origin _ := rfl
  hatRoutes_dest _ := rfl
  checkRoutes_origin _ := rfl
  checkRoutes_dest _ := rfl

private noncomputable def parallelCosts : RoadCostPair 2 where
  hat _ p := blowupCost p.1
  check _ p := blowupCost p.2

private lemma parallel_hatTravelTime (w v : Fin 2 → ℝ) (i : Fin 2) :
    parallelNet.hatTravelTime parallelCosts (w, v) i = blowupCost (w i) := by
  have hr : (parallelNet.hatRoutes i).roads = [i] := rfl
  have hload : (parallelNet.hatIncidence *ᵥ w) i = w i := by
    rw [parallelNet.hatIncidence_mulVec_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [parallelNet]
  rw [parallelNet.hatTravelTime_eq_sum_toFinset, hr]
  simp [parallelCosts, hload]

private lemma parallel_checkTravelTime (u w : Fin 2 → ℝ) (i : Fin 2) :
    parallelNet.checkTravelTime parallelCosts (u, w) i = blowupCost (w i) := by
  have hr : (parallelNet.checkRoutes i).roads = [i] := rfl
  have hload : (parallelNet.checkIncidence *ᵥ w) i = w i := by
    rw [parallelNet.checkIncidence_mulVec_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [parallelNet]
  rw [parallelNet.checkTravelTime_eq_sum_toFinset, hr]
  simp [parallelCosts, hload]

private lemma parallel_mean_eq_top {w : Fin 2 → ℝ} (hw : w ∈ simplex 2) :
    ∑ i : Fin 2, ENNReal.ofReal (w i) * blowupCost (w i) = ⊤ := by
  rw [Fin.sum_univ_two]
  have hsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_simplex hw
  rcases le_total (1 / 2) (w 0) with h0 | h0
  · have hpos : ENNReal.ofReal (w 0) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [blowupCost_of_ge h0, ENNReal.mul_top hpos, top_add]
  · have h1 : 1 / 2 ≤ w 1 := by linarith
    have hpos : ENNReal.ofReal (w 1) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [blowupCost_of_ge h1, ENNReal.mul_top hpos, add_top]

/-- Under Condition `(C1)` and Condition `(IR)`, a pair of extreme points of `simplex 2`
globally minimizing both populations' mean travel times need not be a Nash equilibrium when mean
travel times are allowed to equal `⊤`. -/
theorem exists_counterexample_globNash_ne2 :
    ∃ (net : TrafficNetwork 2 2 2 2) (costs : RoadCostPair 2)
      (θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)),
      net.ConditionIR ∧
        IsC1RoadCostPair costs ∧
        θ.1 ∈ (simplex 2).extremePoints ℝ ∧
        θ.2 ∈ (simplex 2).extremePoints ℝ ∧
        IsMinOn (fun θHat ↦ net.hatMeanTravelTime costs (θHat, θ.2)) (simplex 2) θ.1 ∧
        IsMinOn (fun θCheck ↦ net.checkMeanTravelTime costs (θ.1, θCheck)) (simplex 2) θ.2 ∧
        ¬ net.IsNashEquilibrium costs θ := by
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  have hext : e₀ ∈ (simplex 2).extremePoints ℝ := mem_extremePoints_simplex_iff.mpr ⟨0, rfl⟩
  have hIR : parallelNet.ConditionIR := by
    refine parallelNet.conditionIR_iff.mpr ⟨fun i ↦ ⟨i, by simp [parallelNet], ?_⟩,
      fun i ↦ ⟨i, by simp [parallelNet], ?_⟩⟩ <;>
    · intro j hj
      fin_cases i <;> fin_cases j <;> simp [parallelNet] at hj ⊢
  have hC1 : IsC1RoadCostPair parallelCosts :=
    fun _ ↦ ⟨isC1RoadCost_blowup_fst, isC1RoadCost_blowup_snd⟩
  have hHatTop : ∀ w ∈ simplex 2, parallelNet.hatMeanTravelTime parallelCosts (w, e₀) = ⊤ := by
    intro w hw
    rw [parallelNet.hatMeanTravelTime_apply]
    simp_rw [parallel_hatTravelTime]
    exact parallel_mean_eq_top hw
  have hCheckTop : ∀ w ∈ simplex 2, parallelNet.checkMeanTravelTime parallelCosts (e₀, w) = ⊤ := by
    intro w hw
    rw [parallelNet.checkMeanTravelTime_apply]
    simp_rw [parallel_checkTravelTime]
    exact parallel_mean_eq_top hw
  have hMinHat :
      IsMinOn (fun w ↦ parallelNet.hatMeanTravelTime parallelCosts (w, e₀)) (simplex 2) e₀ := by
    intro w hw
    change parallelNet.hatMeanTravelTime parallelCosts (e₀, e₀) ≤
      parallelNet.hatMeanTravelTime parallelCosts (w, e₀)
    rw [hHatTop w hw]; exact le_top
  have hMinCheck :
      IsMinOn (fun w ↦ parallelNet.checkMeanTravelTime parallelCosts (e₀, w)) (simplex 2) e₀ := by
    intro w hw
    change parallelNet.checkMeanTravelTime parallelCosts (e₀, e₀) ≤
      parallelNet.checkMeanTravelTime parallelCosts (e₀, w)
    rw [hCheckTop w hw]; exact le_top
  have hNotNash : ¬ parallelNet.IsNashEquilibrium parallelCosts (e₀, e₀) := fun hN ↦ by
    have hle := hN.hatMeanTravelTime_le 1
    have ht1 : parallelNet.hatTravelTime parallelCosts (e₀, e₀) 1 = 0 := by
      rw [parallel_hatTravelTime, show e₀ 1 = 0 from by simp [e₀],
        blowupCost_of_lt (by norm_num)]
      simp
    rw [hHatTop e₀ hext.1, ht1] at hle
    exact ENNReal.top_ne_zero (le_bot_iff.mp hle)
  exact ⟨parallelNet, parallelCosts, (e₀, e₀), hIR, hC1, hext, hext, hMinHat, hMinCheck, hNotNash⟩

end Counterexamples

end Papers.arxiv_2411_12416
