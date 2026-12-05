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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2411_12416.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Two-Population Traffic Network with Unbounded Shared Congestion Costs

Formalizes the seven-road two-population traffic network with unbounded congestion cost on a shared
central road from Section 3.2 of Colombo, Giuzzi, and Marcellini
(`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`,
`\S 3.2`):

1. The seven-road two-origin two-destination network `unboundedNet` satisfying `ConditionIR`, paired
   with the `[0, +\infty]`-valued road travel-time family `unboundedCosts Δ` satisfying
   `IsRoadCostPair`, `IsC1RoadCostPair`, and `IsC2RoadCostPair` for `0 ≤ Δ`, where the shared
   central road `r_5` blows up as `(\widehat\eta + \widecheck\eta) / (1 - (\widehat\eta +
   \widecheck\eta))` for `\widehat\eta + \widecheck\eta < 1` and equals `⊤` otherwise.
2. Exact simplex-membership range `[0, 1 / 2]` and interior equilibrium refutation at `Δ = 1 / 4`
   for the printed profile `unboundedPrintedState Δ` (`\eqref{eq:40}`).
3. Complete characterization and uniqueness of the interior Nash equilibrium `unboundedLowState Δ`
   for `Δ ∈ [0, 1 / 2]` (with common equilibrium route travel time
   `(7 + Δ + \sqrt{Δ^2 + 6Δ + 17}) / 4`) and of the boundary Nash equilibrium
   `unboundedHighState Δ` for `Δ ≥ 1 / 2` (where the check population uses route `r_4` exclusively
   while the hat population remains in the interior of `simplex 2`).

## Main declarations

- `Papers.arxiv_2411_12416.unboundedNet`,
  `Papers.arxiv_2411_12416.conditionIR_unboundedNet`,
  `Papers.arxiv_2411_12416.unboundedCosts`,
  `Papers.arxiv_2411_12416.isRoadCostPair_unboundedCosts`,
  `Papers.arxiv_2411_12416.isC1RoadCostPair_unboundedCosts`,
  `Papers.arxiv_2411_12416.isC2RoadCostPair_unboundedCosts`.
- `Papers.arxiv_2411_12416.unboundedPrintedState`,
  `Papers.arxiv_2411_12416.unboundedLowState`,
  `Papers.arxiv_2411_12416.unboundedHighState`.
- `Papers.arxiv_2411_12416.unboundedPrintedState_one_not_mem`,
  `Papers.arxiv_2411_12416.unboundedPrintedState_mem_prod_iff`,
  `Papers.arxiv_2411_12416.not_isEquilibriumState_unboundedPrintedState_quarter`.
- `Papers.arxiv_2411_12416.isNashEquilibrium_unboundedCosts_of_mem_Icc_iff`,
  `Papers.arxiv_2411_12416.unboundedNet_travelTime_unboundedLowState`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_unboundedCosts_of_half_le_iff`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`):
- `\S 3.2` (`\label{subsec:nash-equilibria-with}`, `\eqref{eq:40}`, lines 958–1150):
  `unboundedNet`, `conditionIR_unboundedNet`, `unboundedCosts`, `isRoadCostPair_unboundedCosts`,
  `isC1RoadCostPair_unboundedCosts`, `isC2RoadCostPair_unboundedCosts`, `unboundedPrintedState`,
  `unboundedLowState`, `unboundedHighState`, `unboundedPrintedState_one_not_mem`,
  `unboundedPrintedState_mem_prod_iff`, `not_isEquilibriumState_unboundedPrintedState_quarter`,
  `isNashEquilibrium_unboundedCosts_of_mem_Icc_iff`, `unboundedNet_travelTime_unboundedLowState`,
  `isNashEquilibrium_unboundedCosts_of_half_le_iff`.

## Formalization Notes

In `\S 3.2` (`\label{subsec:nash-equilibria-with}`, lines 1033–1147 of
`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`):
1. Row 3 of `\widehat\Gamma` (line 1043) prints `1` in column 1, whereas `\widehat\gamma_1 =
   (r_2, r_5, r_7)` (lines 1015, 1091) and `\widehat T_1(\theta)` (line 1024) exclude `r_3`;
   `unboundedNet` follows `\widehat\gamma_1 = (r_2, r_5, r_7)`. Also, line 1126 repeats
   `\widehat T_1 = \widehat T_2` instead of `\widecheck T_1 = \widecheck T_2`.
2. Line 1101 states `\Delta \in [0, 3/2)` for `\eqref{eq:40}`, whereas for `\Delta > 1/2` the
   printed check weight `(5 + \Delta - \sqrt{\Delta^2 + 26\Delta + 17}) / 4` is negative
   (`unboundedPrintedState_one_not_mem`, `unboundedPrintedState_mem_prod_iff`), matching the
   boundary transition at `\Delta = 1/2` described on lines 1144–1145. Moreover, for
   `\Delta \in (0, 1/2)`, equating `\widehat T_1 = \widehat T_2` and `\widecheck T_1 = \widecheck
   T_2` gives discriminant `\Delta^2 + 6\Delta + 17`, equilibrium `unboundedLowState \Delta`, and
   common travel time `(7 + \Delta + \sqrt{\Delta^2 + 6\Delta + 17}) / 4`
   (`isNashEquilibrium_unboundedCosts_of_mem_Icc_iff`, `unboundedNet_travelTime_unboundedLowState`);
   `\eqref{eq:40}` agrees at `\Delta = 0` and `\Delta = 1/2`, whereas
   `unboundedPrintedState (1 / 4)` is not an equilibrium state
   (`not_isEquilibriumState_unboundedPrintedState_quarter`). For `\Delta \ge 1/2`, the unique Nash
   equilibrium is `unboundedHighState \Delta` (`isNashEquilibrium_unboundedCosts_of_half_le_iff`).
-/

@[expose] public section

open Filter Finset Matrix Set
open scoped Topology ENNReal

namespace Papers.arxiv_2411_12416

/-! ### Auxiliary Simplex, Regularity, and Variational-Inequality Lemmas -/

section Helpers

private lemma mem_simplex_two_iff {x : Fin 2 → ℝ} :
    x ∈ simplex 2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := by
  rw [mem_simplex_iff, Fin.sum_univ_two, Fin.forall_fin_two]
  tauto

private lemma eq_of_coords_two_two {θ φ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (h0 : θ.1 0 = φ.1 0) (h1 : θ.1 1 = φ.1 1) (c0 : θ.2 0 = φ.2 0) (c1 : θ.2 1 = φ.2 1) :
    θ = φ :=
  Prod.ext (funext <| Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    (funext <| Fin.forall_fin_two.mpr ⟨c0, c1⟩)

private lemma isC1AndC2_of_eqOn_affine {τ : ℝ × ℝ → ℝ≥0∞} {c a b : ℝ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (heq : ∀ p ∈ unitSquare, τ p = ENNReal.ofReal (c + a * p.1 + b * p.2)) :
    IsC1RoadCost τ ∧ IsC2RoadCost τ := by
  have hnonneg : ∀ p ∈ unitSquare, 0 ≤ c + a * p.1 + b * p.2 := fun p hp ↦ by
    rw [mem_unitSquare_iff] at hp; nlinarith
  have hrc : IsRoadCost τ := by
    rw [isRoadCost_iff]
    refine ⟨(ENNReal.continuous_ofReal.comp (by fun_prop)).continuousOn.congr heq,
      isWeaklyIncreasingBoth_iff_monotoneOn.mpr fun p hp q hq hpq ↦ ?_⟩
    rw [heq p hp, heq q hq]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hpq.1, hpq.2])
  have htoReal : ∀ q ∈ unitSquare, (τ q).toReal = c + a * q.1 + b * q.2 := fun q hq ↦ by
    rw [heq q hq, ENNReal.toReal_ofReal (hnonneg q hq)]
  have hcd : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ c + a * q.1 + b * q.2) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).add (contDiff_const.mul contDiff_snd)
  refine ⟨(isC1RoadCost_iff τ).mpr ⟨hrc, fun p hp _ ↦
    hcd.contDiffWithinAt.congr (fun q hq ↦ htoReal q hq) (htoReal p hp)⟩,
    isC2RoadCost_iff_convexOn_toReal.mpr ⟨hrc, ?_⟩⟩
  have hdom : {p ∈ unitSquare | τ p ≠ ⊤} = unitSquare := by
    ext p; simp only [mem_sep_iff, and_iff_left_iff_imp]
    intro hp; rw [heq p hp]; exact ENNReal.ofReal_ne_top
  rw [hdom]
  refine ⟨convex_unitSquare, fun p hp q hq u v hu hv huv ↦ ?_⟩
  change (τ (u • p + v • q)).toReal ≤ u * (τ p).toReal + v * (τ q).toReal
  rw [htoReal _ (convex_unitSquare hp hq hu hv huv), htoReal p hp, htoReal q hq]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linarith [show u * c + v * c = c by linear_combination c * huv]

private lemma isC1AndC2_const_zero :
    IsC1RoadCost (fun _ : ℝ × ℝ ↦ (0 : ℝ≥0∞)) ∧ IsC2RoadCost (fun _ : ℝ × ℝ ↦ (0 : ℝ≥0∞)) :=
  isC1AndC2_of_eqOn_affine le_rfl le_rfl le_rfl fun _ _ ↦ by simp

private lemma isC1AndC2_const_one :
    IsC1RoadCost (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) ∧ IsC2RoadCost (fun _ : ℝ × ℝ ↦ (1 : ℝ≥0∞)) :=
  isC1AndC2_of_eqOn_affine zero_le_one le_rfl le_rfl fun _ _ ↦ by simp

private lemma isNashEquilibrium_of_levels {J N nHat nCheck : ℕ}
    (net : TrafficNetwork J N nHat nCheck) (costs : RoadCostPair N)
    {θ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ₁ : θ.1 ∈ simplex nHat) (hθ₂ : θ.2 ∈ simplex nCheck)
    {cHat cCheck : ℝ≥0∞}
    (hHatEq : ∀ i, θ.1 i ≠ 0 → net.hatTravelTime costs θ i = cHat)
    (hHatLe : ∀ i, cHat ≤ net.hatTravelTime costs θ i)
    (hCheckEq : ∀ j, θ.2 j ≠ 0 → net.checkTravelTime costs θ j = cCheck)
    (hCheckLe : ∀ j, cCheck ≤ net.checkTravelTime costs θ j) :
    net.IsNashEquilibrium costs θ ∧
      net.hatMeanTravelTime costs θ = cHat ∧
      net.checkMeanTravelTime costs θ = cCheck := by
  have hmHat := net.hatMeanTravelTime_eq_of_forall_eq costs hθ₁ hHatEq
  have hmCheck := net.checkMeanTravelTime_eq_of_forall_eq costs hθ₂ hCheckEq
  refine ⟨(net.isNashEquilibrium_iff_forall_le costs θ).mpr ⟨⟨hθ₁, hθ₂⟩, ?_, ?_⟩, hmHat, hmCheck⟩
  · intro i; rw [hmHat]; exact hHatLe i
  · intro j; rw [hmCheck]; exact hCheckLe j

private lemma vi_of_simplex_le {m : ℕ} {x w : Fin m → ℝ} (_hx : x ∈ simplex m) (hw : w ∈ simplex m)
    {M : ℝ≥0∞} {T : Fin m → ℝ≥0∞}
    (hm_toReal : M.toReal = ∑ i : Fin m, x i * (T i).toReal)
    (hle : ∀ i : Fin m, M ≤ T i) (hfin : ∀ i : Fin m, T i ≠ ⊤) :
    ∑ i : Fin m, (x i - w i) * (T i).toReal ≤ 0 := by
  have hsum : M.toReal ≤ ∑ i : Fin m, w i * (T i).toReal := by
    calc M.toReal
        = (∑ i : Fin m, w i) * M.toReal := by rw [sum_eq_one_of_mem_simplex hw, one_mul]
      _ = ∑ i : Fin m, w i * M.toReal := Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin m, w i * (T i).toReal := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (hfin i) (hle i))
            (nonneg_of_mem_simplex hw i)
  have hsub : ∑ i : Fin m, (x i - w i) * (T i).toReal =
      (∑ i : Fin m, x i * (T i).toReal) - ∑ i : Fin m, w i * (T i).toReal := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

private lemma hat_nash_diff_nonpos {J N nHat nCheck : ℕ}
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ φ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsNashEquilibrium costs θ) (hφ : net.IsNashEquilibrium costs φ)
    (f : (Fin nHat → ℝ) × (Fin nCheck → ℝ) → Fin nHat → ℝ)
    (hfθ : ∀ i, 0 ≤ f θ i ∧ net.hatTravelTime costs θ i = ENNReal.ofReal (f θ i))
    (hfφ : ∀ i, 0 ≤ f φ i ∧ net.hatTravelTime costs φ i = ENNReal.ofReal (f φ i)) :
    ∑ i : Fin nHat, (θ.1 i - φ.1 i) * (f θ i - f φ i) ≤ 0 := by
  have hfinθ : ∀ i, net.hatTravelTime costs θ i ≠ ⊤ := fun i ↦ by
    rw [(hfθ i).2]; exact ENNReal.ofReal_ne_top
  have hfinφ : ∀ i, net.hatTravelTime costs φ i ≠ ⊤ := fun i ↦ by
    rw [(hfφ i).2]; exact ENNReal.ofReal_ne_top
  have h1 := vi_of_simplex_le hθ.isEquilibriumState.hat_mem_simplex
    hφ.isEquilibriumState.hat_mem_simplex
    (net.hatMeanTravelTime_toReal_eq_sum costs hθ.isEquilibriumState.hat_mem_simplex
      ((net.hatMeanTravelTime_ne_top_iff costs hθ.isEquilibriumState.hat_mem_simplex).mpr
        fun i _ ↦ hfinθ i))
    hθ.hatMeanTravelTime_le hfinθ
  have h2 := vi_of_simplex_le hφ.isEquilibriumState.hat_mem_simplex
    hθ.isEquilibriumState.hat_mem_simplex
    (net.hatMeanTravelTime_toReal_eq_sum costs hφ.isEquilibriumState.hat_mem_simplex
      ((net.hatMeanTravelTime_ne_top_iff costs hφ.isEquilibriumState.hat_mem_simplex).mpr
        fun i _ ↦ hfinφ i))
    hφ.hatMeanTravelTime_le hfinφ
  have heq1 : ∀ i, (net.hatTravelTime costs θ i).toReal = f θ i := fun i ↦ by
    rw [(hfθ i).2, ENNReal.toReal_ofReal (hfθ i).1]
  have heq2 : ∀ i, (net.hatTravelTime costs φ i).toReal = f φ i := fun i ↦ by
    rw [(hfφ i).2, ENNReal.toReal_ofReal (hfφ i).1]
  simp_rw [heq1] at h1
  simp_rw [heq2] at h2
  have hcomb : ∑ i : Fin nHat, (θ.1 i - φ.1 i) * (f θ i - f φ i) =
      (∑ i : Fin nHat, (θ.1 i - φ.1 i) * f θ i) +
        ∑ i : Fin nHat, (φ.1 i - θ.1 i) * f φ i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private lemma check_nash_diff_nonpos {J N nHat nCheck : ℕ}
    {net : TrafficNetwork J N nHat nCheck} {costs : RoadCostPair N}
    {θ φ : (Fin nHat → ℝ) × (Fin nCheck → ℝ)}
    (hθ : net.IsNashEquilibrium costs θ) (hφ : net.IsNashEquilibrium costs φ)
    (g : (Fin nHat → ℝ) × (Fin nCheck → ℝ) → Fin nCheck → ℝ)
    (hgθ : ∀ j, 0 ≤ g θ j ∧ net.checkTravelTime costs θ j = ENNReal.ofReal (g θ j))
    (hgφ : ∀ j, 0 ≤ g φ j ∧ net.checkTravelTime costs φ j = ENNReal.ofReal (g φ j)) :
    ∑ j : Fin nCheck, (θ.2 j - φ.2 j) * (g θ j - g φ j) ≤ 0 := by
  have hfinθ : ∀ j, net.checkTravelTime costs θ j ≠ ⊤ := fun j ↦ by
    rw [(hgθ j).2]; exact ENNReal.ofReal_ne_top
  have hfinφ : ∀ j, net.checkTravelTime costs φ j ≠ ⊤ := fun j ↦ by
    rw [(hgφ j).2]; exact ENNReal.ofReal_ne_top
  have h1 := vi_of_simplex_le hθ.isEquilibriumState.check_mem_simplex
    hφ.isEquilibriumState.check_mem_simplex
    (net.checkMeanTravelTime_toReal_eq_sum costs hθ.isEquilibriumState.check_mem_simplex
      ((net.checkMeanTravelTime_ne_top_iff costs hθ.isEquilibriumState.check_mem_simplex).mpr
        fun j _ ↦ hfinθ j))
    hθ.checkMeanTravelTime_le hfinθ
  have h2 := vi_of_simplex_le hφ.isEquilibriumState.check_mem_simplex
    hθ.isEquilibriumState.check_mem_simplex
    (net.checkMeanTravelTime_toReal_eq_sum costs hφ.isEquilibriumState.check_mem_simplex
      ((net.checkMeanTravelTime_ne_top_iff costs hφ.isEquilibriumState.check_mem_simplex).mpr
        fun j _ ↦ hfinφ j))
    hφ.checkMeanTravelTime_le hfinφ
  have heq1 : ∀ j, (net.checkTravelTime costs θ j).toReal = g θ j := fun j ↦ by
    rw [(hgθ j).2, ENNReal.toReal_ofReal (hgθ j).1]
  have heq2 : ∀ j, (net.checkTravelTime costs φ j).toReal = g φ j := fun j ↦ by
    rw [(hgφ j).2, ENNReal.toReal_ofReal (hgφ j).1]
  simp_rw [heq1] at h1
  simp_rw [heq2] at h2
  have hcomb : ∑ j : Fin nCheck, (θ.2 j - φ.2 j) * (g θ j - g φ j) =
      (∑ j : Fin nCheck, (θ.2 j - φ.2 j) * g θ j) +
        ∑ j : Fin nCheck, (φ.2 j - θ.2 j) * g φ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

end Helpers

/-! ### Unbounded-Cost Network (`\S 3.2`) -/

section UnboundedNetwork

/-- Seven-road two-population traffic network with `J = 6` junctions (`0 = \widehat{\mathcal{O}}`,
`1 = \widehat{\mathcal{D}}`, `2 = \widecheck{\mathcal{O}}`, `3 = \widecheck{\mathcal{D}}`, and
central endpoints `4, 5`), hat routes `\widehat\gamma_1 = (r_2, r_5, r_7)` and
`\widehat\gamma_2 = r_1`, and check routes `\widecheck\gamma_1 = (r_3, r_5, r_6)` and
`\widecheck\gamma_2 = r_4`. -/
def unboundedNet : TrafficNetwork 6 7 2 2 where
  src := ![0, 0, 2, 2, 4, 5, 5]
  dst := ![1, 4, 4, 3, 5, 3, 1]
  hatOrigin := 0
  hatDest := 1
  checkOrigin := 2
  checkDest := 3
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes := ![
    { roads := [1, 4, 6], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide }]
  checkRoutes := ![
    { roads := [2, 4, 5], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [3], nonempty := by decide, chain := by decide, nodup := by decide }]
  hatRoutes_origin := by decide
  hatRoutes_dest := by decide
  checkRoutes_origin := by decide
  checkRoutes_dest := by decide

/-- Definitional unfolding of `Papers.arxiv_2411_12416.unboundedNet`. -/
theorem unboundedNet_def : unboundedNet =
    { src := ![0, 0, 2, 2, 4, 5, 5], dst := ![1, 4, 4, 3, 5, 3, 1],
      hatOrigin := 0, hatDest := 1, checkOrigin := 2, checkDest := 3,
      nHat_pos := by decide, nCheck_pos := by decide,
      hatRoutes := ![
        { roads := [1, 4, 6], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide }],
      checkRoutes := ![
        { roads := [2, 4, 5], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [3], nonempty := by decide, chain := by decide, nodup := by decide }],
      hatRoutes_origin := by decide, hatRoutes_dest := by decide,
      checkRoutes_origin := by decide, checkRoutes_dest := by decide } := rfl

private lemma unboundedNet_hatRoutes_zero : (unboundedNet.hatRoutes 0).roads = [1, 4, 6] := rfl
private lemma unboundedNet_hatRoutes_one : (unboundedNet.hatRoutes 1).roads = [0] := rfl
private lemma unboundedNet_checkRoutes_zero : (unboundedNet.checkRoutes 0).roads = [2, 4, 5] := rfl
private lemma unboundedNet_checkRoutes_one : (unboundedNet.checkRoutes 1).roads = [3] := rfl

/-- Condition `(IR)` holds for `unboundedNet`. -/
theorem conditionIR_unboundedNet : unboundedNet.ConditionIR := by
  rw [unboundedNet.conditionIR_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨1, by simp [unboundedNet_hatRoutes_zero], fun k hk ↦ by
        fin_cases k <;> simp_all [unboundedNet_hatRoutes_zero, unboundedNet_hatRoutes_one]⟩
    · exact ⟨0, by simp [unboundedNet_hatRoutes_one], fun k hk ↦ by
        fin_cases k <;> simp_all [unboundedNet_hatRoutes_zero, unboundedNet_hatRoutes_one]⟩
  · fin_cases j
    · exact ⟨2, by simp [unboundedNet_checkRoutes_zero], fun k hk ↦ by
        fin_cases k <;> simp_all [unboundedNet_checkRoutes_zero, unboundedNet_checkRoutes_one]⟩
    · exact ⟨3, by simp [unboundedNet_checkRoutes_one], fun k hk ↦ by
        fin_cases k <;> simp_all [unboundedNet_checkRoutes_zero, unboundedNet_checkRoutes_one]⟩

/-- Road travel-time pair on `unboundedNet` with delay `Δ` on road `r_1` and blow-up congestion
cost `(p.1 + p.2) / (1 - (p.1 + p.2))` (for `p.1 + p.2 < 1`, and `⊤` otherwise) on shared road
`r_5` (`index 4`). -/
noncomputable def unboundedCosts (Δ : ℝ) : RoadCostPair 7 where
  hat := ![fun p ↦ ENNReal.ofReal (2 + p.1 + Δ), fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
    fun p ↦ if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤,
    fun _ ↦ 0, fun _ ↦ 1]
  check := ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun p ↦ ENNReal.ofReal (2 + p.2),
    fun p ↦ if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤,
    fun _ ↦ 1, fun _ ↦ 0]

/-- Definitional unfolding of `Papers.arxiv_2411_12416.unboundedCosts`. -/
theorem unboundedCosts_def (Δ : ℝ) : unboundedCosts Δ =
    { hat := ![fun p ↦ ENNReal.ofReal (2 + p.1 + Δ), fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0,
        fun p ↦ if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤,
        fun _ ↦ 0, fun _ ↦ 1],
      check := ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun p ↦ ENNReal.ofReal (2 + p.2),
        fun p ↦ if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤,
        fun _ ↦ 1, fun _ ↦ 0] } := rfl

private lemma isC1AndC2_unboundedRoad :
    let τ : ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤
    IsC1RoadCost τ ∧ IsC2RoadCost τ := by
  intro τ
  have hmono_real : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b < 1 →
      a / (1 - a) ≤ b / (1 - b) := fun {a b} ha hab hb ↦ by
    have h1a : 0 < 1 - a := by linarith
    have h1b : 0 < 1 - b := by linarith
    rw [div_le_div_iff₀ h1a h1b]
    nlinarith
  have hmono : IsWeaklyIncreasingBoth τ :=
    isWeaklyIncreasingBoth_iff_monotoneOn.mpr fun p hp q hq hpq ↦ by
      rw [mem_unitSquare_iff] at hp hq
      by_cases hq_lt : q.1 + q.2 < 1
      · have hp_lt : p.1 + p.2 < 1 := by linarith [hpq.1, hpq.2]
        simp only [τ, ite_eq_left_iff.mpr fun h ↦ absurd hp_lt h,
          ite_eq_left_iff.mpr fun h ↦ absurd hq_lt h]
        exact ENNReal.ofReal_le_ofReal (hmono_real (by linarith [hp.1.1, hp.2.1])
          (by linarith [hpq.1, hpq.2]) hq_lt)
      · simp only [τ, ite_eq_right_iff.mpr fun h ↦ absurd h hq_lt, le_top]
  have hcont : ContinuousOn τ unitSquare := fun p hp ↦ by
    rw [mem_unitSquare_iff] at hp
    by_cases hlt : p.1 + p.2 < 1
    · have hopen : IsOpen {q : ℝ × ℝ | q.1 + q.2 < 1} := isOpen_lt (by fun_prop) continuous_const
      have hcongr : τ =ᶠ[𝓝[unitSquare] p]
          fun q ↦ ENNReal.ofReal ((q.1 + q.2) / (1 - (q.1 + q.2))) :=
        eventually_nhdsWithin_of_eventually_nhds
          (Filter.Eventually.mono (IsOpen.mem_nhds hopen hlt) fun q (hq : q.1 + q.2 < 1) ↦ by
            simp only [τ, ite_eq_left_iff]; exact fun h ↦ absurd hq h)
      have hc :
          ContinuousAt (fun q : ℝ × ℝ ↦ ENNReal.ofReal ((q.1 + q.2) / (1 - (q.1 + q.2)))) p :=
        ENNReal.continuous_ofReal.continuousAt.comp
          ((ContinuousAt.add continuousAt_fst continuousAt_snd).div
            (continuousAt_const.sub (ContinuousAt.add continuousAt_fst continuousAt_snd))
            (by linarith))
      exact hc.continuousWithinAt.congr_of_eventuallyEq hcongr
        (by simp only [τ, ite_eq_left_iff]; exact fun h ↦ absurd hlt h)
    · have h1_le : 1 ≤ p.1 + p.2 := not_lt.mp hlt
      simp only [ContinuousWithinAt, τ, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      refine ENNReal.tendsto_nhds_top_iff_nnreal.mpr fun n ↦ ?_
      let M : ℝ := max (n : ℝ) 1
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hδ : ∀ᶠ q in 𝓝[unitSquare] p, 1 - 1 / (2 * M + 2) < q.1 + q.2 := by
        have ho : IsOpen {q : ℝ × ℝ | 1 - 1 / (2 * M + 2) < q.1 + q.2} :=
          isOpen_lt continuous_const (by fun_prop)
        have hp_in : 1 - 1 / (2 * M + 2) < p.1 + p.2 := by
          have : 0 < 1 / (2 * M + 2) := by positivity
          linarith
        exact eventually_nhdsWithin_of_eventually_nhds (IsOpen.mem_nhds ho hp_in)
      refine hδ.mono fun q hq ↦ ?_
      by_cases hq_lt : q.1 + q.2 < 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hq_lt h]
        have hgt : (n : ℝ) < (q.1 + q.2) / (1 - (q.1 + q.2)) := by
          have h1q : 0 < 1 - (q.1 + q.2) := by linarith
          have h1q_lt : 1 - (q.1 + q.2) < 1 / (2 * M + 2) := by linarith
          have hq_half : 1 / 2 < q.1 + q.2 := by
            have : 1 / (2 * M + 2) ≤ 1 / 2 :=
              one_div_le_one_div_of_le (by norm_num) (by linarith)
            linarith
          have hbound : (q.1 + q.2) / (1 - (q.1 + q.2)) > M := by
            rw [gt_iff_lt, lt_div_iff₀ h1q]
            have : M * (1 - (q.1 + q.2)) < M * (1 / (2 * M + 2)) :=
              mul_lt_mul_of_pos_left h1q_lt hM_pos
            have : M * (1 / (2 * M + 2)) ≤ 1 / 2 := by
              rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
            linarith
          linarith [le_max_left (n : ℝ) 1]
        exact_mod_cast (ENNReal.coe_lt_ofReal.mpr hgt)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq_lt]; exact ENNReal.coe_lt_top
  have hrc : IsRoadCost τ := (isRoadCost_iff τ).mpr ⟨hcont, hmono⟩
  have hc1 : IsC1RoadCost τ := (isC1RoadCost_iff τ).mpr ⟨hrc, fun p hp hfin ↦ by
    have hlt : p.1 + p.2 < 1 := by by_contra hge; exact hfin (by simp [τ, hge])
    have hcd : ContDiffWithinAt ℝ 1 (fun q : ℝ × ℝ ↦ (q.1 + q.2) / (1 - (q.1 + q.2)))
        unitSquare p :=
      (contDiff_fst.add contDiff_snd).contDiffWithinAt.div
        (contDiff_const.sub (contDiff_fst.add contDiff_snd)).contDiffWithinAt (by linarith)
    have htoReal : ∀ᶠ q in 𝓝[unitSquare] p,
        (τ q).toReal = (q.1 + q.2) / (1 - (q.1 + q.2)) := by
      have ho : IsOpen {q : ℝ × ℝ | q.1 + q.2 < 1} := isOpen_lt (by fun_prop) continuous_const
      refine eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.mono (IsOpen.mem_nhds ho hlt) fun q (hq : q.1 + q.2 < 1) hqu ↦ ?_)
      rw [mem_unitSquare_iff] at hqu
      simp only [τ, ite_eq_left_iff.mpr fun h ↦ absurd hq h]
      exact ENNReal.toReal_ofReal (div_nonneg (by linarith [hqu.1.1, hqu.2.1]) (by linarith))
    have hp_val : (τ p).toReal = (p.1 + p.2) / (1 - (p.1 + p.2)) := by
      rw [mem_unitSquare_iff] at hp
      simp only [τ, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact ENNReal.toReal_ofReal (div_nonneg (by linarith [hp.1.1, hp.2.1]) (by linarith))
    exact hcd.congr_of_eventuallyEq htoReal hp_val⟩
  refine ⟨hc1, isC2RoadCost_iff_convexOn_toReal.mpr ⟨hrc, ?_⟩⟩
  have hdom : {p ∈ unitSquare | τ p ≠ ⊤} = {p ∈ unitSquare | p.1 + p.2 < 1} := by
    ext p; simp only [mem_sep_iff]
    constructor
    · rintro ⟨hp, hfin⟩; refine ⟨hp, by by_contra hge; exact hfin (by simp [τ, hge])⟩
    · rintro ⟨hp, hlt⟩; refine ⟨hp, by simp [τ, hlt]⟩
  rw [hdom]
  refine ⟨fun p hp q hq u v hu hv huv ↦
    ⟨convex_unitSquare hp.1 hq.1 hu hv huv, by
      have hpx : p.1 + p.2 < 1 := hp.2
      have hqx : q.1 + q.2 < 1 := hq.2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      calc u * p.1 + v * q.1 + (u * p.2 + v * q.2)
          = u * (p.1 + p.2) + v * (q.1 + q.2) := by ring
        _ < u * 1 + v * 1 := by
            rcases eq_or_lt_of_le hu with rfl | hu_pos
            · have hv1 : v = 1 := by linarith
              rw [hv1]; linarith
            · have : u * (p.1 + p.2) < u * 1 := mul_lt_mul_of_pos_left hpx hu_pos
              have : v * (q.1 + q.2) ≤ v * 1 := mul_le_mul_of_nonneg_left hqx.le hv
              linarith
        _ = 1 := by linarith⟩, ?_⟩
  intro p hp q hq u v hu hv huv
  have hpqU : u • p + v • q ∈ unitSquare := convex_unitSquare hp.1 hq.1 hu hv huv
  have hpq_lt : (u • p + v • q).1 + (u • p + v • q).2 < 1 := by
    have hpx : p.1 + p.2 < 1 := hp.2
    have hqx : q.1 + q.2 < 1 := hq.2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    calc u * p.1 + v * q.1 + (u * p.2 + v * q.2)
        = u * (p.1 + p.2) + v * (q.1 + q.2) := by ring
      _ < u * 1 + v * 1 := by
          rcases eq_or_lt_of_le hu with rfl | hu_pos
          · have hv1 : v = 1 := by linarith
            rw [hv1]; linarith
          · have : u * (p.1 + p.2) < u * 1 := mul_lt_mul_of_pos_left hpx hu_pos
            have : v * (q.1 + q.2) ≤ v * 1 := mul_le_mul_of_nonneg_left hqx.le hv
            linarith
      _ = 1 := by linarith
  have hp_val : (τ p).toReal = (p.1 + p.2) / (1 - (p.1 + p.2)) := by
    have hpU := hp.1; rw [mem_unitSquare_iff] at hpU
    simp only [τ, ite_eq_left_iff.mpr fun h ↦ absurd hp.2 h]
    exact ENNReal.toReal_ofReal (div_nonneg (by linarith [hpU.1.1, hpU.2.1]) (by linarith [hp.2]))
  have hq_val : (τ q).toReal = (q.1 + q.2) / (1 - (q.1 + q.2)) := by
    have hqU := hq.1; rw [mem_unitSquare_iff] at hqU
    simp only [τ, ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h]
    exact ENNReal.toReal_ofReal (div_nonneg (by linarith [hqU.1.1, hqU.2.1]) (by linarith [hq.2]))
  have hpq_val : (τ (u • p + v • q)).toReal =
      ((u • p + v • q).1 + (u • p + v • q).2) / (1 - ((u • p + v • q).1 + (u • p + v • q).2)) := by
    rw [mem_unitSquare_iff] at hpqU
    simp only [τ, ite_eq_left_iff.mpr fun h ↦ absurd hpq_lt h]
    exact ENNReal.toReal_ofReal (div_nonneg (by linarith [hpqU.1.1, hpqU.2.1]) (by linarith))
  change (τ (u • p + v • q)).toReal ≤ u * (τ p).toReal + v * (τ q).toReal
  rw [hpq_val, hp_val, hq_val]
  set x := p.1 + p.2
  set y := q.1 + q.2
  have hx : x < 1 := hp.2
  have hy : y < 1 := hq.2
  have hxy : (u • p + v • q).1 + (u • p + v • q).2 = u * x + v * y := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, x, y]; ring
  rw [hxy]
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  have h1xy : 0 < 1 - (u * x + v * y) := by linarith [hxy]
  rw [show u * (x / (1 - x)) + v * (y / (1 - y)) =
      (u * x * (1 - y) + v * y * (1 - x)) / ((1 - x) * (1 - y)) by field_simp]
  rw [div_le_div_iff₀ h1xy (mul_pos h1x h1y)]
  have hsq : 0 ≤ u * v * (x - y) ^ 2 := mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
  have hid : (u * x * (1 - y) + v * y * (1 - x)) * (1 - (u * x + v * y)) -
      (u * x + v * y) * ((1 - x) * (1 - y)) = u * v * (x - y) ^ 2 := by
    have hv : v = 1 - u := by linarith
    subst hv; ring
  linarith

private lemma unboundedCosts_c1_c2 {Δ : ℝ} (hΔ : 0 ≤ Δ) (h : Fin 7) :
    (IsC1RoadCost ((unboundedCosts Δ).hat h) ∧ IsC2RoadCost ((unboundedCosts Δ).hat h)) ∧
      (IsC1RoadCost ((unboundedCosts Δ).check h) ∧ IsC2RoadCost ((unboundedCosts Δ).check h)) := by
  fin_cases h
  · exact ⟨isC1AndC2_of_eqOn_affine (c := 2 + Δ) (by linarith) zero_le_one le_rfl
      fun p _ ↦ by change ENNReal.ofReal (2 + p.1 + Δ) = _; ring_nf, isC1AndC2_const_zero⟩
  · exact ⟨isC1AndC2_const_one, isC1AndC2_const_zero⟩
  · exact ⟨isC1AndC2_const_zero, isC1AndC2_const_one⟩
  · exact ⟨isC1AndC2_const_zero, isC1AndC2_of_eqOn_affine (c := 2) (by norm_num) le_rfl zero_le_one
      fun p _ ↦ by change ENNReal.ofReal (2 + p.2) = _; ring_nf⟩
  · exact ⟨isC1AndC2_unboundedRoad, isC1AndC2_unboundedRoad⟩
  · exact ⟨isC1AndC2_const_zero, isC1AndC2_const_one⟩
  · exact ⟨isC1AndC2_const_one, isC1AndC2_const_zero⟩

/-- For `0 ≤ Δ`, `unboundedCosts Δ` belongs to `\mathcal{C}` (`IsRoadCostPair`). -/
theorem isRoadCostPair_unboundedCosts {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsRoadCostPair (unboundedCosts Δ) :=
  (isRoadCostPair_iff (unboundedCosts Δ)).mpr fun h ↦
    ⟨(unboundedCosts_c1_c2 hΔ h).1.1.isRoadCost, (unboundedCosts_c1_c2 hΔ h).2.1.isRoadCost⟩

/-- For `0 ≤ Δ`, `unboundedCosts Δ` satisfies Condition `(C1)`. -/
theorem isC1RoadCostPair_unboundedCosts {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsC1RoadCostPair (unboundedCosts Δ) :=
  (isC1RoadCostPair_iff (unboundedCosts Δ)).mpr fun h ↦
    ⟨(unboundedCosts_c1_c2 hΔ h).1.1, (unboundedCosts_c1_c2 hΔ h).2.1⟩

/-- For `0 ≤ Δ`, `unboundedCosts Δ` satisfies Condition `(C2)`. -/
theorem isC2RoadCostPair_unboundedCosts {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsC2RoadCostPair (unboundedCosts Δ) :=
  (isC2RoadCostPair_iff (unboundedCosts Δ)).mpr fun h ↦
    ⟨(unboundedCosts_c1_c2 hΔ h).1.2, (unboundedCosts_c1_c2 hΔ h).2.2⟩

/-- Printed strategy profile with discriminant `Δ^2 + 26Δ + 17` and weights
`((5 + 5Δ - \sqrt{Δ^2 + 26Δ + 17}) / 4, (-1 - 5Δ + \sqrt{Δ^2 + 26Δ + 17}) / 4)` and
`((5 + Δ - \sqrt{Δ^2 + 26Δ + 17}) / 4, (-1 - Δ + \sqrt{Δ^2 + 26Δ + 17}) / 4)`. -/
noncomputable def unboundedPrintedState (Δ : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![(5 + 5 * Δ - Real.sqrt (Δ ^ 2 + 26 * Δ + 17)) / 4,
      (-1 - 5 * Δ + Real.sqrt (Δ ^ 2 + 26 * Δ + 17)) / 4],
   ![(5 + Δ - Real.sqrt (Δ ^ 2 + 26 * Δ + 17)) / 4,
      (-1 - Δ + Real.sqrt (Δ ^ 2 + 26 * Δ + 17)) / 4])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.unboundedPrintedState`. -/
theorem unboundedPrintedState_def (Δ : ℝ) : unboundedPrintedState Δ =
    (![(5 + 5 * Δ - Real.sqrt (Δ ^ 2 + 26 * Δ + 17)) / 4,
        (-1 - 5 * Δ + Real.sqrt (Δ ^ 2 + 26 * Δ + 17)) / 4],
     ![(5 + Δ - Real.sqrt (Δ ^ 2 + 26 * Δ + 17)) / 4,
        (-1 - Δ + Real.sqrt (Δ ^ 2 + 26 * Δ + 17)) / 4]) := rfl

/-- Interior Nash equilibrium of `unboundedNet` under `unboundedCosts Δ` for `Δ ∈ [0, 1 / 2]`,
with discriminant `Δ^2 + 6Δ + 17`. -/
noncomputable def unboundedLowState (Δ : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![(5 + 3 * Δ - Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4,
      (-1 - 3 * Δ + Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4],
   ![(5 - Δ - Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4,
      (-1 + Δ + Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.unboundedLowState`. -/
theorem unboundedLowState_def (Δ : ℝ) : unboundedLowState Δ =
    (![(5 + 3 * Δ - Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4,
        (-1 - 3 * Δ + Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4],
     ![(5 - Δ - Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4,
        (-1 + Δ + Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4]) := rfl

/-- Boundary Nash equilibrium of `unboundedNet` under `unboundedCosts Δ` for `Δ ≥ 1 / 2`, where
the check population uses `(0, 1)`. -/
noncomputable def unboundedHighState (Δ : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![(3 + Δ - Real.sqrt ((1 + Δ) ^ 2 + 4)) / 2,
      (-(1 + Δ) + Real.sqrt ((1 + Δ) ^ 2 + 4)) / 2],
   ![0, 1])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.unboundedHighState`. -/
theorem unboundedHighState_def (Δ : ℝ) : unboundedHighState Δ =
    (![(3 + Δ - Real.sqrt ((1 + Δ) ^ 2 + 4)) / 2,
        (-(1 + Δ) + Real.sqrt ((1 + Δ) ^ 2 + 4)) / 2],
     ![0, 1]) := rfl

private lemma unboundedNet_loads (θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (unboundedNet.hatIncidence *ᵥ θ.1) 0 = θ.1 1 ∧
      (unboundedNet.hatIncidence *ᵥ θ.1) 1 = θ.1 0 ∧
      (unboundedNet.hatIncidence *ᵥ θ.1) 4 = θ.1 0 ∧
      (unboundedNet.hatIncidence *ᵥ θ.1) 6 = θ.1 0 ∧
      (unboundedNet.checkIncidence *ᵥ θ.2) 2 = θ.2 0 ∧
      (unboundedNet.checkIncidence *ᵥ θ.2) 3 = θ.2 1 ∧
      (unboundedNet.checkIncidence *ᵥ θ.2) 4 = θ.2 0 ∧
      (unboundedNet.checkIncidence *ᵥ θ.2) 5 = θ.2 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [TrafficNetwork.hatIncidence_mulVec_apply, TrafficNetwork.checkIncidence_mulVec_apply,
      Fin.sum_univ_two, unboundedNet_hatRoutes_zero, unboundedNet_hatRoutes_one,
      unboundedNet_checkRoutes_zero, unboundedNet_checkRoutes_one]

private lemma unboundedNet_travelTimes {Δ : ℝ} {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 2 ×ˢ simplex 2) (hlt : θ.1 0 + θ.2 0 < 1) :
    unboundedNet.hatTravelTime (unboundedCosts Δ) θ 0 =
        ENNReal.ofReal (2 + (θ.1 0 + θ.2 0) / (1 - (θ.1 0 + θ.2 0))) ∧
      unboundedNet.hatTravelTime (unboundedCosts Δ) θ 1 = ENNReal.ofReal (2 + θ.1 1 + Δ) ∧
      unboundedNet.checkTravelTime (unboundedCosts Δ) θ 0 =
        ENNReal.ofReal (2 + (θ.1 0 + θ.2 0) / (1 - (θ.1 0 + θ.2 0))) ∧
      unboundedNet.checkTravelTime (unboundedCosts Δ) θ 1 = ENNReal.ofReal (2 + θ.2 1) := by
  obtain ⟨h10, _, _⟩ := mem_simplex_two_iff.mp hθ.1
  obtain ⟨h20, _, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨lh0, _, lh4, _, _, lc3, lc4, _⟩ := unboundedNet_loads θ
  have hc_h0 : (unboundedCosts Δ).hat 0 = fun p ↦ ENNReal.ofReal (2 + p.1 + Δ) := rfl
  have hc_h1 : (unboundedCosts Δ).hat 1 = fun _ ↦ 1 := rfl
  have hc_h4 : (unboundedCosts Δ).hat 4 = fun p ↦
      if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤ := rfl
  have hc_h6 : (unboundedCosts Δ).hat 6 = fun _ ↦ 1 := rfl
  have hc_c2 : (unboundedCosts Δ).check 2 = fun _ ↦ 1 := rfl
  have hc_c3 : (unboundedCosts Δ).check 3 = fun p ↦ ENNReal.ofReal (2 + p.2) := rfl
  have hc_c4 : (unboundedCosts Δ).check 4 = fun p ↦
      if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤ := rfl
  have hc_c5 : (unboundedCosts Δ).check 5 = fun _ ↦ 1 := rfl
  have hdiv_nn : 0 ≤ (θ.1 0 + θ.2 0) / (1 - (θ.1 0 + θ.2 0)) :=
    div_nonneg (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [unboundedNet.hatTravelTime_eq_sum_toFinset, unboundedNet_hatRoutes_zero]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hc_h1, hc_h4, hc_h6, lh4, lc4]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have h2 : (1 : ℝ≥0∞) + (ENNReal.ofReal ((θ.1 0 + θ.2 0) / (1 - (θ.1 0 + θ.2 0))) + 1) =
        ENNReal.ofReal 2 + ENNReal.ofReal ((θ.1 0 + θ.2 0) / (1 - (θ.1 0 + θ.2 0))) := by
      rw [show ENNReal.ofReal 2 = 1 + 1 by norm_num]; ring
    rw [h2, ← ENNReal.ofReal_add (by norm_num) hdiv_nn]
  · rw [unboundedNet.hatTravelTime_eq_sum_toFinset, unboundedNet_hatRoutes_one]
    simp [hc_h0, lh0]
  · rw [unboundedNet.checkTravelTime_eq_sum_toFinset, unboundedNet_checkRoutes_zero]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hc_c2, hc_c4, hc_c5, lh4, lc4]
    dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have h2 : (1 : ℝ≥0∞) + (ENNReal.ofReal ((θ.1 0 + θ.2 0) / (1 - (θ.1 0 + θ.2 0))) + 1) =
        ENNReal.ofReal 2 + ENNReal.ofReal ((θ.1 0 + θ.2 0) / (1 - (θ.1 0 + θ.2 0))) := by
      rw [show ENNReal.ofReal 2 = 1 + 1 by norm_num]; ring
    rw [h2, ← ENNReal.ofReal_add (by norm_num) hdiv_nn]
  · rw [unboundedNet.checkTravelTime_eq_sum_toFinset, unboundedNet_checkRoutes_one]
    simp [hc_c3, lc3]

private lemma unboundedNet_lt_one_of_nash {Δ : ℝ} {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : unboundedNet.IsNashEquilibrium (unboundedCosts Δ) θ) : θ.1 0 + θ.2 0 < 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨h10, _, _⟩ := mem_simplex_two_iff.mp hθ.isEquilibriumState.hat_mem_simplex
  obtain ⟨h20, _, _⟩ := mem_simplex_two_iff.mp hθ.isEquilibriumState.check_mem_simplex
  obtain ⟨lh0, _, lh4, _, _, lc3, lc4, _⟩ := unboundedNet_loads θ
  have hnot_lt : ¬ ((unboundedNet.hatIncidence *ᵥ θ.1) 4 +
      (unboundedNet.checkIncidence *ᵥ θ.2) 4 < 1) := by rw [lh4, lc4]; linarith
  have hc_h0 : (unboundedCosts Δ).hat 0 = fun p ↦ ENNReal.ofReal (2 + p.1 + Δ) := rfl
  have hc_h4 : (unboundedCosts Δ).hat 4 = fun p ↦
      if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤ := rfl
  have hc_c3 : (unboundedCosts Δ).check 3 = fun p ↦ ENNReal.ofReal (2 + p.2) := rfl
  have hc_c4 : (unboundedCosts Δ).check 4 = fun p ↦
      if p.1 + p.2 < 1 then ENNReal.ofReal ((p.1 + p.2) / (1 - (p.1 + p.2))) else ⊤ := rfl
  have hT0_top : unboundedNet.hatTravelTime (unboundedCosts Δ) θ 0 = ⊤ := by
    rw [unboundedNet.hatTravelTime_eq_sum_toFinset, unboundedNet_hatRoutes_zero]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hc_h4]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]
    simp
  have hC0_top : unboundedNet.checkTravelTime (unboundedCosts Δ) θ 0 = ⊤ := by
    rw [unboundedNet.checkTravelTime_eq_sum_toFinset, unboundedNet_checkRoutes_zero]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hc_c4]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_lt]
    simp
  have h1pos_or_2pos : 0 < θ.1 0 ∨ 0 < θ.2 0 := by
    rcases eq_or_lt_of_le h10 with h1z | h1p
    · right; linarith
    · left; exact h1p
  rcases h1pos_or_2pos with h1p | h2p
  · have hle := hθ.hatMeanTravelTime_le 1
    rw [← hθ.isEquilibriumState.hatTravelTime_eq_hatMeanTravelTime h1p.ne', hT0_top,
      unboundedNet.hatTravelTime_eq_sum_toFinset, unboundedNet_hatRoutes_one] at hle
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
      hc_h0, lh0] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  · have hle := hθ.checkMeanTravelTime_le 1
    rw [← hθ.isEquilibriumState.checkTravelTime_eq_checkMeanTravelTime h2p.ne', hC0_top,
      unboundedNet.checkTravelTime_eq_sum_toFinset, unboundedNet_checkRoutes_one] at hle
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton,
      hc_c3, lc3] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)

private lemma unboundedNet_nash_unique {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {θ φ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : unboundedNet.IsNashEquilibrium (unboundedCosts Δ) θ)
    (hφ : unboundedNet.IsNashEquilibrium (unboundedCosts Δ) φ) : θ = φ := by
  have hltθ := unboundedNet_lt_one_of_nash hθ
  have hltφ := unboundedNet_lt_one_of_nash hφ
  let s : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ := fun ψ ↦ ψ.1 0 + ψ.2 0
  let f : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun ψ ↦ ![2 + s ψ / (1 - s ψ), 2 + ψ.1 1 + Δ]
  let g : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun ψ ↦ ![2 + s ψ / (1 - s ψ), 2 + ψ.2 1]
  have hf : ∀ {ψ}, ψ ∈ simplex 2 ×ˢ simplex 2 → s ψ < 1 →
      ∀ i, 0 ≤ f ψ i ∧
        unboundedNet.hatTravelTime (unboundedCosts Δ) ψ i = ENNReal.ofReal (f ψ i) := by
    intro ψ hψ hs i
    obtain ⟨h10, h11, _⟩ := mem_simplex_two_iff.mp hψ.1
    obtain ⟨h20, _, _⟩ := mem_simplex_two_iff.mp hψ.2
    have hT := unboundedNet_travelTimes (Δ := Δ) hψ hs
    have hdiv : 0 ≤ s ψ / (1 - s ψ) := div_nonneg (by dsimp [s]; linarith) (by linarith)
    fin_cases i <;> [exact ⟨by simp [f]; linarith, hT.1⟩; exact ⟨by simp [f]; linarith, hT.2.1⟩]
  have hg : ∀ {ψ}, ψ ∈ simplex 2 ×ˢ simplex 2 → s ψ < 1 →
      ∀ j, 0 ≤ g ψ j ∧
        unboundedNet.checkTravelTime (unboundedCosts Δ) ψ j = ENNReal.ofReal (g ψ j) := by
    intro ψ hψ hs j
    obtain ⟨h10, _, _⟩ := mem_simplex_two_iff.mp hψ.1
    obtain ⟨h20, h21, _⟩ := mem_simplex_two_iff.mp hψ.2
    have hT := unboundedNet_travelTimes (Δ := Δ) hψ hs
    have hdiv : 0 ≤ s ψ / (1 - s ψ) := div_nonneg (by dsimp [s]; linarith) (by linarith)
    fin_cases j <;>
      [exact ⟨by simp [g]; linarith, hT.2.2.1⟩; exact ⟨by simp [g]; linarith, hT.2.2.2⟩]
  have hhat := hat_nash_diff_nonpos hθ hφ f
    (hf hθ.isEquilibriumState.mem_prod hltθ) (hf hφ.isEquilibriumState.mem_prod hltφ)
  have hcheck := check_nash_diff_nonpos hθ hφ g
    (hg hθ.isEquilibriumState.mem_prod hltθ) (hg hφ.isEquilibriumState.mem_prod hltφ)
  rw [Fin.sum_univ_two] at hhat hcheck
  simp only [f, g, cons_val_zero, cons_val_one] at hhat hcheck
  obtain ⟨_, _, hθ1s⟩ := mem_simplex_two_iff.mp hθ.isEquilibriumState.hat_mem_simplex
  obtain ⟨_, _, hθ2s⟩ := mem_simplex_two_iff.mp hθ.isEquilibriumState.check_mem_simplex
  obtain ⟨_, _, hφ1s⟩ := mem_simplex_two_iff.mp hφ.isEquilibriumState.hat_mem_simplex
  obtain ⟨_, _, hφ2s⟩ := mem_simplex_two_iff.mp hφ.isEquilibriumState.check_mem_simplex
  have hsum := add_le_add hhat hcheck
  have h1 : 1 - s θ ≠ 0 := by linarith
  have h2 : 1 - s φ ≠ 0 := by linarith
  have hq : s θ / (1 - s θ) - s φ / (1 - s φ) =
      (s θ - s φ) / ((1 - s θ) * (1 - s φ)) := by
    field_simp; ring
  have hcross : 0 ≤ (s θ - s φ) * (s θ / (1 - s θ) - s φ / (1 - s φ)) := by
    rw [hq, ← mul_div_assoc, ← sq]
    exact div_nonneg (sq_nonneg _) (mul_pos (by linarith) (by linarith)).le
  have hcomb : (θ.1 0 - φ.1 0) * ((2 + s θ / (1 - s θ)) - (2 + s φ / (1 - s φ))) +
      (θ.1 1 - φ.1 1) * ((2 + θ.1 1 + Δ) - (2 + φ.1 1 + Δ)) +
      ((θ.2 0 - φ.2 0) * ((2 + s θ / (1 - s θ)) - (2 + s φ / (1 - s φ))) +
        (θ.2 1 - φ.2 1) * ((2 + θ.2 1) - (2 + φ.2 1))) =
      (s θ - s φ) * (s θ / (1 - s θ) - s φ / (1 - s φ)) +
        (θ.1 1 - φ.1 1) ^ 2 + (θ.2 1 - φ.2 1) ^ 2 := by
    dsimp [s]; ring
  have hs_le : (s θ - s φ) * (s θ / (1 - s θ) - s φ / (1 - s φ)) +
      (θ.1 1 - φ.1 1) ^ 2 + (θ.2 1 - φ.2 1) ^ 2 ≤ 0 := by linarith
  have hθ1_eq : θ.1 1 = φ.1 1 := by
    nlinarith [sq_nonneg (θ.1 1 - φ.1 1), sq_nonneg (θ.2 1 - φ.2 1)]
  have hθ2_eq : θ.2 1 = φ.2 1 := by
    nlinarith [sq_nonneg (θ.1 1 - φ.1 1), sq_nonneg (θ.2 1 - φ.2 1)]
  exact eq_of_coords_two_two (by linarith) hθ1_eq (by linarith) hθ2_eq

/-- At `Δ = 1`, `unboundedPrintedState 1` fails to lie in `simplex 2 ×ˢ simplex 2` because its
first check coordinate is negative. -/
theorem unboundedPrintedState_one_not_mem :
    unboundedPrintedState 1 ∉ simplex 2 ×ˢ simplex 2 := by
  intro hmem
  have hc0 : 0 ≤ (5 + 1 - Real.sqrt (1 ^ 2 + 26 * 1 + 17)) / 4 :=
    (mem_simplex_two_iff.mp hmem.2).1
  set r := Real.sqrt (1 ^ 2 + 26 * 1 + 17)
  have hsqrt : (6 : ℝ) < r := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- For `0 ≤ Δ`, `unboundedPrintedState Δ` lies in `simplex 2 ×ˢ simplex 2` iff
`Δ ∈ [0, 1 / 2]`. -/
theorem unboundedPrintedState_mem_prod_iff {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    unboundedPrintedState Δ ∈ simplex 2 ×ˢ simplex 2 ↔ Δ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have hd : 0 ≤ Δ ^ 2 + 26 * Δ + 17 := by nlinarith
  set R := Real.sqrt (Δ ^ 2 + 26 * Δ + 17)
  have hRsq : R ^ 2 = Δ ^ 2 + 26 * Δ + 17 := Real.sq_sqrt hd
  have hRge : 4 ≤ R := (Real.le_sqrt (by norm_num) hd).mpr (by nlinarith)
  constructor
  · intro hmem
    have hc0 : 0 ≤ (unboundedPrintedState Δ).2 0 := (mem_simplex_two_iff.mp hmem.2).1
    simp only [unboundedPrintedState, cons_val_zero] at hc0
    have hle : R ≤ 5 + Δ := by linarith
    have hsq : R ^ 2 ≤ (5 + Δ) ^ 2 := by nlinarith
    exact ⟨hΔ, by linarith⟩
  · intro hIcc
    have hR_le_hat : R ≤ 5 + 5 * Δ :=
      (Real.sqrt_le_left (by linarith [hIcc.1])).mpr (by nlinarith [hIcc.1, hIcc.2])
    have hR_le_chk : R ≤ 5 + Δ :=
      (Real.sqrt_le_left (by linarith [hIcc.1])).mpr (by nlinarith [hIcc.1, hIcc.2])
    have hR_ge_hat : 1 + 5 * Δ ≤ R :=
      (Real.le_sqrt (by linarith [hIcc.1]) hd).mpr (by nlinarith [hIcc.1, hIcc.2])
    have hR_ge_chk : 1 + Δ ≤ R :=
      (Real.le_sqrt (by linarith [hIcc.1]) hd).mpr (by nlinarith [hIcc.1, hIcc.2])
    refine ⟨mem_simplex_two_iff.mpr ⟨?_, ?_, ?_⟩, mem_simplex_two_iff.mpr ⟨?_, ?_, ?_⟩⟩ <;>
      simp [unboundedPrintedState] <;> linarith

/-- At `Δ = 1 / 4`, `unboundedPrintedState (1 / 4)` is not an equilibrium state of `unboundedNet`
under `unboundedCosts (1 / 4)`. -/
theorem not_isEquilibriumState_unboundedPrintedState_quarter :
    ¬ unboundedNet.IsEquilibriumState (unboundedCosts (1 / 4)) (unboundedPrintedState (1 / 4)) := by
  intro heq
  set Δ : ℝ := 1 / 4
  have hmem : unboundedPrintedState Δ ∈ simplex 2 ×ˢ simplex 2 :=
    (unboundedPrintedState_mem_prod_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  set R := Real.sqrt (Δ ^ 2 + 26 * Δ + 17)
  have hRsq : R ^ 2 = Δ ^ 2 + 26 * Δ + 17 := Real.sq_sqrt (by norm_num [Δ])
  have hR_gt : 4 < R := (Real.lt_sqrt (by norm_num)).mpr (by norm_num [Δ])
  have hR_lt5 : R < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num [Δ])
  have hp0 : (unboundedPrintedState Δ).1 0 ≠ 0 := by
    simp only [unboundedPrintedState, cons_val_zero]; change (5 + 5 * Δ - R) / 4 ≠ 0; linarith
  have hp1 : (unboundedPrintedState Δ).1 1 ≠ 0 := by
    simp only [unboundedPrintedState, cons_val_one, cons_val_zero]
    change (-1 - 5 * Δ + R) / 4 ≠ 0; linarith
  have hs : (unboundedPrintedState Δ).1 0 + (unboundedPrintedState Δ).2 0 < 1 := by
    simp only [unboundedPrintedState, cons_val_zero]
    change (5 + 5 * Δ - R) / 4 + (5 + Δ - R) / 4 < 1; linarith
  have hT := unboundedNet_travelTimes (Δ := Δ) hmem hs
  have hTeq := heq.2.1 0 1 hp0 hp1
  rw [hT.1, hT.2.1] at hTeq
  have hsum_nn : 0 ≤ (unboundedPrintedState Δ).1 0 + (unboundedPrintedState Δ).2 0 := by
    linarith [(mem_simplex_two_iff.mp hmem.1).1, (mem_simplex_two_iff.mp hmem.2).1]
  have h1_nn : 0 ≤ (unboundedPrintedState Δ).1 1 := (mem_simplex_two_iff.mp hmem.1).2.1
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (add_nonneg (by norm_num) (div_nonneg hsum_nn (by linarith)))
    (by linarith [show 0 ≤ Δ by norm_num [Δ]])).mp hTeq
  simp only [unboundedPrintedState, cons_val_zero, cons_val_one] at hreal
  set s := (5 + 5 * Δ - R) / 4 + (5 + Δ - R) / 4
  have h1s_ne : 1 - s ≠ 0 := by dsimp [s]; linarith
  have heq_alg : s / (1 - s) = (-1 - 5 * Δ + R) / 4 + Δ := by
    have hreal' : 2 + s / (1 - s) = 2 + (-1 - 5 * Δ + R) / 4 + Δ := hreal
    linarith
  have hpoly : s = (1 - s) * ((-1 - 5 * Δ + R) / 4 + Δ) := by
    rw [← heq_alg]; field_simp
  have hnorm : s = (10 + 6 * Δ - 2 * R) / 4 := by dsimp [s]; ring
  rw [hnorm] at hpoly
  have hlin : R = 59 / 12 := by
    have : 24 * R ^ 2 = 24 * (Δ ^ 2 + 26 * Δ + 17) := by rw [hRsq]
    dsimp [Δ] at hpoly this ⊢
    nlinarith
  nlinarith [show R ^ 2 = (59 / 12) ^ 2 by rw [hlin]]

private lemma unboundedLowState_mem_prod {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    unboundedLowState Δ ∈ simplex 2 ×ˢ simplex 2 := by
  have hd : 0 ≤ Δ ^ 2 + 6 * Δ + 17 := by nlinarith [hΔ.1]
  set R := Real.sqrt (Δ ^ 2 + 6 * Δ + 17)
  have hR_le_hat : R ≤ 5 + 3 * Δ :=
    (Real.sqrt_le_left (by linarith [hΔ.1])).mpr (by nlinarith [hΔ.1, hΔ.2])
  have hR_le_chk : R ≤ 5 - Δ :=
    (Real.sqrt_le_left (by linarith [hΔ.2])).mpr (by nlinarith [hΔ.1, hΔ.2])
  have hR_ge_hat : 1 + 3 * Δ ≤ R :=
    (Real.le_sqrt (by linarith [hΔ.1]) hd).mpr (by nlinarith [hΔ.1, hΔ.2])
  have hR_ge_chk : 1 - Δ ≤ R :=
    (Real.le_sqrt (by linarith [hΔ.2]) hd).mpr (by nlinarith [hΔ.1, hΔ.2])
  refine ⟨mem_simplex_two_iff.mpr ⟨?_, ?_, ?_⟩, mem_simplex_two_iff.mpr ⟨?_, ?_, ?_⟩⟩ <;>
    simp [unboundedLowState] <;> linarith

/-- For `Δ ∈ [0, 1 / 2]`, `unboundedLowState Δ` is the unique Nash equilibrium of `unboundedNet`
under `unboundedCosts Δ`. -/
theorem isNashEquilibrium_unboundedCosts_of_mem_Icc_iff {Δ : ℝ}
    (hΔ : Δ ∈ Set.Icc (0 : ℝ) (1 / 2)) {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    unboundedNet.IsNashEquilibrium (unboundedCosts Δ) θ ↔ θ = unboundedLowState Δ := by
  have hmem := unboundedLowState_mem_prod hΔ
  have hd : 0 ≤ Δ ^ 2 + 6 * Δ + 17 := by nlinarith [hΔ.1]
  set R := Real.sqrt (Δ ^ 2 + 6 * Δ + 17)
  have hRsq : R ^ 2 = Δ ^ 2 + 6 * Δ + 17 := Real.sq_sqrt hd
  have hRge4 : 4 ≤ R := (Real.le_sqrt (by norm_num) hd).mpr (by nlinarith [hΔ.1])
  have hs : (unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0 < 1 := by
    simp only [unboundedLowState, cons_val_zero]
    change (5 + 3 * Δ - R) / 4 + (5 - Δ - R) / 4 < 1
    linarith [hΔ.1, hΔ.2]
  have hT := unboundedNet_travelTimes (Δ := Δ) hmem hs
  set c := ENNReal.ofReal ((7 + Δ + R) / 4)
  have hsum_eq : (unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0 = (5 + Δ - R) / 2 := by
    simp only [unboundedLowState, cons_val_zero]; ring
  have h1s_pos : 0 < 1 - ((unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0) := by linarith
  have hdiv : ((unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0) /
      (1 - ((unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0)) = (-1 + Δ + R) / 4 := by
    rw [hsum_eq, div_eq_iff (by linarith)]; nlinarith
  have hh0 : unboundedNet.hatTravelTime (unboundedCosts Δ) (unboundedLowState Δ) 0 = c := by
    rw [hT.1, hdiv]; dsimp [c]; ring_nf
  have hh1 : unboundedNet.hatTravelTime (unboundedCosts Δ) (unboundedLowState Δ) 1 = c := by
    rw [hT.2.1]; simp only [unboundedLowState, cons_val_one, cons_val_zero, c]
    change ENNReal.ofReal (2 + (-1 - 3 * Δ + R) / 4 + Δ) = _; ring_nf
  have hc0 : unboundedNet.checkTravelTime (unboundedCosts Δ) (unboundedLowState Δ) 0 = c := by
    rw [hT.2.2.1, hdiv]; dsimp [c]; ring_nf
  have hc1 : unboundedNet.checkTravelTime (unboundedCosts Δ) (unboundedLowState Δ) 1 = c := by
    rw [hT.2.2.2]; simp only [unboundedLowState, cons_val_one, cons_val_zero, c]
    change ENNReal.ofReal (2 + (-1 + Δ + R) / 4) = _; ring_nf
  have hNash : unboundedNet.IsNashEquilibrium (unboundedCosts Δ) (unboundedLowState Δ) :=
    (isNashEquilibrium_of_levels unboundedNet (unboundedCosts Δ) hmem.1 hmem.2
      (fun i _ ↦ by fin_cases i <;> [exact hh0; exact hh1])
      (fun i ↦ by fin_cases i <;> [exact hh0.ge; exact hh1.ge])
      (fun j _ ↦ by fin_cases j <;> [exact hc0; exact hc1])
      (fun j ↦ by fin_cases j <;> [exact hc0.ge; exact hc1.ge])).1
  exact ⟨fun hθ ↦ unboundedNet_nash_unique hΔ.1 hθ hNash, fun h ↦ h ▸ hNash⟩

/-- For `Δ ∈ [0, 1 / 2]`, all hat and check route travel times at `unboundedLowState Δ` equal
`ENNReal.ofReal ((7 + Δ + Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4)`. -/
theorem unboundedNet_travelTime_unboundedLowState {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (i j : Fin 2) :
    unboundedNet.hatTravelTime (unboundedCosts Δ) (unboundedLowState Δ) i =
        ENNReal.ofReal ((7 + Δ + Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4) ∧
      unboundedNet.checkTravelTime (unboundedCosts Δ) (unboundedLowState Δ) j =
        ENNReal.ofReal ((7 + Δ + Real.sqrt (Δ ^ 2 + 6 * Δ + 17)) / 4) := by
  have hmem := unboundedLowState_mem_prod hΔ
  have hd : 0 ≤ Δ ^ 2 + 6 * Δ + 17 := by nlinarith [hΔ.1]
  set R := Real.sqrt (Δ ^ 2 + 6 * Δ + 17)
  have hRsq : R ^ 2 = Δ ^ 2 + 6 * Δ + 17 := Real.sq_sqrt hd
  have hRge4 : 4 ≤ R := (Real.le_sqrt (by norm_num) hd).mpr (by nlinarith [hΔ.1])
  have hs : (unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0 < 1 := by
    simp only [unboundedLowState, cons_val_zero]
    change (5 + 3 * Δ - R) / 4 + (5 - Δ - R) / 4 < 1
    linarith [hΔ.1, hΔ.2]
  have hT := unboundedNet_travelTimes (Δ := Δ) hmem hs
  have hsum_eq : (unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0 = (5 + Δ - R) / 2 := by
    simp only [unboundedLowState, cons_val_zero]; ring
  have hdiv : ((unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0) /
      (1 - ((unboundedLowState Δ).1 0 + (unboundedLowState Δ).2 0)) = (-1 + Δ + R) / 4 := by
    rw [hsum_eq, div_eq_iff (by linarith)]; nlinarith
  constructor
  · fin_cases i
    · change unboundedNet.hatTravelTime (unboundedCosts Δ) (unboundedLowState Δ) 0 = _
      rw [hT.1, hdiv]; ring_nf
    · change unboundedNet.hatTravelTime (unboundedCosts Δ) (unboundedLowState Δ) 1 = _
      rw [hT.2.1]; simp only [unboundedLowState, cons_val_one, cons_val_zero]
      change ENNReal.ofReal (2 + (-1 - 3 * Δ + R) / 4 + Δ) = ENNReal.ofReal ((7 + Δ + R) / 4)
      ring_nf
  · fin_cases j
    · change unboundedNet.checkTravelTime (unboundedCosts Δ) (unboundedLowState Δ) 0 = _
      rw [hT.2.2.1, hdiv]; ring_nf
    · change unboundedNet.checkTravelTime (unboundedCosts Δ) (unboundedLowState Δ) 1 = _
      rw [hT.2.2.2]; simp only [unboundedLowState, cons_val_one, cons_val_zero]
      change ENNReal.ofReal (2 + (-1 + Δ + R) / 4) = ENNReal.ofReal ((7 + Δ + R) / 4)
      ring_nf

/-- For `1 / 2 ≤ Δ`, `unboundedHighState Δ` is the unique Nash equilibrium of `unboundedNet` under
`unboundedCosts Δ`. -/
theorem isNashEquilibrium_unboundedCosts_of_half_le_iff {Δ : ℝ} (hΔ : 1 / 2 ≤ Δ)
    {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    unboundedNet.IsNashEquilibrium (unboundedCosts Δ) θ ↔ θ = unboundedHighState Δ := by
  have hΔ0 : 0 ≤ Δ := by linarith
  have hd : 0 ≤ (1 + Δ) ^ 2 + 4 := by positivity
  set R := Real.sqrt ((1 + Δ) ^ 2 + 4)
  have hRsq : R ^ 2 = (1 + Δ) ^ 2 + 4 := Real.sq_sqrt hd
  have hR_le : R ≤ 3 + Δ := (Real.sqrt_le_left (by linarith)).mpr (by nlinarith)
  have hR_gt : 1 + Δ < R := (Real.lt_sqrt (by linarith)).mpr (by nlinarith)
  have h1 : (unboundedHighState Δ).1 ∈ simplex 2 := mem_simplex_two_iff.mpr
    ⟨by simp [unboundedHighState]; linarith, by simp [unboundedHighState]; linarith,
      by simp [unboundedHighState]; ring⟩
  have h2 : (unboundedHighState Δ).2 ∈ simplex 2 := mem_simplex_two_iff.mpr
    ⟨by simp [unboundedHighState], by simp [unboundedHighState], by simp [unboundedHighState]⟩
  have hs : (unboundedHighState Δ).1 0 + (unboundedHighState Δ).2 0 < 1 := by
    simp [unboundedHighState]; linarith
  have hT := unboundedNet_travelTimes (Δ := Δ) ⟨h1, h2⟩ hs
  have hdiv : ((unboundedHighState Δ).1 0 + (unboundedHighState Δ).2 0) /
      (1 - ((unboundedHighState Δ).1 0 + (unboundedHighState Δ).2 0)) =
        (-(1 + Δ) + R) / 2 + Δ := by
    simp only [unboundedHighState, cons_val_zero]
    rw [div_eq_iff (by linarith)]
    nlinarith
  set cHat := ENNReal.ofReal (2 + (-(1 + Δ) + R) / 2 + Δ)
  have hh0 : unboundedNet.hatTravelTime (unboundedCosts Δ) (unboundedHighState Δ) 0 = cHat := by
    rw [hT.1, hdiv]; dsimp [cHat]; ring_nf
  have hh1 : unboundedNet.hatTravelTime (unboundedCosts Δ) (unboundedHighState Δ) 1 = cHat := by
    rw [hT.2.1]; simp only [unboundedHighState, cons_val_one, cons_val_zero, cHat]
    change ENNReal.ofReal (2 + (-(1 + Δ) + R) / 2 + Δ) =
      ENNReal.ofReal (2 + (-(1 + Δ) + R) / 2 + Δ)
    rfl
  have hc0 : cHat = unboundedNet.checkTravelTime (unboundedCosts Δ) (unboundedHighState Δ) 0 := by
    rw [hT.2.2.1, hdiv]; dsimp [cHat]; ring_nf
  have hc1 : unboundedNet.checkTravelTime (unboundedCosts Δ) (unboundedHighState Δ) 1 =
      ENNReal.ofReal 3 := by
    rw [hT.2.2.2]; simp [unboundedHighState]; norm_num
  have h3_le : (3 : ℝ) ≤ 2 + (-(1 + Δ) + R) / 2 + Δ := by
    have hR_ge : 3 - Δ ≤ R := by
      by_cases h3 : 3 - Δ ≤ 0
      · linarith [Real.sqrt_nonneg ((1 + Δ) ^ 2 + 4)]
      · push Not at h3
        exact (Real.le_sqrt h3.le hd).mpr (by nlinarith)
    linarith
  have hc0_ge : ENNReal.ofReal 3 ≤
      unboundedNet.checkTravelTime (unboundedCosts Δ) (unboundedHighState Δ) 0 := by
    rw [← hc0]; exact ENNReal.ofReal_le_ofReal h3_le
  have hNash : unboundedNet.IsNashEquilibrium (unboundedCosts Δ) (unboundedHighState Δ) := by
    refine (isNashEquilibrium_of_levels unboundedNet (unboundedCosts Δ) h1 h2
      (cHat := cHat) (cCheck := ENNReal.ofReal 3) ?_ ?_ ?_ ?_).1
    · intro i _; fin_cases i <;> [exact hh0; exact hh1]
    · intro i; fin_cases i <;> [exact hh0.ge; exact hh1.ge]
    · intro j hj; fin_cases j
      · exfalso; exact hj (by simp [unboundedHighState])
      · exact hc1
    · intro j; fin_cases j <;> [exact hc0_ge; exact hc1.ge]
  exact ⟨fun hθ ↦ unboundedNet_nash_unique hΔ0 hθ hNash, fun h ↦ h ▸ hNash⟩

end UnboundedNetwork

end Papers.arxiv_2411_12416
