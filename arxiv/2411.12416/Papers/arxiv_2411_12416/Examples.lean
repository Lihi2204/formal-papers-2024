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

public import Papers.arxiv_2411_12416.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Pathological Non-Monotone Network and Five-Road Highway-Delay Network

Formalizes the introductory pathological non-monotone example of Section 3 and the five-road
two-population highway-delay network of Section 3.1 of Colombo, Giuzzi, and Marcellini
(`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`,
`\S 3` and `\S 3.1`; `\S 3.2` is formalized in `Papers.arxiv_2411_12416.UnboundedCosts`,
`\S 3.3.1` in `Papers.arxiv_2411_12416.BraessParadox`, and `\S 3.3.2` in
`Papers.arxiv_2411_12416.InducedBraess`):

1. A parallel two-road single-population network (`pathologicalNet`, `pathologicalCosts`) whose
   continuous road travel times violate monotonicity (`¬ IsRoadCostPair pathologicalCosts`),
   separating equilibrium states (`pathologicalStateOne`, `pathologicalStateTwo`), Nash equilibria
   (`pathologicalStateHalf`), and `ε`-Nash equilibria, with nonexistence of `ε`-Nash equilibria
   (`not_isEpsNashEquilibrium_pathologicalNet`).
2. A five-road two-population network (`delayNet`, `delayCosts Δ`) satisfying `ConditionIR`,
   `IsC1RoadCostPair`, and `IsC2RoadCostPair` for `0 ≤ Δ`, where a highway delay `Δ ≥ 0` on the hat
   population's private route `r_2` shifts the unique Nash equilibrium from `delayBaseState` at
   `Δ = 0` along `delayLowState Δ` for `Δ ∈ [0, 4 / 3]`, strictly increases travel times on all
   hat and check routes for `Δ ∈ (0, 4 / 3]`, and saturates at the boundary Nash equilibrium
   `delayHighState` for `Δ ≥ 4 / 3`.

## Main declarations

- `Papers.arxiv_2411_12416.pathologicalNet`,
  `Papers.arxiv_2411_12416.conditionIR_pathologicalNet`,
  `Papers.arxiv_2411_12416.pathologicalCosts`,
  `Papers.arxiv_2411_12416.isContinuousRoadCostPair_pathologicalCosts`,
  `Papers.arxiv_2411_12416.not_isRoadCostPair_pathologicalCosts`.
- `Papers.arxiv_2411_12416.pathologicalStateOne`,
  `Papers.arxiv_2411_12416.pathologicalStateTwo`,
  `Papers.arxiv_2411_12416.pathologicalStateHalf`,
  `Papers.arxiv_2411_12416.isEquilibriumState_pathologicalStateOne`,
  `Papers.arxiv_2411_12416.not_isNashEquilibrium_pathologicalStateOne`,
  `Papers.arxiv_2411_12416.isEquilibriumState_pathologicalStateTwo`,
  `Papers.arxiv_2411_12416.not_isNashEquilibrium_pathologicalStateTwo`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_pathologicalStateHalf`,
  `Papers.arxiv_2411_12416.not_isEpsNashEquilibrium_pathologicalNet`,
  `Papers.arxiv_2411_12416.not_isEpsNashEquilibrium_pathologicalStateHalf`.
- `Papers.arxiv_2411_12416.delayNet`,
  `Papers.arxiv_2411_12416.conditionIR_delayNet`,
  `Papers.arxiv_2411_12416.delayCosts`,
  `Papers.arxiv_2411_12416.isC1RoadCostPair_delayCosts`,
  `Papers.arxiv_2411_12416.isC2RoadCostPair_delayCosts`.
- `Papers.arxiv_2411_12416.delayBaseState`,
  `Papers.arxiv_2411_12416.delayLowState`,
  `Papers.arxiv_2411_12416.delayHighState`,
  `Papers.arxiv_2411_12416.delayLowState_mem_prod_iff`,
  `Papers.arxiv_2411_12416.delayLowState_two_not_mem`,
  `Papers.arxiv_2411_12416.delayNet_hatTravelTime_delayLowState`,
  `Papers.arxiv_2411_12416.delayNet_checkTravelTime_delayLowState`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_delayCosts_of_mem_Icc_iff`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_delayCosts_zero_iff`,
  `Papers.arxiv_2411_12416.delayNet_hatTravelTime_delayBaseState`,
  `Papers.arxiv_2411_12416.delayNet_checkTravelTime_delayBaseState`,
  `Papers.arxiv_2411_12416.delayNet_hatTravelTime_lt_of_pos`,
  `Papers.arxiv_2411_12416.delayNet_checkTravelTime_lt_of_pos`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_delayCosts_of_four_thirds_le_iff`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`):
- `\S 3` intro (`\label{sec:examples}`, lines 752–770): `pathologicalNet`, `pathologicalCosts`,
  `pathologicalStateOne`, `pathologicalStateTwo`, `pathologicalStateHalf`,
  `isContinuousRoadCostPair_pathologicalCosts`, `not_isRoadCostPair_pathologicalCosts`,
  `isEquilibriumState_pathologicalStateOne`, `not_isNashEquilibrium_pathologicalStateOne`,
  `isEquilibriumState_pathologicalStateTwo`, `not_isNashEquilibrium_pathologicalStateTwo`,
  `isNashEquilibrium_pathologicalStateHalf`, `not_isEpsNashEquilibrium_pathologicalNet`,
  `not_isEpsNashEquilibrium_pathologicalStateHalf`.
- `\S 3.1` (`\label{subsec:twopopulations}`, lines 772–956): `delayNet`, `conditionIR_delayNet`,
  `delayCosts`, `isC1RoadCostPair_delayCosts`, `isC2RoadCostPair_delayCosts`, `delayBaseState`,
  `delayLowState`, `delayHighState`, `delayLowState_mem_prod_iff`, `delayLowState_two_not_mem`,
  `delayNet_hatTravelTime_delayLowState`,
  `delayNet_checkTravelTime_delayLowState`, `isNashEquilibrium_delayCosts_of_mem_Icc_iff`,
  `isNashEquilibrium_delayCosts_zero_iff`, `delayNet_hatTravelTime_delayBaseState`,
  `delayNet_checkTravelTime_delayBaseState`, `delayNet_hatTravelTime_lt_of_pos`,
  `delayNet_checkTravelTime_lt_of_pos`, `isNashEquilibrium_delayCosts_of_four_thirds_le_iff`.

## Formalization Notes

In `\S 3.1` (`\label{subsec:twopopulations}`, lines 903–956 of
`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`), line 905 has a minor notation typo
writing `\widehat{T}_i(\theta^*) = \widehat{T}_j(\theta^*) = 7/2` instead of
`\widehat{T}_i(\theta^*) = \widecheck{T}_j(\theta^*) = 7/2`
(`delayNet_hatTravelTime_delayBaseState`, `delayNet_checkTravelTime_delayBaseState`). In addition,
the interior formula `delayLowState Δ = ((1/2 + 3Δ/8, 1/2 - 3Δ/8), (1/2 - Δ/8, 1/2 + Δ/8))` on
lines 947–948 lies in `simplex 2 ×ˢ simplex 2` for `Δ ≥ 0` precisely when `Δ ≤ 4 / 3`
(`delayLowState_mem_prod_iff`, `delayLowState_two_not_mem`,
`isNashEquilibrium_delayCosts_of_mem_Icc_iff`), beyond which the unique Nash equilibrium saturates
at the boundary profile `delayHighState = ((1, 0), (1 / 3, 2 / 3))` for `Δ ≥ 4 / 3`
(`isNashEquilibrium_delayCosts_of_four_thirds_le_iff`).
-/

@[expose] public section

open Filter Finset Matrix Set
open scoped Topology ENNReal

namespace Papers.arxiv_2411_12416

/-! ### Auxiliary Regularity, Simplex, and Variational-Inequality Lemmas -/

section Helpers

private lemma mem_simplex_one_iff {x : Fin 1 → ℝ} : x ∈ simplex 1 ↔ x 0 = 1 := by
  rw [mem_simplex_iff, Fin.sum_univ_one]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Fin.forall_fin_one.mpr (by linarith), h⟩⟩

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

/-! ### 1. Pathological Single-Population Non-Monotone Network (`\S 3` Intro) -/

section Pathological

/-- Two-parallel-road network for the pathological single-population example, with `N = 2`,
`\widehat n = 2` (`\widehat\Gamma = I_2`), and single-route dummy check count `\widecheck n = 1`. -/
def pathologicalNet : TrafficNetwork 2 2 2 1 where
  src := ![0, 0]
  dst := ![1, 1]
  hatOrigin := 0
  hatDest := 1
  checkOrigin := 0
  checkDest := 1
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes := ![
    { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [1], nonempty := by decide, chain := by decide, nodup := by decide }]
  checkRoutes := ![
    { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide }]
  hatRoutes_origin := by decide
  hatRoutes_dest := by decide
  checkRoutes_origin := by decide
  checkRoutes_dest := by decide

/-- Definitional unfolding of `Papers.arxiv_2411_12416.pathologicalNet`. -/
theorem pathologicalNet_def : pathologicalNet =
    { src := ![0, 0], dst := ![1, 1], hatOrigin := 0, hatDest := 1, checkOrigin := 0,
      checkDest := 1, nHat_pos := by decide, nCheck_pos := by decide,
      hatRoutes := ![
        { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [1], nonempty := by decide, chain := by decide, nodup := by decide }],
      checkRoutes := ![
        { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide }],
      hatRoutes_origin := by decide, hatRoutes_dest := by decide,
      checkRoutes_origin := by decide, checkRoutes_dest := by decide } := rfl

/-- Condition `(IR)` holds for `pathologicalNet`. -/
theorem conditionIR_pathologicalNet : pathologicalNet.ConditionIR := by
  have hr0 : (pathologicalNet.hatRoutes 0).roads = [0] := rfl
  have hr1 : (pathologicalNet.hatRoutes 1).roads = [1] := rfl
  have hc0 : (pathologicalNet.checkRoutes 0).roads = [0] := rfl
  rw [pathologicalNet.conditionIR_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨0, by simp [hr0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨1, by simp [hr1], fun k hk ↦ by fin_cases k <;> simp_all⟩
  · fin_cases j; exact ⟨0, by simp [hc0], fun k _ ↦ by fin_cases k; rfl⟩

/-- Road travel-time pair for `pathologicalNet` (`\tau_1(\eta) = 1 + 3\eta` and
`\tau_2(\eta) = 3 - \eta` for the hat population, with zero dummy check cost). -/
noncomputable def pathologicalCosts : RoadCostPair 2 where
  hat := ![fun p ↦ ENNReal.ofReal (1 + 3 * p.1), fun p ↦ ENNReal.ofReal (3 - p.1)]
  check := ![fun _ ↦ 0, fun _ ↦ 0]

/-- Definitional unfolding of `Papers.arxiv_2411_12416.pathologicalCosts`. -/
theorem pathologicalCosts_def : pathologicalCosts =
    { hat := ![fun p ↦ ENNReal.ofReal (1 + 3 * p.1), fun p ↦ ENNReal.ofReal (3 - p.1)],
      check := ![fun _ ↦ 0, fun _ ↦ 0] } := rfl

/-- Boundary strategy profile `((1, 0), (1))` on `pathologicalNet`. -/
def pathologicalStateOne : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (![1, 0], ![1])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.pathologicalStateOne`. -/
theorem pathologicalStateOne_def : pathologicalStateOne = (![1, 0], ![1]) := rfl

/-- Boundary strategy profile `((0, 1), (1))` on `pathologicalNet`. -/
def pathologicalStateTwo : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (![0, 1], ![1])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.pathologicalStateTwo`. -/
theorem pathologicalStateTwo_def : pathologicalStateTwo = (![0, 1], ![1]) := rfl

/-- Symmetric interior strategy profile `((1 / 2, 1 / 2), (1))` on `pathologicalNet`. -/
noncomputable def pathologicalStateHalf : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (![1 / 2, 1 / 2], ![1])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.pathologicalStateHalf`. -/
theorem pathologicalStateHalf_def : pathologicalStateHalf = (![1 / 2, 1 / 2], ![1]) := rfl

private lemma pathologicalNet_hatTravelTime (θ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    pathologicalNet.hatTravelTime pathologicalCosts θ 0 = ENNReal.ofReal (1 + 3 * θ.1 0) ∧
      pathologicalNet.hatTravelTime pathologicalCosts θ 1 = ENNReal.ofReal (3 - θ.1 1) := by
  have hr0 : (pathologicalNet.hatRoutes 0).roads = [0] := rfl
  have hr1 : (pathologicalNet.hatRoutes 1).roads = [1] := rfl
  have hc0 : pathologicalCosts.hat 0 = fun p ↦ ENNReal.ofReal (1 + 3 * p.1) := rfl
  have hc1 : pathologicalCosts.hat 1 = fun p ↦ ENNReal.ofReal (3 - p.1) := rfl
  constructor
  · rw [pathologicalNet.hatTravelTime_eq_sum_toFinset, hr0]
    simp [hc0, TrafficNetwork.hatIncidence_mulVec_apply, Fin.sum_univ_two, hr0, hr1]
  · rw [pathologicalNet.hatTravelTime_eq_sum_toFinset, hr1]
    simp [hc1, TrafficNetwork.hatIncidence_mulVec_apply, Fin.sum_univ_two, hr0, hr1]

private lemma pathologicalNet_checkTravelTime (θ : (Fin 2 → ℝ) × (Fin 1 → ℝ)) (j : Fin 1) :
    pathologicalNet.checkTravelTime pathologicalCosts θ j = 0 := by
  rw [Fin.eq_zero j]
  have hc0 : (pathologicalNet.checkRoutes 0).roads = [0] := rfl
  have hcost0 : pathologicalCosts.check 0 = fun _ ↦ 0 := rfl
  rw [pathologicalNet.checkTravelTime_eq_sum_toFinset, hc0]; simp [hcost0]

/-- All road travel times of `pathologicalCosts` are continuous on `unitSquare`. -/
theorem isContinuousRoadCostPair_pathologicalCosts :
    IsContinuousRoadCostPair pathologicalCosts := by
  rw [isContinuousRoadCostPair_iff]; intro h; fin_cases h <;>
    exact ⟨(ENNReal.continuous_ofReal.comp (by fun_prop)).continuousOn, continuousOn_const⟩

/-- `pathologicalCosts` does not belong to `\mathcal{C}` (`IsRoadCostPair`) because `\tau_2(\eta) =
3 - \eta` is strictly decreasing in `\eta`. -/
theorem not_isRoadCostPair_pathologicalCosts : ¬ IsRoadCostPair pathologicalCosts := by
  rw [isRoadCostPair_iff]; intro h
  have hmono := ((h 1).1.isWeaklyIncreasingBoth).mono_fst
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) zero_le_one
  change ENNReal.ofReal (3 - (0 : ℝ)) ≤ ENNReal.ofReal (3 - (1 : ℝ)) at hmono
  exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hmono

/-- `((1, 0), (1))` is an equilibrium state of `pathologicalNet`. -/
theorem isEquilibriumState_pathologicalStateOne :
    pathologicalNet.IsEquilibriumState pathologicalCosts pathologicalStateOne := by
  refine TrafficNetwork.IsEquilibriumState.of_mem_extremePoints _ _ ?_ ?_
  · rw [mem_extremePoints_simplex_iff]; refine ⟨0, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [pathologicalStateOne]
  · rw [mem_extremePoints_simplex_iff]; refine ⟨0, funext fun j ↦ ?_⟩
    fin_cases j; simp [pathologicalStateOne]

/-- `((1, 0), (1))` is not a Nash equilibrium of `pathologicalNet`. -/
theorem not_isNashEquilibrium_pathologicalStateOne :
    ¬ pathologicalNet.IsNashEquilibrium pathologicalCosts pathologicalStateOne := by
  intro h
  have hle := h.hatMeanTravelTime_le 1
  have hm := h.isEquilibriumState.hatTravelTime_eq_hatMeanTravelTime (i := 0)
    (by simp [pathologicalStateOne])
  rw [← hm, (pathologicalNet_hatTravelTime pathologicalStateOne).1,
    (pathologicalNet_hatTravelTime pathologicalStateOne).2] at hle
  simp only [pathologicalStateOne, cons_val_zero, cons_val_one] at hle
  exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hle

/-- `((0, 1), (1))` is an equilibrium state of `pathologicalNet`. -/
theorem isEquilibriumState_pathologicalStateTwo :
    pathologicalNet.IsEquilibriumState pathologicalCosts pathologicalStateTwo := by
  refine TrafficNetwork.IsEquilibriumState.of_mem_extremePoints _ _ ?_ ?_
  · rw [mem_extremePoints_simplex_iff]; refine ⟨1, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [pathologicalStateTwo]
  · rw [mem_extremePoints_simplex_iff]; refine ⟨0, funext fun j ↦ ?_⟩
    fin_cases j; simp [pathologicalStateTwo]

/-- `((0, 1), (1))` is not a Nash equilibrium of `pathologicalNet`. -/
theorem not_isNashEquilibrium_pathologicalStateTwo :
    ¬ pathologicalNet.IsNashEquilibrium pathologicalCosts pathologicalStateTwo := by
  intro h
  have hle := h.hatMeanTravelTime_le 0
  have hm := h.isEquilibriumState.hatTravelTime_eq_hatMeanTravelTime (i := 1)
    (by simp [pathologicalStateTwo])
  rw [← hm, (pathologicalNet_hatTravelTime pathologicalStateTwo).1,
    (pathologicalNet_hatTravelTime pathologicalStateTwo).2] at hle
  simp only [pathologicalStateTwo, cons_val_zero, cons_val_one] at hle
  exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)) hle

/-- `((1 / 2, 1 / 2), (1))` is a Nash equilibrium of `pathologicalNet`. -/
theorem isNashEquilibrium_pathologicalStateHalf :
    pathologicalNet.IsNashEquilibrium pathologicalCosts pathologicalStateHalf := by
  have h1 : pathologicalStateHalf.1 ∈ simplex 2 := by
    rw [mem_simplex_two_iff]; simp [pathologicalStateHalf]; norm_num
  have h2 : pathologicalStateHalf.2 ∈ simplex 1 := by
    rw [mem_simplex_one_iff]; simp [pathologicalStateHalf]
  have hT := pathologicalNet_hatTravelTime pathologicalStateHalf
  have heq0 : pathologicalNet.hatTravelTime pathologicalCosts pathologicalStateHalf 0 =
      ENNReal.ofReal (5 / 2) := by rw [hT.1]; simp [pathologicalStateHalf]; norm_num
  have heq1 : pathologicalNet.hatTravelTime pathologicalCosts pathologicalStateHalf 1 =
      ENNReal.ofReal (5 / 2) := by rw [hT.2]; simp [pathologicalStateHalf]; norm_num
  refine (isNashEquilibrium_of_levels pathologicalNet pathologicalCosts h1 h2
    (cHat := ENNReal.ofReal (5 / 2)) (cCheck := 0) ?_ ?_ ?_ ?_).1
  · intro i _; fin_cases i <;> [exact heq0; exact heq1]
  · intro i; fin_cases i <;> [exact heq0.ge; exact heq1.ge]
  · intro j _; exact pathologicalNet_checkTravelTime _ j
  · intro j; rw [pathologicalNet_checkTravelTime]

/-- No `ε`-Nash equilibrium exists on `pathologicalNet` under `pathologicalCosts`. -/
theorem not_isEpsNashEquilibrium_pathologicalNet :
    ∀ θ : (Fin 2 → ℝ) × (Fin 1 → ℝ),
      ¬ pathologicalNet.IsEpsNashEquilibrium pathologicalCosts θ := by
  intro θ hεNash
  rw [pathologicalNet.isEpsNashEquilibrium_iff] at hεNash
  rcases hεNash with ⟨heq, εBar, hεBar, hshift⟩
  obtain ⟨h0_nn, h1_nn, hsum⟩ := mem_simplex_two_iff.mp heq.hat_mem_simplex
  rcases eq_or_lt_of_le h0_nn with h0_eq | h0_pos
  · have h1_eq : θ.1 1 = 1 := by linarith
    let ε : ℝ := min εBar (1 / 4)
    have hε_pos : 0 < ε := lt_min hεBar (by norm_num)
    have hε_le : ε ≤ 1 / 4 := min_le_right _ _
    let w : Fin 2 → ℝ := θ.1 - ε • Pi.single 1 1 + ε • Pi.single 0 1
    have hw0 : w 0 = ε := by simp [w, ← h0_eq]
    have hw1 : w 1 = 1 - ε := by simp [w, h1_eq]
    have hw_mem : w ∈ simplex 2 := mem_simplex_two_iff.mpr ⟨by linarith, by linarith, by linarith⟩
    have hineq := (hshift ε ⟨hε_pos, min_le_left _ _⟩).1 1 0 hw_mem
    rw [(pathologicalNet_hatTravelTime θ).2, (pathologicalNet_hatTravelTime (w, θ.2)).1,
      h1_eq] at hineq
    change ENNReal.ofReal (3 - 1) ≤ ENNReal.ofReal (1 + 3 * w 0) at hineq
    rw [hw0] at hineq
    exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)) hineq
  · have h0_ge_half : 1 / 2 ≤ θ.1 0 := by
      by_contra hlt_half; push Not at hlt_half
      have hTeq := heq.2.1 0 1 h0_pos.ne' (by linarith : (0 : ℝ) < θ.1 1).ne'
      rw [(pathologicalNet_hatTravelTime θ).1, (pathologicalNet_hatTravelTime θ).2] at hTeq
      have hreal := (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).mp hTeq
      linarith
    let ε : ℝ := min εBar (θ.1 0)
    have hε_pos : 0 < ε := lt_min hεBar h0_pos
    have hε_le : ε ≤ θ.1 0 := min_le_right _ _
    let w : Fin 2 → ℝ := θ.1 - ε • Pi.single 0 1 + ε • Pi.single 1 1
    have hw0 : w 0 = θ.1 0 - ε := by simp [w]
    have hw1 : w 1 = θ.1 1 + ε := by simp [w]
    have hw_mem : w ∈ simplex 2 := mem_simplex_two_iff.mpr ⟨by linarith, by linarith, by linarith⟩
    have hineq := (hshift ε ⟨hε_pos, min_le_left _ _⟩).1 0 1 hw_mem
    rw [(pathologicalNet_hatTravelTime θ).1, (pathologicalNet_hatTravelTime (w, θ.2)).2] at hineq
    change ENNReal.ofReal (1 + 3 * θ.1 0) ≤ ENNReal.ofReal (3 - w 1) at hineq
    rw [hw1] at hineq
    exact not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hineq

/-- `((1 / 2, 1 / 2), (1))` is not an `ε`-Nash equilibrium of `pathologicalNet`. -/
theorem not_isEpsNashEquilibrium_pathologicalStateHalf :
    ¬ pathologicalNet.IsEpsNashEquilibrium pathologicalCosts pathologicalStateHalf :=
  not_isEpsNashEquilibrium_pathologicalNet pathologicalStateHalf

end Pathological

/-! ### 2. Five-Road Delay Network (`\S 3.1`) -/

section DelayNetwork

/-- Five-road two-population traffic network with `J = 4` junctions, `N = 5` roads, hat routes
`\widehat\gamma_1 = (r_1, r_3)` and `\widehat\gamma_2 = r_2`, and check routes
`\widecheck\gamma_1 = (r_3, r_4)` and `\widecheck\gamma_2 = r_5`. -/
def delayNet : TrafficNetwork 4 5 2 2 where
  src := ![0, 0, 1, 2, 1]
  dst := ![1, 2, 2, 3, 3]
  hatOrigin := 0
  hatDest := 2
  checkOrigin := 1
  checkDest := 3
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes := ![
    { roads := [0, 2], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [1], nonempty := by decide, chain := by decide, nodup := by decide }]
  checkRoutes := ![
    { roads := [2, 3], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [4], nonempty := by decide, chain := by decide, nodup := by decide }]
  hatRoutes_origin := by decide
  hatRoutes_dest := by decide
  checkRoutes_origin := by decide
  checkRoutes_dest := by decide

/-- Definitional unfolding of `Papers.arxiv_2411_12416.delayNet`. -/
theorem delayNet_def : delayNet =
    { src := ![0, 0, 1, 2, 1], dst := ![1, 2, 2, 3, 3], hatOrigin := 0, hatDest := 2,
      checkOrigin := 1, checkDest := 3, nHat_pos := by decide, nCheck_pos := by decide,
      hatRoutes := ![
        { roads := [0, 2], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [1], nonempty := by decide, chain := by decide, nodup := by decide }],
      checkRoutes := ![
        { roads := [2, 3], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [4], nonempty := by decide, chain := by decide, nodup := by decide }],
      hatRoutes_origin := by decide, hatRoutes_dest := by decide,
      checkRoutes_origin := by decide, checkRoutes_dest := by decide } := rfl

private lemma delayNet_hatRoutes_zero : (delayNet.hatRoutes 0).roads = [0, 2] := rfl
private lemma delayNet_hatRoutes_one : (delayNet.hatRoutes 1).roads = [1] := rfl
private lemma delayNet_checkRoutes_zero : (delayNet.checkRoutes 0).roads = [2, 3] := rfl
private lemma delayNet_checkRoutes_one : (delayNet.checkRoutes 1).roads = [4] := rfl

/-- Condition `(IR)` holds for `delayNet`. -/
theorem conditionIR_delayNet : delayNet.ConditionIR := by
  rw [delayNet.conditionIR_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨0, by simp [delayNet_hatRoutes_zero],
        fun k hk ↦ by fin_cases k <;> simp_all [delayNet_hatRoutes_zero, delayNet_hatRoutes_one]⟩
    · exact ⟨1, by simp [delayNet_hatRoutes_one],
        fun k hk ↦ by fin_cases k <;> simp_all [delayNet_hatRoutes_zero, delayNet_hatRoutes_one]⟩
  · fin_cases j
    · exact ⟨3, by simp [delayNet_checkRoutes_zero], fun k hk ↦ by
        fin_cases k <;> simp_all [delayNet_checkRoutes_zero, delayNet_checkRoutes_one]⟩
    · exact ⟨4, by simp [delayNet_checkRoutes_one], fun k hk ↦ by
        fin_cases k <;> simp_all [delayNet_checkRoutes_zero, delayNet_checkRoutes_one]⟩

/-- Road travel-time pair on `delayNet` with highway delay `Δ` on road `r_2` (`index 1`). -/
noncomputable def delayCosts (Δ : ℝ) : RoadCostPair 5 where
  hat := ![fun p ↦ ENNReal.ofReal (1 + p.1), fun p ↦ ENNReal.ofReal (3 + p.1 + Δ),
    fun p ↦ ENNReal.ofReal (1 + p.1 + p.2), fun _ ↦ 0, fun _ ↦ 0]
  check := ![fun _ ↦ 0, fun _ ↦ 0, fun p ↦ ENNReal.ofReal (1 + p.1 + p.2),
    fun p ↦ ENNReal.ofReal (1 + p.2), fun p ↦ ENNReal.ofReal (3 + p.2)]

/-- Definitional unfolding of `Papers.arxiv_2411_12416.delayCosts`. -/
theorem delayCosts_def (Δ : ℝ) : delayCosts Δ =
    { hat := ![fun p ↦ ENNReal.ofReal (1 + p.1), fun p ↦ ENNReal.ofReal (3 + p.1 + Δ),
        fun p ↦ ENNReal.ofReal (1 + p.1 + p.2), fun _ ↦ 0, fun _ ↦ 0],
      check := ![fun _ ↦ 0, fun _ ↦ 0, fun p ↦ ENNReal.ofReal (1 + p.1 + p.2),
        fun p ↦ ENNReal.ofReal (1 + p.2), fun p ↦ ENNReal.ofReal (3 + p.2)] } := rfl

private lemma delayCosts_c1_c2 {Δ : ℝ} (hΔ : 0 ≤ Δ) (h : Fin 5) :
    (IsC1RoadCost ((delayCosts Δ).hat h) ∧ IsC2RoadCost ((delayCosts Δ).hat h)) ∧
      (IsC1RoadCost ((delayCosts Δ).check h) ∧ IsC2RoadCost ((delayCosts Δ).check h)) := by
  fin_cases h
  · exact ⟨isC1AndC2_of_eqOn_affine zero_le_one zero_le_one le_rfl
      fun p _ ↦ by change ENNReal.ofReal (1 + p.1) = _; ring_nf, isC1AndC2_const_zero⟩
  · exact ⟨isC1AndC2_of_eqOn_affine (c := 3 + Δ) (by linarith) zero_le_one le_rfl
      fun p _ ↦ by change ENNReal.ofReal (3 + p.1 + Δ) = _; ring_nf, isC1AndC2_const_zero⟩
  · exact ⟨isC1AndC2_of_eqOn_affine zero_le_one zero_le_one zero_le_one
      fun p _ ↦ by change ENNReal.ofReal (1 + p.1 + p.2) = _; ring_nf,
      isC1AndC2_of_eqOn_affine zero_le_one zero_le_one zero_le_one
      fun p _ ↦ by change ENNReal.ofReal (1 + p.1 + p.2) = _; ring_nf⟩
  · exact ⟨isC1AndC2_const_zero, isC1AndC2_of_eqOn_affine zero_le_one le_rfl zero_le_one
      fun p _ ↦ by change ENNReal.ofReal (1 + p.2) = _; ring_nf⟩
  · exact ⟨isC1AndC2_const_zero, isC1AndC2_of_eqOn_affine (c := 3) (by norm_num) le_rfl zero_le_one
      fun p _ ↦ by change ENNReal.ofReal (3 + p.2) = _; ring_nf⟩

/-- For `0 ≤ Δ`, `delayCosts Δ` satisfies Condition `(C1)`. -/
theorem isC1RoadCostPair_delayCosts {Δ : ℝ} (hΔ : 0 ≤ Δ) : IsC1RoadCostPair (delayCosts Δ) :=
  (isC1RoadCostPair_iff (delayCosts Δ)).mpr fun h ↦
    ⟨(delayCosts_c1_c2 hΔ h).1.1, (delayCosts_c1_c2 hΔ h).2.1⟩

/-- For `0 ≤ Δ`, `delayCosts Δ` satisfies Condition `(C2)`. -/
theorem isC2RoadCostPair_delayCosts {Δ : ℝ} (hΔ : 0 ≤ Δ) : IsC2RoadCostPair (delayCosts Δ) :=
  (isC2RoadCostPair_iff (delayCosts Δ)).mpr fun h ↦
    ⟨(delayCosts_c1_c2 hΔ h).1.2, (delayCosts_c1_c2 hΔ h).2.2⟩

/-- Baseline Nash equilibrium `((1 / 2, 1 / 2), (1 / 2, 1 / 2))` of `delayNet` at `Δ = 0`. -/
noncomputable def delayBaseState : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1 / 2, 1 / 2], ![1 / 2, 1 / 2])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.delayBaseState`. -/
theorem delayBaseState_def : delayBaseState = (![1 / 2, 1 / 2], ![1 / 2, 1 / 2]) := rfl

/-- Interior Nash equilibrium `((1/2 + 3Δ/8, 1/2 - 3Δ/8), (1/2 - Δ/8, 1/2 + Δ/8))` of `delayNet`
for `Δ ∈ [0, 4 / 3]`. -/
noncomputable def delayLowState (Δ : ℝ) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![1 / 2 + 3 * Δ / 8, 1 / 2 - 3 * Δ / 8], ![1 / 2 - Δ / 8, 1 / 2 + Δ / 8])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.delayLowState`. -/
theorem delayLowState_def (Δ : ℝ) : delayLowState Δ =
    (![1 / 2 + 3 * Δ / 8, 1 / 2 - 3 * Δ / 8], ![1 / 2 - Δ / 8, 1 / 2 + Δ / 8]) := rfl

/-- Boundary Nash equilibrium `((1, 0), (1 / 3, 2 / 3))` of `delayNet` for `Δ ≥ 4 / 3`. -/
noncomputable def delayHighState : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (![1, 0], ![1 / 3, 2 / 3])

/-- Definitional unfolding of `Papers.arxiv_2411_12416.delayHighState`. -/
theorem delayHighState_def : delayHighState = (![1, 0], ![1 / 3, 2 / 3]) := rfl

private lemma delayLowState_mem_prod {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) (4 / 3)) :
    delayLowState Δ ∈ simplex 2 ×ˢ simplex 2 :=
  ⟨mem_simplex_two_iff.mpr ⟨by simp [delayLowState]; linarith [hΔ.1],
      by simp [delayLowState]; linarith [hΔ.2], by simp [delayLowState]; ring⟩,
   mem_simplex_two_iff.mpr ⟨by simp [delayLowState]; linarith [hΔ.2],
      by simp [delayLowState]; linarith [hΔ.1], by simp [delayLowState]; ring⟩⟩

/-- For `0 ≤ Δ`, the printed interior profile `delayLowState Δ` lies in `simplex 2 ×ˢ simplex 2` if
and only if `Δ ≤ 4 / 3`. -/
theorem delayLowState_mem_prod_iff {Δ : ℝ} (hΔ₀ : 0 ≤ Δ) :
    delayLowState Δ ∈ simplex 2 ×ˢ simplex 2 ↔ Δ ≤ 4 / 3 := by
  refine ⟨fun hmem ↦ ?_, fun hle ↦ delayLowState_mem_prod ⟨hΔ₀, hle⟩⟩
  have h11 : 0 ≤ (delayLowState Δ).1 1 := (mem_simplex_two_iff.mp hmem.1).2.1
  simp only [delayLowState, Matrix.cons_val_one, Matrix.cons_val_zero] at h11
  linarith

/-- At `Δ = 2 > 4 / 3`, the printed interior formula `delayLowState 2` leaves
`simplex 2 ×ˢ simplex 2` because its second `hat` weight `1 / 2 - 3 * 2 / 8 = -1 / 4` is
negative. -/
theorem delayLowState_two_not_mem : delayLowState 2 ∉ simplex 2 ×ˢ simplex 2 := by
  rw [delayLowState_mem_prod_iff (by norm_num)]
  norm_num

private lemma delayNet_loads (θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (delayNet.hatIncidence *ᵥ θ.1) 0 = θ.1 0 ∧ (delayNet.hatIncidence *ᵥ θ.1) 1 = θ.1 1 ∧
      (delayNet.hatIncidence *ᵥ θ.1) 2 = θ.1 0 ∧ (delayNet.checkIncidence *ᵥ θ.2) 2 = θ.2 0 ∧
      (delayNet.checkIncidence *ᵥ θ.2) 3 = θ.2 0 ∧ (delayNet.checkIncidence *ᵥ θ.2) 4 = θ.2 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [TrafficNetwork.hatIncidence_mulVec_apply, TrafficNetwork.checkIncidence_mulVec_apply,
      Fin.sum_univ_two, delayNet_hatRoutes_zero, delayNet_hatRoutes_one,
      delayNet_checkRoutes_zero, delayNet_checkRoutes_one]

private lemma delayNet_travelTimes {Δ : ℝ} {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 2 ×ˢ simplex 2) :
    delayNet.hatTravelTime (delayCosts Δ) θ 0 = ENNReal.ofReal (2 + 2 * θ.1 0 + θ.2 0) ∧
      delayNet.hatTravelTime (delayCosts Δ) θ 1 = ENNReal.ofReal (3 + θ.1 1 + Δ) ∧
      delayNet.checkTravelTime (delayCosts Δ) θ 0 = ENNReal.ofReal (2 + θ.1 0 + 2 * θ.2 0) ∧
      delayNet.checkTravelTime (delayCosts Δ) θ 1 = ENNReal.ofReal (3 + θ.2 1) := by
  obtain ⟨h10, _, _⟩ := mem_simplex_two_iff.mp hθ.1
  obtain ⟨h20, _, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨lh0, lh1, lh2, lc2, lc3, lc4⟩ := delayNet_loads θ
  have hc_h0 : (delayCosts Δ).hat 0 = fun p ↦ ENNReal.ofReal (1 + p.1) := rfl
  have hc_h1 : (delayCosts Δ).hat 1 = fun p ↦ ENNReal.ofReal (3 + p.1 + Δ) := rfl
  have hc_h2 : (delayCosts Δ).hat 2 = fun p ↦ ENNReal.ofReal (1 + p.1 + p.2) := rfl
  have hc_c2 : (delayCosts Δ).check 2 = fun p ↦ ENNReal.ofReal (1 + p.1 + p.2) := rfl
  have hc_c3 : (delayCosts Δ).check 3 = fun p ↦ ENNReal.ofReal (1 + p.2) := rfl
  have hc_c4 : (delayCosts Δ).check 4 = fun p ↦ ENNReal.ofReal (3 + p.2) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [delayNet.hatTravelTime_eq_sum_toFinset, delayNet_hatRoutes_zero]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, hc_h0, hc_h2, lh0, lh2, lc2,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  · rw [delayNet.hatTravelTime_eq_sum_toFinset, delayNet_hatRoutes_one]; simp [hc_h1, lh1]
  · rw [delayNet.checkTravelTime_eq_sum_toFinset, delayNet_checkRoutes_zero]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton, hc_c2, hc_c3, lh2, lc2, lc3,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  · rw [delayNet.checkTravelTime_eq_sum_toFinset, delayNet_checkRoutes_one]; simp [hc_c4, lc4]

private lemma delayNet_nash_unique {Δ : ℝ} (hΔ : 0 ≤ Δ)
    {θ φ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : delayNet.IsNashEquilibrium (delayCosts Δ) θ)
    (hφ : delayNet.IsNashEquilibrium (delayCosts Δ) φ) : θ = φ := by
  let f : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun ψ ↦ ![2 + 2 * ψ.1 0 + ψ.2 0, 3 + ψ.1 1 + Δ]
  let g : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun ψ ↦ ![2 + ψ.1 0 + 2 * ψ.2 0, 3 + ψ.2 1]
  have hf : ∀ {ψ}, ψ ∈ simplex 2 ×ˢ simplex 2 →
      ∀ i, 0 ≤ f ψ i ∧ delayNet.hatTravelTime (delayCosts Δ) ψ i = ENNReal.ofReal (f ψ i) := by
    intro ψ hψ i
    obtain ⟨h10, h11, _⟩ := mem_simplex_two_iff.mp hψ.1
    obtain ⟨h20, _, _⟩ := mem_simplex_two_iff.mp hψ.2
    have hT := delayNet_travelTimes (Δ := Δ) hψ
    fin_cases i <;> [exact ⟨by simp [f]; linarith, hT.1⟩; exact ⟨by simp [f]; linarith, hT.2.1⟩]
  have hg : ∀ {ψ}, ψ ∈ simplex 2 ×ˢ simplex 2 →
      ∀ j, 0 ≤ g ψ j ∧ delayNet.checkTravelTime (delayCosts Δ) ψ j = ENNReal.ofReal (g ψ j) := by
    intro ψ hψ j
    obtain ⟨h10, _, _⟩ := mem_simplex_two_iff.mp hψ.1
    obtain ⟨h20, h21, _⟩ := mem_simplex_two_iff.mp hψ.2
    have hT := delayNet_travelTimes (Δ := Δ) hψ
    fin_cases j <;>
      [exact ⟨by simp [g]; linarith, hT.2.2.1⟩; exact ⟨by simp [g]; linarith, hT.2.2.2⟩]
  have hhat := hat_nash_diff_nonpos hθ hφ f (hf hθ.isEquilibriumState.mem_prod)
    (hf hφ.isEquilibriumState.mem_prod)
  have hcheck := check_nash_diff_nonpos hθ hφ g (hg hθ.isEquilibriumState.mem_prod)
    (hg hφ.isEquilibriumState.mem_prod)
  rw [Fin.sum_univ_two] at hhat hcheck
  simp only [f, g, cons_val_zero, cons_val_one] at hhat hcheck
  refine eq_of_coords_two_two ?_ ?_ ?_ ?_ <;>
    nlinarith [sq_nonneg (θ.1 0 - φ.1 0), sq_nonneg (θ.1 1 - φ.1 1),
      sq_nonneg (θ.2 0 - φ.2 0), sq_nonneg (θ.2 1 - φ.2 1),
      sq_nonneg ((θ.1 0 - φ.1 0) + (θ.2 0 - φ.2 0))]

/-- For `Δ ∈ [0, 4 / 3]`, all hat route travel times at `delayLowState Δ` equal
`ENNReal.ofReal (7 / 2 + 5 * Δ / 8)`. -/
theorem delayNet_hatTravelTime_delayLowState {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) (4 / 3))
    (i : Fin 2) :
    delayNet.hatTravelTime (delayCosts Δ) (delayLowState Δ) i =
      ENNReal.ofReal (7 / 2 + 5 * Δ / 8) := by
  have hT := delayNet_travelTimes (Δ := Δ) (delayLowState_mem_prod hΔ)
  fin_cases i
  · change delayNet.hatTravelTime (delayCosts Δ) (delayLowState Δ) 0 = _
    rw [hT.1]; simp [delayLowState]; ring_nf
  · change delayNet.hatTravelTime (delayCosts Δ) (delayLowState Δ) 1 = _
    rw [hT.2.1]; simp [delayLowState]; ring_nf

/-- For `Δ ∈ [0, 4 / 3]`, all check route travel times at `delayLowState Δ` equal
`ENNReal.ofReal (7 / 2 + Δ / 8)`. -/
theorem delayNet_checkTravelTime_delayLowState {Δ : ℝ} (hΔ : Δ ∈ Set.Icc (0 : ℝ) (4 / 3))
    (j : Fin 2) :
    delayNet.checkTravelTime (delayCosts Δ) (delayLowState Δ) j =
      ENNReal.ofReal (7 / 2 + Δ / 8) := by
  have hT := delayNet_travelTimes (Δ := Δ) (delayLowState_mem_prod hΔ)
  fin_cases j
  · change delayNet.checkTravelTime (delayCosts Δ) (delayLowState Δ) 0 = _
    rw [hT.2.2.1]; simp [delayLowState]; ring_nf
  · change delayNet.checkTravelTime (delayCosts Δ) (delayLowState Δ) 1 = _
    rw [hT.2.2.2]; simp [delayLowState]; ring_nf

/-- For `Δ ∈ [0, 4 / 3]`, `delayLowState Δ` is the unique Nash equilibrium of `delayNet` under
`delayCosts Δ`. -/
theorem isNashEquilibrium_delayCosts_of_mem_Icc_iff {Δ : ℝ}
    (hΔ : Δ ∈ Set.Icc (0 : ℝ) (4 / 3)) {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    delayNet.IsNashEquilibrium (delayCosts Δ) θ ↔ θ = delayLowState Δ := by
  have hmem := delayLowState_mem_prod hΔ
  have hNash : delayNet.IsNashEquilibrium (delayCosts Δ) (delayLowState Δ) :=
    (isNashEquilibrium_of_levels delayNet (delayCosts Δ) hmem.1 hmem.2
      (fun i _ ↦ delayNet_hatTravelTime_delayLowState hΔ i)
      (fun i ↦ (delayNet_hatTravelTime_delayLowState hΔ i).ge)
      (fun j _ ↦ delayNet_checkTravelTime_delayLowState hΔ j)
      (fun j ↦ (delayNet_checkTravelTime_delayLowState hΔ j).ge)).1
  exact ⟨fun hθ ↦ delayNet_nash_unique hΔ.1 hθ hNash, fun h ↦ h ▸ hNash⟩

private lemma delayLowState_zero_eq : delayLowState 0 = delayBaseState := by
  refine eq_of_coords_two_two ?_ ?_ ?_ ?_ <;> simp [delayLowState, delayBaseState]

/-- At `Δ = 0`, `delayBaseState = ((1 / 2, 1 / 2), (1 / 2, 1 / 2))` is the unique Nash equilibrium
of `delayNet` under `delayCosts 0`. -/
theorem isNashEquilibrium_delayCosts_zero_iff {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    delayNet.IsNashEquilibrium (delayCosts 0) θ ↔ θ = delayBaseState := by
  rw [isNashEquilibrium_delayCosts_of_mem_Icc_iff ⟨le_rfl, by norm_num⟩, delayLowState_zero_eq]

/-- At `Δ = 0`, all hat route travel times at `delayBaseState` equal `ENNReal.ofReal (7 / 2)`. -/
theorem delayNet_hatTravelTime_delayBaseState (i : Fin 2) :
    delayNet.hatTravelTime (delayCosts 0) delayBaseState i = ENNReal.ofReal (7 / 2) := by
  simpa [delayLowState_zero_eq] using
    delayNet_hatTravelTime_delayLowState ⟨le_rfl, by norm_num⟩ i

/-- At `Δ = 0`, all check route travel times at `delayBaseState` equal `ENNReal.ofReal (7 / 2)`. -/
theorem delayNet_checkTravelTime_delayBaseState (j : Fin 2) :
    delayNet.checkTravelTime (delayCosts 0) delayBaseState j = ENNReal.ofReal (7 / 2) := by
  simpa [delayLowState_zero_eq] using
    delayNet_checkTravelTime_delayLowState ⟨le_rfl, by norm_num⟩ j

/-- For `Δ ∈ (0, 4 / 3]`, every hat route travel time at `delayLowState Δ` strictly exceeds its
baseline value `ENNReal.ofReal (7 / 2)`. -/
theorem delayNet_hatTravelTime_lt_of_pos {Δ : ℝ} (hΔ : Δ ∈ Set.Ioc (0 : ℝ) (4 / 3))
    (i : Fin 2) :
    delayNet.hatTravelTime (delayCosts 0) delayBaseState i <
      delayNet.hatTravelTime (delayCosts Δ) (delayLowState Δ) i := by
  rw [delayNet_hatTravelTime_delayBaseState i,
    delayNet_hatTravelTime_delayLowState ⟨hΔ.1.le, hΔ.2⟩ i]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hΔ.1])).mpr (by linarith [hΔ.1])

/-- For `Δ ∈ (0, 4 / 3]`, every check route travel time at `delayLowState Δ` strictly exceeds its
baseline value `ENNReal.ofReal (7 / 2)`. -/
theorem delayNet_checkTravelTime_lt_of_pos {Δ : ℝ} (hΔ : Δ ∈ Set.Ioc (0 : ℝ) (4 / 3))
    (j : Fin 2) :
    delayNet.checkTravelTime (delayCosts 0) delayBaseState j <
      delayNet.checkTravelTime (delayCosts Δ) (delayLowState Δ) j := by
  rw [delayNet_checkTravelTime_delayBaseState j,
    delayNet_checkTravelTime_delayLowState ⟨hΔ.1.le, hΔ.2⟩ j]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hΔ.1])).mpr (by linarith [hΔ.1])

/-- For `4 / 3 ≤ Δ`, `delayHighState = ((1, 0), (1 / 3, 2 / 3))` is the unique Nash equilibrium of
`delayNet` under `delayCosts Δ`. -/
theorem isNashEquilibrium_delayCosts_of_four_thirds_le_iff {Δ : ℝ} (hΔ : 4 / 3 ≤ Δ)
    {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    delayNet.IsNashEquilibrium (delayCosts Δ) θ ↔ θ = delayHighState := by
  have h1 : delayHighState.1 ∈ simplex 2 := mem_simplex_two_iff.mpr
    ⟨by simp [delayHighState], by simp [delayHighState], by simp [delayHighState]⟩
  have h2 : delayHighState.2 ∈ simplex 2 := mem_simplex_two_iff.mpr
    ⟨by simp [delayHighState], by simp [delayHighState]; norm_num,
      by simp [delayHighState]; norm_num⟩
  have hT := delayNet_travelTimes (Δ := Δ) ⟨h1, h2⟩
  have hh0 : delayNet.hatTravelTime (delayCosts Δ) delayHighState 0 = ENNReal.ofReal (13 / 3) := by
    rw [hT.1]; simp [delayHighState]; norm_num
  have hh1 : ENNReal.ofReal (13 / 3) ≤ delayNet.hatTravelTime (delayCosts Δ) delayHighState 1 := by
    rw [hT.2.1]
    simp only [delayHighState, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hc0 : delayNet.checkTravelTime (delayCosts Δ) delayHighState 0 =
      ENNReal.ofReal (11 / 3) := by
    rw [hT.2.2.1]; simp [delayHighState]; norm_num
  have hc1 : delayNet.checkTravelTime (delayCosts Δ) delayHighState 1 =
      ENNReal.ofReal (11 / 3) := by
    rw [hT.2.2.2]; simp [delayHighState]; norm_num
  have hNash : delayNet.IsNashEquilibrium (delayCosts Δ) delayHighState := by
    refine (isNashEquilibrium_of_levels delayNet (delayCosts Δ) h1 h2
      (cHat := ENNReal.ofReal (13 / 3)) (cCheck := ENNReal.ofReal (11 / 3)) ?_ ?_ ?_ ?_).1
    · intro i hi; fin_cases i
      · exact hh0
      · exfalso; exact hi (by simp [delayHighState])
    · intro i; fin_cases i <;> [exact hh0.ge; exact hh1]
    · intro j _; fin_cases j <;> [exact hc0; exact hc1]
    · intro j; fin_cases j <;> [exact hc0.ge; exact hc1.ge]
  exact ⟨fun hθ ↦ delayNet_nash_unique (by linarith) hθ hNash, fun h ↦ h ▸ hNash⟩

end DelayNetwork

end Papers.arxiv_2411_12416
