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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Same-Network Two-Population Braess Paradox (Trucks and Cars)

Formalizes the same-network two-population Braess paradox for trucks (`hat`) and cars (`check`)
from Section 3.3.1 of Colombo, Giuzzi, and Marcellini
(`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`,
`\S 3.3.1`; the cross-population induced Braess paradox of
`\S 3.3.2` is formalized in `Papers.arxiv_2411_12416.InducedBraess`) under standard Lean axioms:

1. Pre-addition four-road diamond network (`braessPreNet`, `braessPreCosts`) shared by trucks and
   cars with asymmetric congestion, establishing Condition `(IR)`, Conditions `(C1)` and `(C2)`,
   route travel-time formulas, and uniqueness of the symmetric Nash equilibrium `braessPreState`
   with equilibrium mean travel times `65` and `44` (`isNashEquilibrium_braessPreCosts_iff`).
2. Post-addition five-road network (`braessPostNet`, `braessPostCosts`) obtained by inserting a
   zero-cost shortcut road, establishing Condition `(IR)`, Conditions `(C1)` and `(C2)`, route
   travel-time formulas, uniqueness of the all-shortcut Nash equilibrium `braessPostState`
   (`isNashEquilibrium_braessPostCosts_iff`), and strict degradation of equilibrium mean travel
   times for both populations (`65 < 80` and `44 < 56`).

## Main declarations

- `Papers.arxiv_2411_12416.braessPreNet`, `Papers.arxiv_2411_12416.conditionIR_braessPreNet`,
  `Papers.arxiv_2411_12416.braessPreCosts`,
  `Papers.arxiv_2411_12416.isRoadCostPair_braessPreCosts`,
  `Papers.arxiv_2411_12416.isC1RoadCostPair_braessPreCosts`,
  `Papers.arxiv_2411_12416.isC2RoadCostPair_braessPreCosts`,
  `Papers.arxiv_2411_12416.braessPreState`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_braessPreCosts_iff`.
- `Papers.arxiv_2411_12416.braessPostNet`, `Papers.arxiv_2411_12416.conditionIR_braessPostNet`,
  `Papers.arxiv_2411_12416.braessPostCosts`,
  `Papers.arxiv_2411_12416.isRoadCostPair_braessPostCosts`,
  `Papers.arxiv_2411_12416.isC1RoadCostPair_braessPostCosts`,
  `Papers.arxiv_2411_12416.isC2RoadCostPair_braessPostCosts`,
  `Papers.arxiv_2411_12416.braessPostState`,
  `Papers.arxiv_2411_12416.braessPostNet_hatTravelTime_postState_zero`,
  `Papers.arxiv_2411_12416.braessPostNet_hatTravelTime_postState_one`,
  `Papers.arxiv_2411_12416.braessPostNet_hatTravelTime_postState_zero_ne_95`,
  `Papers.arxiv_2411_12416.braessPostNet_hatTravelTime_postState_one_ne_95`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_braessPostCosts_iff`,
  `Papers.arxiv_2411_12416.braessPreNet_hatMeanTravelTime_lt_post`,
  `Papers.arxiv_2411_12416.braessPreNet_checkMeanTravelTime_lt_post`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`):
`\S 3.3.1` (`\label{subsec:braess-paradox-2}`,
`\eqref{eq:BraessPrima}`, `\eqref{eq:Braess}`, lines 1153–1456).

## Formalization Notes

In `\S 3.3.1` (`\label{subsec:trucks-cars-same}`, lines 1385–1435 of `arXiv:2411.12416v1`), lines
1431 and 1434 print `\widehat T_1(\theta^*) = \widehat T_2(\theta^*) = 95` at
`\theta^* = ((0, 0, 1), (0, 0, 1))`, whereas `\eqref{eq:Braess}` (lines 1391–1397) yields
`45 + 40 = 85` (`braessPostNet_hatTravelTime_postState_zero`,
`braessPostNet_hatTravelTime_postState_one`, `braessPostNet_hatTravelTime_postState_zero_ne_95`,
`braessPostNet_hatTravelTime_postState_one_ne_95`); since `80 < 85`, `\theta^*` remains the unique
Nash equilibrium and the strict Braess paradox comparisons `65 < 80` and `44 < 56` hold. Also note
minor print typos `\widecheck\gamma_2` for `\widecheck\gamma_3` (line 1385) and `\widecheck\theta_3`
for `\widehat\theta_3` inside `8(\widehat\theta_2 + \widehat\theta_3)` (line 1412).
-/

public section

open Filter Finset Matrix Set
open scoped Topology ENNReal

namespace Papers.arxiv_2411_12416

/-! ### Auxiliary Simplex, Regularity, and Variational-Inequality Lemmas -/

section Helpers

private lemma mem_simplex_two_iff {x : Fin 2 → ℝ} :
    x ∈ simplex 2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := by
  rw [mem_simplex_iff, Fin.sum_univ_two, Fin.forall_fin_two]
  tauto

private lemma mem_simplex_three_iff {x : Fin 3 → ℝ} :
    x ∈ simplex 3 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 := by
  rw [mem_simplex_iff, Fin.sum_univ_three]
  refine ⟨fun ⟨h0, hs⟩ ↦ ⟨h0 0, h0 1, h0 2, hs⟩, fun ⟨h0, h1, h2, hs⟩ ↦ ⟨fun i ↦ ?_, hs⟩⟩
  fin_cases i <;> assumption

private lemma eq_of_coords_two_two {θ φ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (h0 : θ.1 0 = φ.1 0) (h1 : θ.1 1 = φ.1 1) (c0 : θ.2 0 = φ.2 0) (c1 : θ.2 1 = φ.2 1) :
    θ = φ :=
  Prod.ext (funext <| Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    (funext <| Fin.forall_fin_two.mpr ⟨c0, c1⟩)

private lemma eq_of_coords_three_three {θ φ : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h0 : θ.1 0 = φ.1 0) (h1 : θ.1 1 = φ.1 1) (h2 : θ.1 2 = φ.1 2)
    (c0 : θ.2 0 = φ.2 0) (c1 : θ.2 1 = φ.2 1) (c2 : θ.2 2 = φ.2 2) :
    θ = φ := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i <;> assumption
  · fin_cases j <;> assumption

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
  isC1AndC2_of_eqOn_affine (c := 0) (a := 0) (b := 0) le_rfl le_rfl le_rfl fun _ _ ↦ by simp

private lemma isC1AndC2_const_ofReal {c : ℝ} (hc : 0 ≤ c) :
    IsC1RoadCost (fun _ : ℝ × ℝ ↦ ENNReal.ofReal c) ∧
      IsC2RoadCost (fun _ : ℝ × ℝ ↦ ENNReal.ofReal c) :=
  isC1AndC2_of_eqOn_affine (c := c) (a := 0) (b := 0) hc le_rfl le_rfl fun _ _ ↦ by simp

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

/-! ### Trucks and Cars on the Same Network (`\S 3.3.1`) -/

section SameNetworkBraess

/-- Classical four-road, four-junction diamond network before shortcut addition, shared by both
populations (`hat` trucks and `check` cars), with upper route `[1, 2]` and lower route `[0, 3]`. -/
def braessPreNet : TrafficNetwork 4 4 2 2 where
  src := ![0, 0, 1, 2]
  dst := ![2, 1, 3, 3]
  hatOrigin := 0
  hatDest := 3
  checkOrigin := 0
  checkDest := 3
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes := ![
    { roads := [1, 2], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [0, 3], nonempty := by decide, chain := by decide, nodup := by decide }]
  checkRoutes := ![
    { roads := [1, 2], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [0, 3], nonempty := by decide, chain := by decide, nodup := by decide }]
  hatRoutes_origin := by decide
  hatRoutes_dest := by decide
  checkRoutes_origin := by decide
  checkRoutes_dest := by decide

/-- Definitional unfolding of `braessPreNet`. -/
theorem braessPreNet_def : braessPreNet =
    { src := ![0, 0, 1, 2], dst := ![2, 1, 3, 3], hatOrigin := 0, hatDest := 3,
      checkOrigin := 0, checkDest := 3, nHat_pos := by decide, nCheck_pos := by decide,
      hatRoutes := ![
        { roads := [1, 2], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [0, 3], nonempty := by decide, chain := by decide, nodup := by decide }],
      checkRoutes := ![
        { roads := [1, 2], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [0, 3], nonempty := by decide, chain := by decide, nodup := by decide }],
      hatRoutes_origin := by decide, hatRoutes_dest := by decide,
      checkRoutes_origin := by decide, checkRoutes_dest := by decide } := by rfl

private lemma braessPreNet_routes :
    (braessPreNet.hatRoutes 0).roads = [1, 2] ∧
      (braessPreNet.hatRoutes 1).roads = [0, 3] ∧
      (braessPreNet.checkRoutes 0).roads = [1, 2] ∧
      (braessPreNet.checkRoutes 1).roads = [0, 3] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Independent-route condition `(IR)` holds for `braessPreNet`. -/
theorem conditionIR_braessPreNet : braessPreNet.ConditionIR := by
  obtain ⟨hr0, hr1, hc0, hc1⟩ := braessPreNet_routes
  rw [braessPreNet.conditionIR_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨1, by simp [hr0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨0, by simp [hr1], fun k hk ↦ by fin_cases k <;> simp_all⟩
  · fin_cases j
    · exact ⟨1, by simp [hc0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨0, by simp [hc1], fun k hk ↦ by fin_cases k <;> simp_all⟩

/-- Road travel-time pair on `braessPreNet`, where `hat` trucks are uncoupled from `check` cars
while `check` cars experience additional linear congestion from `hat` trucks on roads `1` and
`3`. -/
noncomputable def braessPreCosts : RoadCostPair 4 where
  hat := ![fun _ ↦ ENNReal.ofReal 45, fun p ↦ ENNReal.ofReal (40 * p.1),
    fun _ ↦ ENNReal.ofReal 45, fun p ↦ ENNReal.ofReal (40 * p.1)]
  check := ![fun _ ↦ ENNReal.ofReal 30, fun p ↦ ENNReal.ofReal (20 * p.2 + 8 * p.1),
    fun _ ↦ ENNReal.ofReal 30, fun p ↦ ENNReal.ofReal (20 * p.2 + 8 * p.1)]

/-- Definitional unfolding of `braessPreCosts`. -/
theorem braessPreCosts_def : braessPreCosts =
    { hat := ![fun _ ↦ ENNReal.ofReal 45, fun p ↦ ENNReal.ofReal (40 * p.1),
        fun _ ↦ ENNReal.ofReal 45, fun p ↦ ENNReal.ofReal (40 * p.1)],
      check := ![fun _ ↦ ENNReal.ofReal 30, fun p ↦ ENNReal.ofReal (20 * p.2 + 8 * p.1),
        fun _ ↦ ENNReal.ofReal 30, fun p ↦ ENNReal.ofReal (20 * p.2 + 8 * p.1)] } := by rfl

private lemma braessPreCosts_c1_c2 (h : Fin 4) :
    (IsC1RoadCost (braessPreCosts.hat h) ∧ IsC2RoadCost (braessPreCosts.hat h)) ∧
      (IsC1RoadCost (braessPreCosts.check h) ∧ IsC2RoadCost (braessPreCosts.check h)) := by
  fin_cases h
  · exact ⟨isC1AndC2_const_ofReal (by norm_num), isC1AndC2_const_ofReal (by norm_num)⟩
  · exact ⟨isC1AndC2_of_eqOn_affine (c := 0) (a := 40) (b := 0) le_rfl (by norm_num) le_rfl
      fun p _ ↦ by change ENNReal.ofReal (40 * p.1) = _; ring_nf,
      isC1AndC2_of_eqOn_affine (c := 0) (a := 8) (b := 20) le_rfl (by norm_num) (by norm_num)
      fun p _ ↦ by change ENNReal.ofReal (20 * p.2 + 8 * p.1) = _; ring_nf⟩
  · exact ⟨isC1AndC2_const_ofReal (by norm_num), isC1AndC2_const_ofReal (by norm_num)⟩
  · exact ⟨isC1AndC2_of_eqOn_affine (c := 0) (a := 40) (b := 0) le_rfl (by norm_num) le_rfl
      fun p _ ↦ by change ENNReal.ofReal (40 * p.1) = _; ring_nf,
      isC1AndC2_of_eqOn_affine (c := 0) (a := 8) (b := 20) le_rfl (by norm_num) (by norm_num)
      fun p _ ↦ by change ENNReal.ofReal (20 * p.2 + 8 * p.1) = _; ring_nf⟩

/-- Every road cost in `braessPreCosts` belongs to class `\mathcal{C}` (`IsRoadCostPair`). -/
theorem isRoadCostPair_braessPreCosts : IsRoadCostPair braessPreCosts :=
  (isRoadCostPair_iff braessPreCosts).mpr fun h ↦
    ⟨(braessPreCosts_c1_c2 h).1.1.isRoadCost, (braessPreCosts_c1_c2 h).2.1.isRoadCost⟩

/-- `braessPreCosts` satisfies smooth regularity condition `(C1)`. -/
theorem isC1RoadCostPair_braessPreCosts : IsC1RoadCostPair braessPreCosts :=
  (isC1RoadCostPair_iff braessPreCosts).mpr fun h ↦
    ⟨(braessPreCosts_c1_c2 h).1.1, (braessPreCosts_c1_c2 h).2.1⟩

/-- `braessPreCosts` satisfies convexity condition `(C2)`. -/
theorem isC2RoadCostPair_braessPreCosts : IsC2RoadCostPair braessPreCosts :=
  (isC2RoadCostPair_iff braessPreCosts).mpr fun h ↦
    ⟨(braessPreCosts_c1_c2 h).1.2, (braessPreCosts_c1_c2 h).2.2⟩

private lemma braessPreNet_loads (θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (braessPreNet.hatIncidence *ᵥ θ.1) 1 = θ.1 0 ∧
      (braessPreNet.hatIncidence *ᵥ θ.1) 3 = θ.1 1 ∧
      (braessPreNet.checkIncidence *ᵥ θ.2) 1 = θ.2 0 ∧
      (braessPreNet.checkIncidence *ᵥ θ.2) 3 = θ.2 1 := by
  obtain ⟨hr0, hr1, hc0, hc1⟩ := braessPreNet_routes
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [TrafficNetwork.hatIncidence_mulVec_apply, TrafficNetwork.checkIncidence_mulVec_apply,
      Fin.sum_univ_two, hr0, hr1, hc0, hc1]

/-- First `hat` route travel time on `braessPreNet` for `θ ∈ simplex 2 ×ˢ simplex 2`. -/
theorem braessPreNet_hatTravelTime_zero {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 2 ×ˢ simplex 2) :
    braessPreNet.hatTravelTime braessPreCosts θ 0 = ENNReal.ofReal (45 + 40 * θ.1 0) := by
  obtain ⟨h10, _, _⟩ := mem_simplex_two_iff.mp hθ.1
  obtain ⟨hr0, _, _, _⟩ := braessPreNet_routes
  obtain ⟨lh1, _, _, _⟩ := braessPreNet_loads θ
  rw [braessPreNet.hatTravelTime_eq_sum_toFinset, hr0]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal (40 * (braessPreNet.hatIncidence *ᵥ θ.1) 1) + ENNReal.ofReal 45 = _
  rw [lh1, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  ring_nf

/-- Second `hat` route travel time on `braessPreNet` for `θ ∈ simplex 2 ×ˢ simplex 2`. -/
theorem braessPreNet_hatTravelTime_one {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 2 ×ˢ simplex 2) :
    braessPreNet.hatTravelTime braessPreCosts θ 1 = ENNReal.ofReal (45 + 40 * θ.1 1) := by
  obtain ⟨_, h11, _⟩ := mem_simplex_two_iff.mp hθ.1
  obtain ⟨_, hr1, _, _⟩ := braessPreNet_routes
  obtain ⟨_, lh3, _, _⟩ := braessPreNet_loads θ
  rw [braessPreNet.hatTravelTime_eq_sum_toFinset, hr1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal 45 + ENNReal.ofReal (40 * (braessPreNet.hatIncidence *ᵥ θ.1) 3) = _
  rw [lh3, ← ENNReal.ofReal_add (by norm_num) (by linarith)]

/-- First `check` route travel time on `braessPreNet` for `θ ∈ simplex 2 ×ˢ simplex 2`. -/
theorem braessPreNet_checkTravelTime_zero {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 2 ×ˢ simplex 2) :
    braessPreNet.checkTravelTime braessPreCosts θ 0 =
      ENNReal.ofReal (30 + 20 * θ.2 0 + 8 * θ.1 0) := by
  obtain ⟨h10, _, _⟩ := mem_simplex_two_iff.mp hθ.1
  obtain ⟨h20, _, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨_, _, hc0, _⟩ := braessPreNet_routes
  obtain ⟨lh1, _, lc1, _⟩ := braessPreNet_loads θ
  rw [braessPreNet.checkTravelTime_eq_sum_toFinset, hc0]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal (20 * (braessPreNet.checkIncidence *ᵥ θ.2) 1 +
      8 * (braessPreNet.hatIncidence *ᵥ θ.1) 1) + ENNReal.ofReal 30 = _
  rw [lc1, lh1, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  ring_nf

/-- Second `check` route travel time on `braessPreNet` for `θ ∈ simplex 2 ×ˢ simplex 2`. -/
theorem braessPreNet_checkTravelTime_one {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 2 ×ˢ simplex 2) :
    braessPreNet.checkTravelTime braessPreCosts θ 1 =
      ENNReal.ofReal (30 + 20 * θ.2 1 + 8 * θ.1 1) := by
  obtain ⟨_, h11, _⟩ := mem_simplex_two_iff.mp hθ.1
  obtain ⟨_, h21, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨_, _, _, hc1⟩ := braessPreNet_routes
  obtain ⟨_, lh3, _, lc3⟩ := braessPreNet_loads θ
  rw [braessPreNet.checkTravelTime_eq_sum_toFinset, hc1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal 30 + ENNReal.ofReal (20 * (braessPreNet.checkIncidence *ᵥ θ.2) 3 +
      8 * (braessPreNet.hatIncidence *ᵥ θ.1) 3) = _
  rw [lc3, lh3, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
  ring_nf

/-- Symmetric equilibrium profile `((1 / 2, 1 / 2), (1 / 2, 1 / 2))` on `braessPreNet`. -/
noncomputable def braessPreState : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![1 / 2, 1 / 2], ![1 / 2, 1 / 2])

/-- Definitional unfolding of `braessPreState`. -/
theorem braessPreState_def : braessPreState = (![1 / 2, 1 / 2], ![1 / 2, 1 / 2]) := by rfl

/-- `braessPreState` belongs to `simplex 2 ×ˢ simplex 2`. -/
theorem braessPreState_mem_prod : braessPreState ∈ simplex 2 ×ˢ simplex 2 := by
  refine ⟨mem_simplex_two_iff.mpr ?_, mem_simplex_two_iff.mpr ?_⟩ <;>
    (simp [braessPreState]; norm_num)

/-- Both `hat` route travel times at `braessPreState` equal `ENNReal.ofReal 65`. -/
theorem braessPreNet_hatTravelTime_preState (i : Fin 2) :
    braessPreNet.hatTravelTime braessPreCosts braessPreState i = ENNReal.ofReal 65 := by
  fin_cases i
  · change braessPreNet.hatTravelTime braessPreCosts braessPreState 0 = _
    rw [braessPreNet_hatTravelTime_zero braessPreState_mem_prod]; simp [braessPreState]; norm_num
  · change braessPreNet.hatTravelTime braessPreCosts braessPreState 1 = _
    rw [braessPreNet_hatTravelTime_one braessPreState_mem_prod]; simp [braessPreState]; norm_num

/-- Both `check` route travel times at `braessPreState` equal `ENNReal.ofReal 44`. -/
theorem braessPreNet_checkTravelTime_preState (j : Fin 2) :
    braessPreNet.checkTravelTime braessPreCosts braessPreState j = ENNReal.ofReal 44 := by
  fin_cases j
  · change braessPreNet.checkTravelTime braessPreCosts braessPreState 0 = _
    rw [braessPreNet_checkTravelTime_zero braessPreState_mem_prod]; simp [braessPreState]; norm_num
  · change braessPreNet.checkTravelTime braessPreCosts braessPreState 1 = _
    rw [braessPreNet_checkTravelTime_one braessPreState_mem_prod]; simp [braessPreState]; norm_num

/-- Mean `hat` travel time at `braessPreState` equals `ENNReal.ofReal 65`. -/
theorem braessPreNet_hatMeanTravelTime_preState :
    braessPreNet.hatMeanTravelTime braessPreCosts braessPreState = ENNReal.ofReal 65 :=
  braessPreNet.hatMeanTravelTime_eq_of_forall_eq braessPreCosts braessPreState_mem_prod.1
    fun i _ ↦ braessPreNet_hatTravelTime_preState i

/-- Mean `check` travel time at `braessPreState` equals `ENNReal.ofReal 44`. -/
theorem braessPreNet_checkMeanTravelTime_preState :
    braessPreNet.checkMeanTravelTime braessPreCosts braessPreState = ENNReal.ofReal 44 :=
  braessPreNet.checkMeanTravelTime_eq_of_forall_eq braessPreCosts braessPreState_mem_prod.2
    fun j _ ↦ braessPreNet_checkTravelTime_preState j

/-- `braessPreState` is the unique Nash equilibrium of `braessPreNet` under `braessPreCosts`. -/
theorem isNashEquilibrium_braessPreCosts_iff {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    braessPreNet.IsNashEquilibrium braessPreCosts θ ↔ θ = braessPreState := by
  have hNash : braessPreNet.IsNashEquilibrium braessPreCosts braessPreState :=
    (isNashEquilibrium_of_levels braessPreNet braessPreCosts
      braessPreState_mem_prod.1 braessPreState_mem_prod.2
      (fun i _ ↦ braessPreNet_hatTravelTime_preState i)
      (fun i ↦ (braessPreNet_hatTravelTime_preState i).ge)
      (fun j _ ↦ braessPreNet_checkTravelTime_preState j)
      (fun j ↦ (braessPreNet_checkTravelTime_preState j).ge)).1
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ hNash⟩
  let f : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun ψ ↦ ![45 + 40 * ψ.1 0, 45 + 40 * ψ.1 1]
  let g : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun ψ ↦ ![30 + 20 * ψ.2 0 + 8 * ψ.1 0, 30 + 20 * ψ.2 1 + 8 * ψ.1 1]
  have hf : ∀ {ψ}, ψ ∈ simplex 2 ×ˢ simplex 2 →
      ∀ i, 0 ≤ f ψ i ∧ braessPreNet.hatTravelTime braessPreCosts ψ i = ENNReal.ofReal (f ψ i) := by
    intro ψ hψ i
    obtain ⟨h0, h1, _⟩ := mem_simplex_two_iff.mp hψ.1
    fin_cases i
    · exact ⟨by simp [f]; linarith, braessPreNet_hatTravelTime_zero hψ⟩
    · exact ⟨by simp [f]; linarith, braessPreNet_hatTravelTime_one hψ⟩
  have hg : ∀ {ψ}, ψ ∈ simplex 2 ×ˢ simplex 2 →
      ∀ j, 0 ≤ g ψ j ∧
        braessPreNet.checkTravelTime braessPreCosts ψ j = ENNReal.ofReal (g ψ j) := by
    intro ψ hψ j
    obtain ⟨h0, h1, _⟩ := mem_simplex_two_iff.mp hψ.1
    obtain ⟨c0, c1, _⟩ := mem_simplex_two_iff.mp hψ.2
    fin_cases j
    · exact ⟨by simp [g]; linarith, braessPreNet_checkTravelTime_zero hψ⟩
    · exact ⟨by simp [g]; linarith, braessPreNet_checkTravelTime_one hψ⟩
  have hhat := hat_nash_diff_nonpos hθ hNash f
    (hf hθ.isEquilibriumState.mem_prod) (hf braessPreState_mem_prod)
  have hcheck := check_nash_diff_nonpos hθ hNash g
    (hg hθ.isEquilibriumState.mem_prod) (hg braessPreState_mem_prod)
  rw [Fin.sum_univ_two] at hhat hcheck
  simp only [f, g, cons_val_zero, cons_val_one] at hhat hcheck
  have hh0 : θ.1 0 = braessPreState.1 0 := by
    nlinarith [sq_nonneg (θ.1 0 - braessPreState.1 0), sq_nonneg (θ.1 1 - braessPreState.1 1)]
  have hh1 : θ.1 1 = braessPreState.1 1 := by
    nlinarith [sq_nonneg (θ.1 0 - braessPreState.1 0), sq_nonneg (θ.1 1 - braessPreState.1 1)]
  rw [hh0, hh1] at hcheck
  have hc0 : θ.2 0 = braessPreState.2 0 := by
    nlinarith [sq_nonneg (θ.2 0 - braessPreState.2 0), sq_nonneg (θ.2 1 - braessPreState.2 1)]
  have hc1 : θ.2 1 = braessPreState.2 1 := by
    nlinarith [sq_nonneg (θ.2 0 - braessPreState.2 0), sq_nonneg (θ.2 1 - braessPreState.2 1)]
  exact eq_of_coords_two_two hh0 hh1 hc0 hc1

/-- Five-road diamond network obtained from `braessPreNet` by adding shortcut road `4` (`1 → 2`)
and zig-zag route `[1, 4, 3]` for both populations. -/
def braessPostNet : TrafficNetwork 4 5 3 3 where
  src := ![0, 0, 1, 2, 1]
  dst := ![2, 1, 3, 3, 2]
  hatOrigin := 0
  hatDest := 3
  checkOrigin := 0
  checkDest := 3
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes := ![
    { roads := [1, 2], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [0, 3], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [1, 4, 3], nonempty := by decide, chain := by decide, nodup := by decide }]
  checkRoutes := ![
    { roads := [1, 2], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [0, 3], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [1, 4, 3], nonempty := by decide, chain := by decide, nodup := by decide }]
  hatRoutes_origin := by decide
  hatRoutes_dest := by decide
  checkRoutes_origin := by decide
  checkRoutes_dest := by decide

/-- Definitional unfolding of `braessPostNet`. -/
theorem braessPostNet_def : braessPostNet =
    { src := ![0, 0, 1, 2, 1], dst := ![2, 1, 3, 3, 2], hatOrigin := 0, hatDest := 3,
      checkOrigin := 0, checkDest := 3, nHat_pos := by decide, nCheck_pos := by decide,
      hatRoutes := ![
        { roads := [1, 2], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [0, 3], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [1, 4, 3], nonempty := by decide, chain := by decide, nodup := by decide }],
      checkRoutes := ![
        { roads := [1, 2], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [0, 3], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [1, 4, 3], nonempty := by decide, chain := by decide, nodup := by decide }],
      hatRoutes_origin := by decide, hatRoutes_dest := by decide,
      checkRoutes_origin := by decide, checkRoutes_dest := by decide } := by rfl

private lemma braessPostNet_routes :
    (braessPostNet.hatRoutes 0).roads = [1, 2] ∧
      (braessPostNet.hatRoutes 1).roads = [0, 3] ∧
      (braessPostNet.hatRoutes 2).roads = [1, 4, 3] ∧
      (braessPostNet.checkRoutes 0).roads = [1, 2] ∧
      (braessPostNet.checkRoutes 1).roads = [0, 3] ∧
      (braessPostNet.checkRoutes 2).roads = [1, 4, 3] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Independent-route condition `(IR)` holds for `braessPostNet` (with private roads `2`, `0`,
and `4`). -/
theorem conditionIR_braessPostNet : braessPostNet.ConditionIR := by
  obtain ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩ := braessPostNet_routes
  rw [braessPostNet.conditionIR_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨2, by simp [hr0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨0, by simp [hr1], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨4, by simp [hr2], fun k hk ↦ by fin_cases k <;> simp_all⟩
  · fin_cases j
    · exact ⟨2, by simp [hc0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨0, by simp [hc1], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨4, by simp [hc2], fun k hk ↦ by fin_cases k <;> simp_all⟩

/-- Road travel-time pair on `braessPostNet`, extending `braessPreCosts` with zero travel time on
the added shortcut road `4` for both populations. -/
noncomputable def braessPostCosts : RoadCostPair 5 where
  hat := ![fun _ ↦ ENNReal.ofReal 45, fun p ↦ ENNReal.ofReal (40 * p.1),
    fun _ ↦ ENNReal.ofReal 45, fun p ↦ ENNReal.ofReal (40 * p.1), fun _ ↦ 0]
  check := ![fun _ ↦ ENNReal.ofReal 30, fun p ↦ ENNReal.ofReal (20 * p.2 + 8 * p.1),
    fun _ ↦ ENNReal.ofReal 30, fun p ↦ ENNReal.ofReal (20 * p.2 + 8 * p.1), fun _ ↦ 0]

/-- Definitional unfolding of `braessPostCosts`. -/
theorem braessPostCosts_def : braessPostCosts =
    { hat := ![fun _ ↦ ENNReal.ofReal 45, fun p ↦ ENNReal.ofReal (40 * p.1),
        fun _ ↦ ENNReal.ofReal 45, fun p ↦ ENNReal.ofReal (40 * p.1), fun _ ↦ 0],
      check := ![fun _ ↦ ENNReal.ofReal 30, fun p ↦ ENNReal.ofReal (20 * p.2 + 8 * p.1),
        fun _ ↦ ENNReal.ofReal 30, fun p ↦ ENNReal.ofReal (20 * p.2 + 8 * p.1),
        fun _ ↦ 0] } := by rfl

private lemma braessPostCosts_c1_c2 (h : Fin 5) :
    (IsC1RoadCost (braessPostCosts.hat h) ∧ IsC2RoadCost (braessPostCosts.hat h)) ∧
      (IsC1RoadCost (braessPostCosts.check h) ∧ IsC2RoadCost (braessPostCosts.check h)) := by
  fin_cases h
  · exact ⟨isC1AndC2_const_ofReal (by norm_num), isC1AndC2_const_ofReal (by norm_num)⟩
  · exact ⟨isC1AndC2_of_eqOn_affine (c := 0) (a := 40) (b := 0) le_rfl (by norm_num) le_rfl
      fun p _ ↦ by change ENNReal.ofReal (40 * p.1) = _; ring_nf,
      isC1AndC2_of_eqOn_affine (c := 0) (a := 8) (b := 20) le_rfl (by norm_num) (by norm_num)
      fun p _ ↦ by change ENNReal.ofReal (20 * p.2 + 8 * p.1) = _; ring_nf⟩
  · exact ⟨isC1AndC2_const_ofReal (by norm_num), isC1AndC2_const_ofReal (by norm_num)⟩
  · exact ⟨isC1AndC2_of_eqOn_affine (c := 0) (a := 40) (b := 0) le_rfl (by norm_num) le_rfl
      fun p _ ↦ by change ENNReal.ofReal (40 * p.1) = _; ring_nf,
      isC1AndC2_of_eqOn_affine (c := 0) (a := 8) (b := 20) le_rfl (by norm_num) (by norm_num)
      fun p _ ↦ by change ENNReal.ofReal (20 * p.2 + 8 * p.1) = _; ring_nf⟩
  · exact ⟨isC1AndC2_const_zero, isC1AndC2_const_zero⟩

/-- Every road cost in `braessPostCosts` belongs to class `\mathcal{C}` (`IsRoadCostPair`). -/
theorem isRoadCostPair_braessPostCosts : IsRoadCostPair braessPostCosts :=
  (isRoadCostPair_iff braessPostCosts).mpr fun h ↦
    ⟨(braessPostCosts_c1_c2 h).1.1.isRoadCost, (braessPostCosts_c1_c2 h).2.1.isRoadCost⟩

/-- `braessPostCosts` satisfies smooth regularity condition `(C1)`. -/
theorem isC1RoadCostPair_braessPostCosts : IsC1RoadCostPair braessPostCosts :=
  (isC1RoadCostPair_iff braessPostCosts).mpr fun h ↦
    ⟨(braessPostCosts_c1_c2 h).1.1, (braessPostCosts_c1_c2 h).2.1⟩

/-- `braessPostCosts` satisfies convexity condition `(C2)`. -/
theorem isC2RoadCostPair_braessPostCosts : IsC2RoadCostPair braessPostCosts :=
  (isC2RoadCostPair_iff braessPostCosts).mpr fun h ↦
    ⟨(braessPostCosts_c1_c2 h).1.2, (braessPostCosts_c1_c2 h).2.2⟩

private lemma braessPostNet_loads (θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (braessPostNet.hatIncidence *ᵥ θ.1) 1 = θ.1 0 + θ.1 2 ∧
      (braessPostNet.hatIncidence *ᵥ θ.1) 3 = θ.1 1 + θ.1 2 ∧
      (braessPostNet.checkIncidence *ᵥ θ.2) 1 = θ.2 0 + θ.2 2 ∧
      (braessPostNet.checkIncidence *ᵥ θ.2) 3 = θ.2 1 + θ.2 2 := by
  obtain ⟨hr0, hr1, hr2, hc0, hc1, hc2⟩ := braessPostNet_routes
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [TrafficNetwork.hatIncidence_mulVec_apply, TrafficNetwork.checkIncidence_mulVec_apply,
      Fin.sum_univ_three, hr0, hr1, hr2, hc0, hc1, hc2]

/-- First `hat` route travel time on `braessPostNet` for `θ ∈ simplex 3 ×ˢ simplex 3`. -/
theorem braessPostNet_hatTravelTime_zero {θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 3) :
    braessPostNet.hatTravelTime braessPostCosts θ 0 =
      ENNReal.ofReal (45 + 40 * (θ.1 0 + θ.1 2)) := by
  obtain ⟨h0, _, h2, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨hr0, _, _, _, _, _⟩ := braessPostNet_routes
  obtain ⟨lh1, _, _, _⟩ := braessPostNet_loads θ
  rw [braessPostNet.hatTravelTime_eq_sum_toFinset, hr0]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal (40 * (braessPostNet.hatIncidence *ᵥ θ.1) 1) + ENNReal.ofReal 45 = _
  rw [lh1, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  ring_nf

/-- Second `hat` route travel time on `braessPostNet` for `θ ∈ simplex 3 ×ˢ simplex 3`. -/
theorem braessPostNet_hatTravelTime_one {θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 3) :
    braessPostNet.hatTravelTime braessPostCosts θ 1 =
      ENNReal.ofReal (45 + 40 * (θ.1 1 + θ.1 2)) := by
  obtain ⟨_, h1, h2, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨_, hr1, _, _, _, _⟩ := braessPostNet_routes
  obtain ⟨_, lh3, _, _⟩ := braessPostNet_loads θ
  rw [braessPostNet.hatTravelTime_eq_sum_toFinset, hr1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal 45 + ENNReal.ofReal (40 * (braessPostNet.hatIncidence *ᵥ θ.1) 3) = _
  rw [lh3, ← ENNReal.ofReal_add (by norm_num) (by linarith)]

/-- Third `hat` route travel time on `braessPostNet` for `θ ∈ simplex 3 ×ˢ simplex 3`. -/
theorem braessPostNet_hatTravelTime_two {θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 3) :
    braessPostNet.hatTravelTime braessPostCosts θ 2 =
      ENNReal.ofReal (40 * (θ.1 0 + θ.1 2) + 40 * (θ.1 1 + θ.1 2)) := by
  obtain ⟨h0, h1, h2, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨_, _, hr2, _, _, _⟩ := braessPostNet_routes
  obtain ⟨lh1, lh3, _, _⟩ := braessPostNet_loads θ
  rw [braessPostNet.hatTravelTime_eq_sum_toFinset, hr2]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal (40 * (braessPostNet.hatIncidence *ᵥ θ.1) 1) +
      (0 + ENNReal.ofReal (40 * (braessPostNet.hatIncidence *ᵥ θ.1) 3)) = _
  rw [zero_add, lh1, lh3, ← ENNReal.ofReal_add (by linarith) (by linarith)]

/-- First `check` route travel time on `braessPostNet` for `θ ∈ simplex 3 ×ˢ simplex 3`. -/
theorem braessPostNet_checkTravelTime_zero {θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 3) :
    braessPostNet.checkTravelTime braessPostCosts θ 0 =
      ENNReal.ofReal (30 + 20 * (θ.2 0 + θ.2 2) + 8 * (θ.1 0 + θ.1 2)) := by
  obtain ⟨h0, _, h2, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨c0, _, c2, _⟩ := mem_simplex_three_iff.mp hθ.2
  obtain ⟨_, _, _, hc0, _, _⟩ := braessPostNet_routes
  obtain ⟨lh1, _, lc1, _⟩ := braessPostNet_loads θ
  rw [braessPostNet.checkTravelTime_eq_sum_toFinset, hc0]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal (20 * (braessPostNet.checkIncidence *ᵥ θ.2) 1 +
      8 * (braessPostNet.hatIncidence *ᵥ θ.1) 1) + ENNReal.ofReal 30 = _
  rw [lc1, lh1, ← ENNReal.ofReal_add (by linarith) (by norm_num)]
  ring_nf

/-- Second `check` route travel time on `braessPostNet` for `θ ∈ simplex 3 ×ˢ simplex 3`. -/
theorem braessPostNet_checkTravelTime_one {θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 3) :
    braessPostNet.checkTravelTime braessPostCosts θ 1 =
      ENNReal.ofReal (30 + 20 * (θ.2 1 + θ.2 2) + 8 * (θ.1 1 + θ.1 2)) := by
  obtain ⟨_, h1, h2, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨_, c1, c2, _⟩ := mem_simplex_three_iff.mp hθ.2
  obtain ⟨_, _, _, _, hc1, _⟩ := braessPostNet_routes
  obtain ⟨_, lh3, _, lc3⟩ := braessPostNet_loads θ
  rw [braessPostNet.checkTravelTime_eq_sum_toFinset, hc1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal 30 + ENNReal.ofReal (20 * (braessPostNet.checkIncidence *ᵥ θ.2) 3 +
      8 * (braessPostNet.hatIncidence *ᵥ θ.1) 3) = _
  rw [lc3, lh3, ← ENNReal.ofReal_add (by norm_num) (by linarith)]
  ring_nf

/-- Third `check` route travel time on `braessPostNet` for `θ ∈ simplex 3 ×ˢ simplex 3`. -/
theorem braessPostNet_checkTravelTime_two {θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 3) :
    braessPostNet.checkTravelTime braessPostCosts θ 2 =
      ENNReal.ofReal (20 * (θ.2 0 + θ.2 2) + 8 * (θ.1 0 + θ.1 2) +
        20 * (θ.2 1 + θ.2 2) + 8 * (θ.1 1 + θ.1 2)) := by
  obtain ⟨h0, h1, h2, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨c0, c1, c2, _⟩ := mem_simplex_three_iff.mp hθ.2
  obtain ⟨_, _, _, _, _, hc2⟩ := braessPostNet_routes
  obtain ⟨lh1, lh3, lc1, lc3⟩ := braessPostNet_loads θ
  rw [braessPostNet.checkTravelTime_eq_sum_toFinset, hc2]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal (20 * (braessPostNet.checkIncidence *ᵥ θ.2) 1 +
      8 * (braessPostNet.hatIncidence *ᵥ θ.1) 1) +
    (0 + ENNReal.ofReal (20 * (braessPostNet.checkIncidence *ᵥ θ.2) 3 +
      8 * (braessPostNet.hatIncidence *ᵥ θ.1) 3)) = _
  rw [zero_add, lc1, lh1, lc3, lh3, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf

/-- All-shortcut equilibrium profile `((0, 0, 1), (0, 0, 1))` on `braessPostNet`. -/
def braessPostState : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![0, 0, 1], ![0, 0, 1])

/-- Definitional unfolding of `braessPostState`. -/
theorem braessPostState_def : braessPostState = (![0, 0, 1], ![0, 0, 1]) := by rfl

/-- `braessPostState` belongs to `simplex 3 ×ˢ simplex 3`. -/
theorem braessPostState_mem_prod : braessPostState ∈ simplex 3 ×ˢ simplex 3 := by
  refine ⟨mem_simplex_three_iff.mpr ?_, mem_simplex_three_iff.mpr ?_⟩ <;> simp [braessPostState]

/-- First `hat` route travel time at `braessPostState` equals `ENNReal.ofReal 85`. -/
theorem braessPostNet_hatTravelTime_postState_zero :
    braessPostNet.hatTravelTime braessPostCosts braessPostState 0 = ENNReal.ofReal 85 := by
  rw [braessPostNet_hatTravelTime_zero braessPostState_mem_prod]; simp [braessPostState]; norm_num

/-- Second `hat` route travel time at `braessPostState` equals `ENNReal.ofReal 85`. -/
theorem braessPostNet_hatTravelTime_postState_one :
    braessPostNet.hatTravelTime braessPostCosts braessPostState 1 = ENNReal.ofReal 85 := by
  rw [braessPostNet_hatTravelTime_one braessPostState_mem_prod]; simp [braessPostState]; norm_num

/-- Third `hat` route travel time at `braessPostState` equals `ENNReal.ofReal 80`. -/
theorem braessPostNet_hatTravelTime_postState_two :
    braessPostNet.hatTravelTime braessPostCosts braessPostState 2 = ENNReal.ofReal 80 := by
  rw [braessPostNet_hatTravelTime_two braessPostState_mem_prod]; simp [braessPostState]; norm_num

/-- First `hat` route travel time at `braessPostState` does not equal `ENNReal.ofReal 95`
(since `45 + 40 = 85`). -/
theorem braessPostNet_hatTravelTime_postState_zero_ne_95 :
    braessPostNet.hatTravelTime braessPostCosts braessPostState 0 ≠ ENNReal.ofReal 95 := by
  rw [braessPostNet_hatTravelTime_postState_zero]
  intro h
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
  norm_num at hreal

/-- Second `hat` route travel time at `braessPostState` does not equal `ENNReal.ofReal 95`. -/
theorem braessPostNet_hatTravelTime_postState_one_ne_95 :
    braessPostNet.hatTravelTime braessPostCosts braessPostState 1 ≠ ENNReal.ofReal 95 := by
  rw [braessPostNet_hatTravelTime_postState_one]
  intro h
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
  norm_num at hreal

/-- First `check` route travel time at `braessPostState` equals `ENNReal.ofReal 58`. -/
theorem braessPostNet_checkTravelTime_postState_zero :
    braessPostNet.checkTravelTime braessPostCosts braessPostState 0 = ENNReal.ofReal 58 := by
  rw [braessPostNet_checkTravelTime_zero braessPostState_mem_prod]
  simp [braessPostState]; norm_num

/-- Second `check` route travel time at `braessPostState` equals `ENNReal.ofReal 58`. -/
theorem braessPostNet_checkTravelTime_postState_one :
    braessPostNet.checkTravelTime braessPostCosts braessPostState 1 = ENNReal.ofReal 58 := by
  rw [braessPostNet_checkTravelTime_one braessPostState_mem_prod]
  simp [braessPostState]; norm_num

/-- Third `check` route travel time at `braessPostState` equals `ENNReal.ofReal 56`. -/
theorem braessPostNet_checkTravelTime_postState_two :
    braessPostNet.checkTravelTime braessPostCosts braessPostState 2 = ENNReal.ofReal 56 := by
  rw [braessPostNet_checkTravelTime_two braessPostState_mem_prod]
  simp [braessPostState]; norm_num

/-- All three `check` route travel times `(58, 58, 56)` at `braessPostState`. -/
theorem braessPostNet_checkTravelTime_postState :
    braessPostNet.checkTravelTime braessPostCosts braessPostState 0 = ENNReal.ofReal 58 ∧
      braessPostNet.checkTravelTime braessPostCosts braessPostState 1 = ENNReal.ofReal 58 ∧
      braessPostNet.checkTravelTime braessPostCosts braessPostState 2 = ENNReal.ofReal 56 :=
  ⟨braessPostNet_checkTravelTime_postState_zero,
    braessPostNet_checkTravelTime_postState_one,
    braessPostNet_checkTravelTime_postState_two⟩

/-- Mean `hat` travel time at `braessPostState` equals `ENNReal.ofReal 80`. -/
theorem braessPostNet_hatMeanTravelTime_postState :
    braessPostNet.hatMeanTravelTime braessPostCosts braessPostState = ENNReal.ofReal 80 := by
  refine braessPostNet.hatMeanTravelTime_eq_of_forall_eq braessPostCosts
    braessPostState_mem_prod.1 fun i hi ↦ ?_
  fin_cases i
  · exfalso; exact hi (by simp [braessPostState])
  · exfalso; exact hi (by simp [braessPostState])
  · exact braessPostNet_hatTravelTime_postState_two

/-- Mean `check` travel time at `braessPostState` equals `ENNReal.ofReal 56`. -/
theorem braessPostNet_checkMeanTravelTime_postState :
    braessPostNet.checkMeanTravelTime braessPostCosts braessPostState = ENNReal.ofReal 56 := by
  refine braessPostNet.checkMeanTravelTime_eq_of_forall_eq braessPostCosts
    braessPostState_mem_prod.2 fun j hj ↦ ?_
  fin_cases j
  · exfalso; exact hj (by simp [braessPostState])
  · exfalso; exact hj (by simp [braessPostState])
  · exact braessPostNet_checkTravelTime_postState_two

/-- `braessPostState` is the unique Nash equilibrium of `braessPostNet` under `braessPostCosts`
(route `2` strictly dominates routes `0` and `1` across `simplex 3 ×ˢ simplex 3` for both
populations). -/
theorem isNashEquilibrium_braessPostCosts_iff {θ : (Fin 3 → ℝ) × (Fin 3 → ℝ)} :
    braessPostNet.IsNashEquilibrium braessPostCosts θ ↔ θ = braessPostState := by
  have hNash : braessPostNet.IsNashEquilibrium braessPostCosts braessPostState := by
    refine (isNashEquilibrium_of_levels braessPostNet braessPostCosts
      braessPostState_mem_prod.1 braessPostState_mem_prod.2
      (cHat := ENNReal.ofReal 80) (cCheck := ENNReal.ofReal 56) ?_ ?_ ?_ ?_).1
    · intro i hi; fin_cases i
      · exfalso; exact hi (by simp [braessPostState])
      · exfalso; exact hi (by simp [braessPostState])
      · exact braessPostNet_hatTravelTime_postState_two
    · intro i; fin_cases i
      · change ENNReal.ofReal 80 ≤ braessPostNet.hatTravelTime braessPostCosts braessPostState 0
        rw [braessPostNet_hatTravelTime_postState_zero]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · change ENNReal.ofReal 80 ≤ braessPostNet.hatTravelTime braessPostCosts braessPostState 1
        rw [braessPostNet_hatTravelTime_postState_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · exact braessPostNet_hatTravelTime_postState_two.ge
    · intro j hj; fin_cases j
      · exfalso; exact hj (by simp [braessPostState])
      · exfalso; exact hj (by simp [braessPostState])
      · exact braessPostNet_checkTravelTime_postState_two
    · intro j; fin_cases j
      · change ENNReal.ofReal 56 ≤ braessPostNet.checkTravelTime braessPostCosts braessPostState 0
        rw [braessPostNet_checkTravelTime_postState_zero]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · change ENNReal.ofReal 56 ≤ braessPostNet.checkTravelTime braessPostCosts braessPostState 1
        rw [braessPostNet_checkTravelTime_postState_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · exact braessPostNet_checkTravelTime_postState_two.ge
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ hNash⟩
  have hmem := hθ.isEquilibriumState.mem_prod
  obtain ⟨h0, h1, h2, hs1⟩ := mem_simplex_three_iff.mp hmem.1
  obtain ⟨c0, c1, c2, hs2⟩ := mem_simplex_three_iff.mp hmem.2
  have hh2_lt_0 : braessPostNet.hatTravelTime braessPostCosts θ 2 <
      braessPostNet.hatTravelTime braessPostCosts θ 0 := by
    rw [braessPostNet_hatTravelTime_two hmem, braessPostNet_hatTravelTime_zero hmem]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  have hh2_lt_1 : braessPostNet.hatTravelTime braessPostCosts θ 2 <
      braessPostNet.hatTravelTime braessPostCosts θ 1 := by
    rw [braessPostNet_hatTravelTime_two hmem, braessPostNet_hatTravelTime_one hmem]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  have hc2_lt_0 : braessPostNet.checkTravelTime braessPostCosts θ 2 <
      braessPostNet.checkTravelTime braessPostCosts θ 0 := by
    rw [braessPostNet_checkTravelTime_two hmem, braessPostNet_checkTravelTime_zero hmem]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  have hc2_lt_1 : braessPostNet.checkTravelTime braessPostCosts θ 2 <
      braessPostNet.checkTravelTime braessPostCosts θ 1 := by
    rw [braessPostNet_checkTravelTime_two hmem, braessPostNet_checkTravelTime_one hmem]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  have hh0_eq : θ.1 0 = 0 := by_contra fun hne ↦ not_lt_of_ge (hθ.hatMeanTravelTime_le 2)
    (hh2_lt_0.trans_eq (hθ.isEquilibriumState.hatTravelTime_eq_hatMeanTravelTime hne))
  have hh1_eq : θ.1 1 = 0 := by_contra fun hne ↦ not_lt_of_ge (hθ.hatMeanTravelTime_le 2)
    (hh2_lt_1.trans_eq (hθ.isEquilibriumState.hatTravelTime_eq_hatMeanTravelTime hne))
  have hc0_eq : θ.2 0 = 0 := by_contra fun hne ↦ not_lt_of_ge (hθ.checkMeanTravelTime_le 2)
    (hc2_lt_0.trans_eq (hθ.isEquilibriumState.checkTravelTime_eq_checkMeanTravelTime hne))
  have hc1_eq : θ.2 1 = 0 := by_contra fun hne ↦ not_lt_of_ge (hθ.checkMeanTravelTime_le 2)
    (hc2_lt_1.trans_eq (hθ.isEquilibriumState.checkTravelTime_eq_checkMeanTravelTime hne))
  exact eq_of_coords_three_three hh0_eq hh1_eq (by simp [braessPostState]; linarith)
    hc0_eq hc1_eq (by simp [braessPostState]; linarith)

/-- Same-network Braess paradox for `hat` trucks: adding zero-cost road `4` strictly increases the
equilibrium mean travel time from `65` to `80`. -/
theorem braessPreNet_hatMeanTravelTime_lt_post :
    braessPreNet.hatMeanTravelTime braessPreCosts braessPreState <
      braessPostNet.hatMeanTravelTime braessPostCosts braessPostState := by
  rw [braessPreNet_hatMeanTravelTime_preState, braessPostNet_hatMeanTravelTime_postState]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

/-- Same-network Braess paradox for `check` cars: adding zero-cost road `4` strictly increases the
equilibrium mean travel time from `44` to `56`. -/
theorem braessPreNet_checkMeanTravelTime_lt_post :
    braessPreNet.checkMeanTravelTime braessPreCosts braessPreState <
      braessPostNet.checkMeanTravelTime braessPostCosts braessPostState := by
  rw [braessPreNet_checkMeanTravelTime_preState, braessPostNet_checkMeanTravelTime_postState]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

end SameNetworkBraess

end Papers.arxiv_2411_12416
