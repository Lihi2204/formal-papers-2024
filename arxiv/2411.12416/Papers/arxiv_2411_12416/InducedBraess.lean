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
# Cross-Population Induced Braess Paradox

Formalizes the cross-population induced Braess paradox on a two-origin, shared-destination network
from Section 3.3.2 of Colombo, Giuzzi, and Marcellini
(`ColomboGiuzziMarcellini_revised.tex`, `arXiv:2411.12416v1`,
`\S 3.3.2`; the same-network Braess paradox of `\S 3.3.1` is
formalized in `Papers.arxiv_2411_12416.BraessParadox`) under standard Lean axioms:

1. Pre-addition five-road network (`inducedPreNet`, `inducedPreCosts`), establishing Condition
   `(IR)`, Conditions `(C1)` and `(C2)`, route travel-time formulas, refutation of the printed
   profile `inducedPrintedState = ((0, 1), (5 / 6, 1 / 6))`
   (`not_isEquilibriumState_inducedPrintedState`, `not_isNashEquilibrium_inducedPrintedState`), and
   uniqueness of the interior Nash equilibrium `inducedPreState = ((3 / 13, 10 / 13),
   (6 / 13, 7 / 13))` with equilibrium mean travel times `4` and `35 / 13`
   (`isNashEquilibrium_inducedPreCosts_iff`).
2. Post-addition six-road network (`inducedPostNet`, `inducedPostCosts`) introducing a cross-origin
   shortcut road for the `hat` population, establishing Condition `(IR)`, Conditions `(C1)` and
   `(C2)`, uniqueness of the interior Nash equilibrium
   `inducedPostState = ((1 / 15, 2 / 3, 4 / 15), (2 / 3, 1 / 3))` with equilibrium mean travel
   times `4` and `3` (`isNashEquilibrium_inducedPostCosts_iff`), equality of the `hat` mean travel
   time (`4 = 4`, `inducedPreNet_hatMeanTravelTime_eq_post`), and strict degradation of the `check`
   population's equilibrium mean travel time (`35 / 13 < 3`,
   `inducedPreNet_checkMeanTravelTime_lt_post`).

## Main declarations

- `Papers.arxiv_2411_12416.inducedPreNet`, `Papers.arxiv_2411_12416.conditionIR_inducedPreNet`,
  `Papers.arxiv_2411_12416.inducedPreCosts`,
  `Papers.arxiv_2411_12416.isRoadCostPair_inducedPreCosts`,
  `Papers.arxiv_2411_12416.isC1RoadCostPair_inducedPreCosts`,
  `Papers.arxiv_2411_12416.isC2RoadCostPair_inducedPreCosts`,
  `Papers.arxiv_2411_12416.inducedPrintedState`,
  `Papers.arxiv_2411_12416.not_isEquilibriumState_inducedPrintedState`,
  `Papers.arxiv_2411_12416.not_isNashEquilibrium_inducedPrintedState`,
  `Papers.arxiv_2411_12416.inducedPreState`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_inducedPreCosts_iff`.
- `Papers.arxiv_2411_12416.inducedPostNet`,
  `Papers.arxiv_2411_12416.conditionIR_inducedPostNet`,
  `Papers.arxiv_2411_12416.inducedPostCosts`,
  `Papers.arxiv_2411_12416.isRoadCostPair_inducedPostCosts`,
  `Papers.arxiv_2411_12416.isC1RoadCostPair_inducedPostCosts`,
  `Papers.arxiv_2411_12416.isC2RoadCostPair_inducedPostCosts`,
  `Papers.arxiv_2411_12416.inducedPostState`,
  `Papers.arxiv_2411_12416.isNashEquilibrium_inducedPostCosts_iff`,
  `Papers.arxiv_2411_12416.inducedPreNet_checkMeanTravelTime_lt_post`,
  `Papers.arxiv_2411_12416.inducedPreNet_hatMeanTravelTime_eq_post`.

## Source correspondence

`ColomboGiuzziMarcellini_revised.tex` (`arXiv:2411.12416v1`):
`\S 3.3.2` (`\label{subsec:braess-parad-induc}`, `\eqref{eq:49}`, `\eqref{eq:19}`, `\eqref{eq:46}`,
`\eqref{eq:3}`, lines 1457–1760).

## Formalization Notes

In `\S 3.3.2` (`\label{subsec:braess-parad-induc}`, lines 1571–1603 and 1754–1759 of
`arXiv:2411.12416v1`), equation `\eqref{eq:19}` reports `\theta^* = ((0, 1), (5/6, 1/6))` with
`\widehat T_2(\theta^*) = 19/6` and `\widecheck T_1(\theta^*) = 5/6` for `\eqref{eq:49}`, whereas
lines 1550–1567 evaluate to `\widehat T_1 = 4`, `\widehat T_2 = 29/6`, `\widecheck T_1 = 11/3`, and
`\widecheck T_2 = 5/6`, so `((0, 1), (5/6, 1/6))` is not an equilibrium state
(`not_isEquilibriumState_inducedPrintedState`). The unique Nash equilibrium of `\eqref{eq:49}` is
`inducedPreState = ((3/13, 10/13), (6/13, 7/13))` with mean travel times `4` and `35/13`
(`isNashEquilibrium_inducedPreCosts_iff`); at the unique post-addition Nash equilibrium
`inducedPostState = ((1/15, 2/3, 4/15), (2/3, 1/3))` of `\eqref{eq:3}`, `\widehat T_M = 4` is
unchanged (`inducedPreNet_hatMeanTravelTime_eq_post`) while `\widecheck T_M` strictly worsens from
`35/13` to `3` (`inducedPreNet_checkMeanTravelTime_lt_post`). (Line 1609 also writes
`\widehat\tau_6` where lines 1668–1688 introduce `\widehat\tau_6` and update `\widehat\tau_4` and
`\widecheck\tau_4`.)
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

private lemma eq_of_coords_three_two {θ φ : (Fin 3 → ℝ) × (Fin 2 → ℝ)}
    (h0 : θ.1 0 = φ.1 0) (h1 : θ.1 1 = φ.1 1) (h2 : θ.1 2 = φ.1 2)
    (c0 : θ.2 0 = φ.2 0) (c1 : θ.2 1 = φ.2 1) :
    θ = φ := by
  refine Prod.ext (funext fun i ↦ ?_) (funext <| Fin.forall_fin_two.mpr ⟨c0, c1⟩)
  fin_cases i <;> assumption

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

/-! ### Braess Paradox Induced by a Different Population (`\S 3.3.2`) -/

section InducedBraess

/-- Five-road, two-origin, shared-destination network before adding the cross-origin road: `hat`
moves from `0` to `3` via `[0]` or `[1, 4]`, and `check` moves from `1` to `3` via `[2, 4]` or
`[3]`, sharing only central road `4`. -/
def inducedPreNet : TrafficNetwork 4 5 2 2 where
  src := ![0, 0, 1, 1, 2]
  dst := ![3, 2, 2, 3, 3]
  hatOrigin := 0
  hatDest := 3
  checkOrigin := 1
  checkDest := 3
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes := ![
    { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [1, 4], nonempty := by decide, chain := by decide, nodup := by decide }]
  checkRoutes := ![
    { roads := [2, 4], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [3], nonempty := by decide, chain := by decide, nodup := by decide }]
  hatRoutes_origin := by decide
  hatRoutes_dest := by decide
  checkRoutes_origin := by decide
  checkRoutes_dest := by decide

/-- Definitional unfolding of `inducedPreNet`. -/
theorem inducedPreNet_def : inducedPreNet =
    { src := ![0, 0, 1, 1, 2], dst := ![3, 2, 2, 3, 3], hatOrigin := 0, hatDest := 3,
      checkOrigin := 1, checkDest := 3, nHat_pos := by decide, nCheck_pos := by decide,
      hatRoutes := ![
        { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [1, 4], nonempty := by decide, chain := by decide, nodup := by decide }],
      checkRoutes := ![
        { roads := [2, 4], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [3], nonempty := by decide, chain := by decide, nodup := by decide }],
      hatRoutes_origin := by decide, hatRoutes_dest := by decide,
      checkRoutes_origin := by decide, checkRoutes_dest := by decide } := by rfl

private lemma inducedPreNet_routes :
    (inducedPreNet.hatRoutes 0).roads = [0] ∧
      (inducedPreNet.hatRoutes 1).roads = [1, 4] ∧
      (inducedPreNet.checkRoutes 0).roads = [2, 4] ∧
      (inducedPreNet.checkRoutes 1).roads = [3] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Independent-route condition `(IR)` holds for `inducedPreNet`. -/
theorem conditionIR_inducedPreNet : inducedPreNet.ConditionIR := by
  obtain ⟨hr0, hr1, hc0, hc1⟩ := inducedPreNet_routes
  rw [inducedPreNet.conditionIR_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨0, by simp [hr0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨1, by simp [hr1], fun k hk ↦ by fin_cases k <;> simp_all⟩
  · fin_cases j
    · exact ⟨2, by simp [hc0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨3, by simp [hc1], fun k hk ↦ by fin_cases k <;> simp_all⟩

/-- Road travel-time pair on `inducedPreNet`, with coupled linear congestion `1 + p.1 + p.2` on
the shared central road `4`. -/
noncomputable def inducedPreCosts : RoadCostPair 5 where
  hat := ![fun _ ↦ ENNReal.ofReal 4, fun p ↦ ENNReal.ofReal (1 + p.1), fun _ ↦ 0, fun _ ↦ 0,
    fun p ↦ ENNReal.ofReal (1 + p.1 + p.2)]
  check := ![fun _ ↦ 0, fun _ ↦ 0, fun p ↦ ENNReal.ofReal p.2, fun p ↦ ENNReal.ofReal (5 * p.2),
    fun p ↦ ENNReal.ofReal (1 + p.1 + p.2)]

/-- Definitional unfolding of `inducedPreCosts`. -/
theorem inducedPreCosts_def : inducedPreCosts =
    { hat := ![fun _ ↦ ENNReal.ofReal 4, fun p ↦ ENNReal.ofReal (1 + p.1), fun _ ↦ 0, fun _ ↦ 0,
        fun p ↦ ENNReal.ofReal (1 + p.1 + p.2)],
      check := ![fun _ ↦ 0, fun _ ↦ 0, fun p ↦ ENNReal.ofReal p.2,
        fun p ↦ ENNReal.ofReal (5 * p.2), fun p ↦ ENNReal.ofReal (1 + p.1 + p.2)] } := by rfl

private lemma inducedPreCosts_c1_c2 (h : Fin 5) :
    (IsC1RoadCost (inducedPreCosts.hat h) ∧ IsC2RoadCost (inducedPreCosts.hat h)) ∧
      (IsC1RoadCost (inducedPreCosts.check h) ∧ IsC2RoadCost (inducedPreCosts.check h)) := by
  fin_cases h
  · exact ⟨isC1AndC2_const_ofReal (by norm_num), isC1AndC2_const_zero⟩
  · exact ⟨isC1AndC2_of_eqOn_affine (c := 1) (a := 1) (b := 0) zero_le_one zero_le_one le_rfl
      fun p _ ↦ by change ENNReal.ofReal (1 + p.1) = _; ring_nf, isC1AndC2_const_zero⟩
  · exact ⟨isC1AndC2_const_zero,
      isC1AndC2_of_eqOn_affine (c := 0) (a := 0) (b := 1) le_rfl le_rfl zero_le_one
      fun p _ ↦ by change ENNReal.ofReal p.2 = _; ring_nf⟩
  · exact ⟨isC1AndC2_const_zero,
      isC1AndC2_of_eqOn_affine (c := 0) (a := 0) (b := 5) le_rfl le_rfl (by norm_num)
      fun p _ ↦ by change ENNReal.ofReal (5 * p.2) = _; ring_nf⟩
  · have h4 := isC1AndC2_of_eqOn_affine (τ := fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 + p.1 + p.2))
      (c := 1) (a := 1) (b := 1) zero_le_one zero_le_one zero_le_one
      fun p _ ↦ by ring_nf
    exact ⟨h4, h4⟩

/-- Every road cost in `inducedPreCosts` belongs to class `\mathcal{C}` (`IsRoadCostPair`). -/
theorem isRoadCostPair_inducedPreCosts : IsRoadCostPair inducedPreCosts :=
  (isRoadCostPair_iff inducedPreCosts).mpr fun h ↦
    ⟨(inducedPreCosts_c1_c2 h).1.1.isRoadCost, (inducedPreCosts_c1_c2 h).2.1.isRoadCost⟩

/-- `inducedPreCosts` satisfies smooth regularity condition `(C1)`. -/
theorem isC1RoadCostPair_inducedPreCosts : IsC1RoadCostPair inducedPreCosts :=
  (isC1RoadCostPair_iff inducedPreCosts).mpr fun h ↦
    ⟨(inducedPreCosts_c1_c2 h).1.1, (inducedPreCosts_c1_c2 h).2.1⟩

/-- `inducedPreCosts` satisfies convexity condition `(C2)`. -/
theorem isC2RoadCostPair_inducedPreCosts : IsC2RoadCostPair inducedPreCosts :=
  (isC2RoadCostPair_iff inducedPreCosts).mpr fun h ↦
    ⟨(inducedPreCosts_c1_c2 h).1.2, (inducedPreCosts_c1_c2 h).2.2⟩

private lemma inducedPreNet_loads (θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (inducedPreNet.hatIncidence *ᵥ θ.1) 1 = θ.1 1 ∧
      (inducedPreNet.hatIncidence *ᵥ θ.1) 4 = θ.1 1 ∧
      (inducedPreNet.checkIncidence *ᵥ θ.2) 2 = θ.2 0 ∧
      (inducedPreNet.checkIncidence *ᵥ θ.2) 3 = θ.2 1 ∧
      (inducedPreNet.checkIncidence *ᵥ θ.2) 4 = θ.2 0 := by
  obtain ⟨hr0, hr1, hc0, hc1⟩ := inducedPreNet_routes
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [TrafficNetwork.hatIncidence_mulVec_apply, TrafficNetwork.checkIncidence_mulVec_apply,
      Fin.sum_univ_two, hr0, hr1, hc0, hc1]

/-- First `hat` route travel time on `inducedPreNet` equals `ENNReal.ofReal 4`. -/
theorem inducedPreNet_hatTravelTime_zero (θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    inducedPreNet.hatTravelTime inducedPreCosts θ 0 = ENNReal.ofReal 4 := by
  obtain ⟨hr0, _, _, _⟩ := inducedPreNet_routes
  rw [inducedPreNet.hatTravelTime_eq_sum_toFinset, hr0]
  simp [inducedPreCosts]

/-- Second `hat` route travel time on `inducedPreNet` for `θ ∈ simplex 2 ×ˢ simplex 2`. -/
theorem inducedPreNet_hatTravelTime_one {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 2 ×ˢ simplex 2) :
    inducedPreNet.hatTravelTime inducedPreCosts θ 1 =
      ENNReal.ofReal (2 + 2 * θ.1 1 + θ.2 0) := by
  obtain ⟨_, h11, _⟩ := mem_simplex_two_iff.mp hθ.1
  obtain ⟨h20, _, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨_, hr1, _, _⟩ := inducedPreNet_routes
  obtain ⟨lh1, lh4, _, _, lc4⟩ := inducedPreNet_loads θ
  rw [inducedPreNet.hatTravelTime_eq_sum_toFinset, hr1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal (1 + (inducedPreNet.hatIncidence *ᵥ θ.1) 1) +
      ENNReal.ofReal (1 + (inducedPreNet.hatIncidence *ᵥ θ.1) 4 +
        (inducedPreNet.checkIncidence *ᵥ θ.2) 4) = _
  rw [lh1, lh4, lc4, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf

/-- First `check` route travel time on `inducedPreNet` for `θ ∈ simplex 2 ×ˢ simplex 2`. -/
theorem inducedPreNet_checkTravelTime_zero {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 2 ×ˢ simplex 2) :
    inducedPreNet.checkTravelTime inducedPreCosts θ 0 =
      ENNReal.ofReal (1 + θ.1 1 + 2 * θ.2 0) := by
  obtain ⟨_, h11, _⟩ := mem_simplex_two_iff.mp hθ.1
  obtain ⟨h20, _, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨_, _, hc0, _⟩ := inducedPreNet_routes
  obtain ⟨_, lh4, lc2, _, lc4⟩ := inducedPreNet_loads θ
  rw [inducedPreNet.checkTravelTime_eq_sum_toFinset, hc0]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal ((inducedPreNet.checkIncidence *ᵥ θ.2) 2) +
      ENNReal.ofReal (1 + (inducedPreNet.hatIncidence *ᵥ θ.1) 4 +
        (inducedPreNet.checkIncidence *ᵥ θ.2) 4) = _
  rw [lc2, lh4, lc4, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf

/-- Second `check` route travel time on `inducedPreNet` equals `ENNReal.ofReal (5 * θ.2 1)`. -/
theorem inducedPreNet_checkTravelTime_one (θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    inducedPreNet.checkTravelTime inducedPreCosts θ 1 = ENNReal.ofReal (5 * θ.2 1) := by
  obtain ⟨_, _, _, hc1⟩ := inducedPreNet_routes
  obtain ⟨_, _, _, lc3, _⟩ := inducedPreNet_loads θ
  rw [inducedPreNet.checkTravelTime_eq_sum_toFinset, hc1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]
  change ENNReal.ofReal (5 * (inducedPreNet.checkIncidence *ᵥ θ.2) 3) = _
  rw [lc3]

/-- Strategy profile `((0, 1), (5 / 6, 1 / 6))` reported for `inducedPreNet` before road
addition. -/
noncomputable def inducedPrintedState : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![0, 1], ![5 / 6, 1 / 6])

/-- Definitional unfolding of `inducedPrintedState`. -/
theorem inducedPrintedState_def : inducedPrintedState = (![0, 1], ![5 / 6, 1 / 6]) := by rfl

/-- `inducedPrintedState` belongs to `simplex 2 ×ˢ simplex 2`. -/
theorem inducedPrintedState_mem_prod : inducedPrintedState ∈ simplex 2 ×ˢ simplex 2 := by
  refine ⟨mem_simplex_two_iff.mpr ?_, mem_simplex_two_iff.mpr ?_⟩
  · simp [inducedPrintedState]
  · simp [inducedPrintedState]; norm_num

/-- First `hat` route travel time at `inducedPrintedState` equals `ENNReal.ofReal 4`. -/
theorem inducedPreNet_hatTravelTime_printedState_zero :
    inducedPreNet.hatTravelTime inducedPreCosts inducedPrintedState 0 = ENNReal.ofReal 4 :=
  inducedPreNet_hatTravelTime_zero inducedPrintedState

/-- Second `hat` route travel time at `inducedPrintedState` equals `ENNReal.ofReal (29 / 6)`. -/
theorem inducedPreNet_hatTravelTime_printedState_one :
    inducedPreNet.hatTravelTime inducedPreCosts inducedPrintedState 1 =
      ENNReal.ofReal (29 / 6) := by
  rw [inducedPreNet_hatTravelTime_one inducedPrintedState_mem_prod]
  simp [inducedPrintedState]; norm_num

/-- First `check` route travel time at `inducedPrintedState` equals `ENNReal.ofReal (11 / 3)`. -/
theorem inducedPreNet_checkTravelTime_printedState_zero :
    inducedPreNet.checkTravelTime inducedPreCosts inducedPrintedState 0 =
      ENNReal.ofReal (11 / 3) := by
  rw [inducedPreNet_checkTravelTime_zero inducedPrintedState_mem_prod]
  simp [inducedPrintedState]; norm_num

/-- Second `check` route travel time at `inducedPrintedState` equals `ENNReal.ofReal (5 / 6)`. -/
theorem inducedPreNet_checkTravelTime_printedState_one :
    inducedPreNet.checkTravelTime inducedPreCosts inducedPrintedState 1 =
      ENNReal.ofReal (5 / 6) := by
  rw [inducedPreNet_checkTravelTime_one]
  congr 1; simp [inducedPrintedState]; ring

/-- `inducedPrintedState` is not an equilibrium state of `inducedPreNet` under `inducedPreCosts`,
because both `check` routes have positive weight (`5 / 6` and `1 / 6`) while their travel times
are `11 / 3 ≠ 5 / 6`. -/
theorem not_isEquilibriumState_inducedPrintedState :
    ¬ inducedPreNet.IsEquilibriumState inducedPreCosts inducedPrintedState := by
  intro heq
  have hc0 : inducedPrintedState.2 0 ≠ 0 := by simp [inducedPrintedState]
  have hc1 : inducedPrintedState.2 1 ≠ 0 := by simp [inducedPrintedState]
  have hTeq := heq.2.2 0 1 hc0 hc1
  rw [inducedPreNet_checkTravelTime_printedState_zero,
    inducedPreNet_checkTravelTime_printedState_one] at hTeq
  have hreal := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp hTeq
  norm_num at hreal

/-- `inducedPrintedState` is not a Nash equilibrium of `inducedPreNet` under `inducedPreCosts`. -/
theorem not_isNashEquilibrium_inducedPrintedState :
    ¬ inducedPreNet.IsNashEquilibrium inducedPreCosts inducedPrintedState :=
  fun h ↦ not_isEquilibriumState_inducedPrintedState h.isEquilibriumState

/-- Interior Nash equilibrium `((3 / 13, 10 / 13), (6 / 13, 7 / 13))` of `inducedPreNet` under
`inducedPreCosts`. -/
noncomputable def inducedPreState : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (![3 / 13, 10 / 13], ![6 / 13, 7 / 13])

/-- Definitional unfolding of `inducedPreState`. -/
theorem inducedPreState_def : inducedPreState = (![3 / 13, 10 / 13], ![6 / 13, 7 / 13]) := by rfl

/-- `inducedPreState` belongs to `simplex 2 ×ˢ simplex 2`. -/
theorem inducedPreState_mem_prod : inducedPreState ∈ simplex 2 ×ˢ simplex 2 := by
  refine ⟨mem_simplex_two_iff.mpr ?_, mem_simplex_two_iff.mpr ?_⟩ <;>
    (simp [inducedPreState]; norm_num)

/-- Both `hat` route travel times at `inducedPreState` equal `ENNReal.ofReal 4`. -/
theorem inducedPreNet_hatTravelTime_preState (i : Fin 2) :
    inducedPreNet.hatTravelTime inducedPreCosts inducedPreState i = ENNReal.ofReal 4 := by
  fin_cases i
  · exact inducedPreNet_hatTravelTime_zero inducedPreState
  · change inducedPreNet.hatTravelTime inducedPreCosts inducedPreState 1 = _
    rw [inducedPreNet_hatTravelTime_one inducedPreState_mem_prod]
    simp [inducedPreState]; norm_num

/-- Both `check` route travel times at `inducedPreState` equal `ENNReal.ofReal (35 / 13)`. -/
theorem inducedPreNet_checkTravelTime_preState (j : Fin 2) :
    inducedPreNet.checkTravelTime inducedPreCosts inducedPreState j =
      ENNReal.ofReal (35 / 13) := by
  fin_cases j
  · change inducedPreNet.checkTravelTime inducedPreCosts inducedPreState 0 = _
    rw [inducedPreNet_checkTravelTime_zero inducedPreState_mem_prod]
    simp [inducedPreState]; norm_num
  · change inducedPreNet.checkTravelTime inducedPreCosts inducedPreState 1 = _
    rw [inducedPreNet_checkTravelTime_one]
    congr 1; simp [inducedPreState]; norm_num

/-- Mean `hat` travel time at `inducedPreState` equals `ENNReal.ofReal 4`. -/
theorem inducedPreNet_hatMeanTravelTime_preState :
    inducedPreNet.hatMeanTravelTime inducedPreCosts inducedPreState = ENNReal.ofReal 4 :=
  inducedPreNet.hatMeanTravelTime_eq_of_forall_eq inducedPreCosts inducedPreState_mem_prod.1
    fun i _ ↦ inducedPreNet_hatTravelTime_preState i

/-- Mean `check` travel time at `inducedPreState` equals `ENNReal.ofReal (35 / 13)`. -/
theorem inducedPreNet_checkMeanTravelTime_preState :
    inducedPreNet.checkMeanTravelTime inducedPreCosts inducedPreState =
      ENNReal.ofReal (35 / 13) :=
  inducedPreNet.checkMeanTravelTime_eq_of_forall_eq inducedPreCosts inducedPreState_mem_prod.2
    fun j _ ↦ inducedPreNet_checkTravelTime_preState j

/-- `inducedPreState` is the unique Nash equilibrium of `inducedPreNet` under `inducedPreCosts`
(proved via positive definiteness of the summed `hat` and `check` variational quadratic form
`2 Δh₂² + 2 Δh₂ Δc₁ + 7 Δc₁² = (Δh₂ + Δc₁)² + Δh₂² + 6 Δc₁²`). -/
theorem isNashEquilibrium_inducedPreCosts_iff {θ : (Fin 2 → ℝ) × (Fin 2 → ℝ)} :
    inducedPreNet.IsNashEquilibrium inducedPreCosts θ ↔ θ = inducedPreState := by
  have hNash : inducedPreNet.IsNashEquilibrium inducedPreCosts inducedPreState :=
    (isNashEquilibrium_of_levels inducedPreNet inducedPreCosts
      inducedPreState_mem_prod.1 inducedPreState_mem_prod.2
      (fun i _ ↦ inducedPreNet_hatTravelTime_preState i)
      (fun i ↦ (inducedPreNet_hatTravelTime_preState i).ge)
      (fun j _ ↦ inducedPreNet_checkTravelTime_preState j)
      (fun j ↦ (inducedPreNet_checkTravelTime_preState j).ge)).1
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ hNash⟩
  let f : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ := fun ψ ↦ ![4, 2 + 2 * ψ.1 1 + ψ.2 0]
  let g : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ := fun ψ ↦ ![1 + ψ.1 1 + 2 * ψ.2 0, 5 * ψ.2 1]
  have hf : ∀ {ψ}, ψ ∈ simplex 2 ×ˢ simplex 2 →
      ∀ i, 0 ≤ f ψ i ∧
        inducedPreNet.hatTravelTime inducedPreCosts ψ i = ENNReal.ofReal (f ψ i) := by
    intro ψ hψ i
    obtain ⟨_, h1, _⟩ := mem_simplex_two_iff.mp hψ.1
    obtain ⟨c0, _, _⟩ := mem_simplex_two_iff.mp hψ.2
    fin_cases i
    · exact ⟨by simp [f], inducedPreNet_hatTravelTime_zero ψ⟩
    · exact ⟨by simp [f]; linarith, inducedPreNet_hatTravelTime_one hψ⟩
  have hg : ∀ {ψ}, ψ ∈ simplex 2 ×ˢ simplex 2 →
      ∀ j, 0 ≤ g ψ j ∧
        inducedPreNet.checkTravelTime inducedPreCosts ψ j = ENNReal.ofReal (g ψ j) := by
    intro ψ hψ j
    obtain ⟨_, h1, _⟩ := mem_simplex_two_iff.mp hψ.1
    obtain ⟨c0, c1, _⟩ := mem_simplex_two_iff.mp hψ.2
    fin_cases j
    · exact ⟨by simp [g]; linarith, inducedPreNet_checkTravelTime_zero hψ⟩
    · exact ⟨by simp [g]; linarith, inducedPreNet_checkTravelTime_one ψ⟩
  have hhat := hat_nash_diff_nonpos hθ hNash f
    (hf hθ.isEquilibriumState.mem_prod) (hf inducedPreState_mem_prod)
  have hcheck := check_nash_diff_nonpos hθ hNash g
    (hg hθ.isEquilibriumState.mem_prod) (hg inducedPreState_mem_prod)
  rw [Fin.sum_univ_two] at hhat hcheck
  simp only [f, g, cons_val_zero, cons_val_one] at hhat hcheck
  obtain ⟨_, _, hs1θ⟩ := mem_simplex_two_iff.mp hθ.isEquilibriumState.hat_mem_simplex
  obtain ⟨_, _, hs2θ⟩ := mem_simplex_two_iff.mp hθ.isEquilibriumState.check_mem_simplex
  obtain ⟨_, _, hs1φ⟩ := mem_simplex_two_iff.mp inducedPreState_mem_prod.1
  obtain ⟨_, _, hs2φ⟩ := mem_simplex_two_iff.mp inducedPreState_mem_prod.2
  set dh2 : ℝ := θ.1 1 - inducedPreState.1 1
  set dc1 : ℝ := θ.2 0 - inducedPreState.2 0
  have hdc2 : θ.2 1 - inducedPreState.2 1 = -dc1 := by dsimp [dc1]; linarith
  have hquad : (dh2 + dc1) ^ 2 + dh2 ^ 2 + 6 * dc1 ^ 2 ≤ 0 := by
    have hsum := add_le_add hhat hcheck
    have hid : (θ.1 0 - inducedPreState.1 0) * ((4 : ℝ) - 4) +
        dh2 * (2 + 2 * θ.1 1 + θ.2 0 - (2 + 2 * inducedPreState.1 1 + inducedPreState.2 0)) +
        (dc1 * (1 + θ.1 1 + 2 * θ.2 0 - (1 + inducedPreState.1 1 + 2 * inducedPreState.2 0)) +
          (θ.2 1 - inducedPreState.2 1) * (5 * θ.2 1 - 5 * inducedPreState.2 1)) =
        (dh2 + dc1) ^ 2 + dh2 ^ 2 + 6 * dc1 ^ 2 := by
      have h5 : 5 * θ.2 1 - 5 * inducedPreState.2 1 = 5 * (θ.2 1 - inducedPreState.2 1) := by ring
      rw [h5, hdc2]
      dsimp [dh2, dc1]
      ring
    linarith
  have hsq1 : 0 ≤ (dh2 + dc1) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ dh2 ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ dc1 ^ 2 := sq_nonneg _
  have hdh2_zero : dh2 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hdc1_zero : dc1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hh1 : θ.1 1 = inducedPreState.1 1 := sub_eq_zero.mp hdh2_zero
  have hc0 : θ.2 0 = inducedPreState.2 0 := sub_eq_zero.mp hdc1_zero
  exact eq_of_coords_two_two (by linarith) hh1 hc0 (by linarith)

/-- Six-road network obtained from `inducedPreNet` by adding cross-origin road `5` (`0 → 1`) and
new `hat` route `[5, 3]` sharing road `3` with the `check` population. -/
def inducedPostNet : TrafficNetwork 4 6 3 2 where
  src := ![0, 0, 1, 1, 2, 0]
  dst := ![3, 2, 2, 3, 3, 1]
  hatOrigin := 0
  hatDest := 3
  checkOrigin := 1
  checkDest := 3
  nHat_pos := by decide
  nCheck_pos := by decide
  hatRoutes := ![
    { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [1, 4], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [5, 3], nonempty := by decide, chain := by decide, nodup := by decide }]
  checkRoutes := ![
    { roads := [2, 4], nonempty := by decide, chain := by decide, nodup := by decide },
    { roads := [3], nonempty := by decide, chain := by decide, nodup := by decide }]
  hatRoutes_origin := by decide
  hatRoutes_dest := by decide
  checkRoutes_origin := by decide
  checkRoutes_dest := by decide

/-- Definitional unfolding of `inducedPostNet`. -/
theorem inducedPostNet_def : inducedPostNet =
    { src := ![0, 0, 1, 1, 2, 0], dst := ![3, 2, 2, 3, 3, 1], hatOrigin := 0, hatDest := 3,
      checkOrigin := 1, checkDest := 3, nHat_pos := by decide, nCheck_pos := by decide,
      hatRoutes := ![
        { roads := [0], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [1, 4], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [5, 3], nonempty := by decide, chain := by decide, nodup := by decide }],
      checkRoutes := ![
        { roads := [2, 4], nonempty := by decide, chain := by decide, nodup := by decide },
        { roads := [3], nonempty := by decide, chain := by decide, nodup := by decide }],
      hatRoutes_origin := by decide, hatRoutes_dest := by decide,
      checkRoutes_origin := by decide, checkRoutes_dest := by decide } := by rfl

private lemma inducedPostNet_routes :
    (inducedPostNet.hatRoutes 0).roads = [0] ∧
      (inducedPostNet.hatRoutes 1).roads = [1, 4] ∧
      (inducedPostNet.hatRoutes 2).roads = [5, 3] ∧
      (inducedPostNet.checkRoutes 0).roads = [2, 4] ∧
      (inducedPostNet.checkRoutes 1).roads = [3] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Independent-route condition `(IR)` holds for `inducedPostNet`. -/
theorem conditionIR_inducedPostNet : inducedPostNet.ConditionIR := by
  obtain ⟨hr0, hr1, hr2, hc0, hc1⟩ := inducedPostNet_routes
  rw [inducedPostNet.conditionIR_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i
    · exact ⟨0, by simp [hr0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨1, by simp [hr1], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨5, by simp [hr2], fun k hk ↦ by fin_cases k <;> simp_all⟩
  · fin_cases j
    · exact ⟨2, by simp [hc0], fun k hk ↦ by fin_cases k <;> simp_all⟩
    · exact ⟨3, by simp [hc1], fun k hk ↦ by fin_cases k <;> simp_all⟩

/-- Road travel-time pair on `inducedPostNet`, giving road `5` constant `hat` cost `1` and road `3`
coupled linear cost `5 * p.1 + 5 * p.2` for both populations. -/
noncomputable def inducedPostCosts : RoadCostPair 6 where
  hat := ![fun _ ↦ ENNReal.ofReal 4, fun p ↦ ENNReal.ofReal (1 + p.1), fun _ ↦ 0,
    fun p ↦ ENNReal.ofReal (5 * p.1 + 5 * p.2), fun p ↦ ENNReal.ofReal (1 + p.1 + p.2),
    fun _ ↦ ENNReal.ofReal 1]
  check := ![fun _ ↦ 0, fun _ ↦ 0, fun p ↦ ENNReal.ofReal p.2,
    fun p ↦ ENNReal.ofReal (5 * p.1 + 5 * p.2), fun p ↦ ENNReal.ofReal (1 + p.1 + p.2),
    fun _ ↦ 0]

/-- Definitional unfolding of `inducedPostCosts`. -/
theorem inducedPostCosts_def : inducedPostCosts =
    { hat := ![fun _ ↦ ENNReal.ofReal 4, fun p ↦ ENNReal.ofReal (1 + p.1), fun _ ↦ 0,
        fun p ↦ ENNReal.ofReal (5 * p.1 + 5 * p.2), fun p ↦ ENNReal.ofReal (1 + p.1 + p.2),
        fun _ ↦ ENNReal.ofReal 1],
      check := ![fun _ ↦ 0, fun _ ↦ 0, fun p ↦ ENNReal.ofReal p.2,
        fun p ↦ ENNReal.ofReal (5 * p.1 + 5 * p.2), fun p ↦ ENNReal.ofReal (1 + p.1 + p.2),
        fun _ ↦ 0] } := by rfl

private lemma inducedPostCosts_c1_c2 (h : Fin 6) :
    (IsC1RoadCost (inducedPostCosts.hat h) ∧ IsC2RoadCost (inducedPostCosts.hat h)) ∧
      (IsC1RoadCost (inducedPostCosts.check h) ∧ IsC2RoadCost (inducedPostCosts.check h)) := by
  fin_cases h
  · exact ⟨isC1AndC2_const_ofReal (by norm_num), isC1AndC2_const_zero⟩
  · exact ⟨isC1AndC2_of_eqOn_affine (c := 1) (a := 1) (b := 0) zero_le_one zero_le_one le_rfl
      fun p _ ↦ by change ENNReal.ofReal (1 + p.1) = _; ring_nf, isC1AndC2_const_zero⟩
  · exact ⟨isC1AndC2_const_zero,
      isC1AndC2_of_eqOn_affine (c := 0) (a := 0) (b := 1) le_rfl le_rfl zero_le_one
      fun p _ ↦ by change ENNReal.ofReal p.2 = _; ring_nf⟩
  · have h3 := isC1AndC2_of_eqOn_affine (τ := fun p : ℝ × ℝ ↦ ENNReal.ofReal (5 * p.1 + 5 * p.2))
      (c := 0) (a := 5) (b := 5) le_rfl (by norm_num) (by norm_num)
      fun p _ ↦ by ring_nf
    exact ⟨h3, h3⟩
  · have h4 := isC1AndC2_of_eqOn_affine (τ := fun p : ℝ × ℝ ↦ ENNReal.ofReal (1 + p.1 + p.2))
      (c := 1) (a := 1) (b := 1) zero_le_one zero_le_one zero_le_one
      fun p _ ↦ by ring_nf
    exact ⟨h4, h4⟩
  · exact ⟨isC1AndC2_const_ofReal zero_le_one, isC1AndC2_const_zero⟩

/-- Every road cost in `inducedPostCosts` belongs to class `\mathcal{C}` (`IsRoadCostPair`). -/
theorem isRoadCostPair_inducedPostCosts : IsRoadCostPair inducedPostCosts :=
  (isRoadCostPair_iff inducedPostCosts).mpr fun h ↦
    ⟨(inducedPostCosts_c1_c2 h).1.1.isRoadCost, (inducedPostCosts_c1_c2 h).2.1.isRoadCost⟩

/-- `inducedPostCosts` satisfies smooth regularity condition `(C1)`. -/
theorem isC1RoadCostPair_inducedPostCosts : IsC1RoadCostPair inducedPostCosts :=
  (isC1RoadCostPair_iff inducedPostCosts).mpr fun h ↦
    ⟨(inducedPostCosts_c1_c2 h).1.1, (inducedPostCosts_c1_c2 h).2.1⟩

/-- `inducedPostCosts` satisfies convexity condition `(C2)`. -/
theorem isC2RoadCostPair_inducedPostCosts : IsC2RoadCostPair inducedPostCosts :=
  (isC2RoadCostPair_iff inducedPostCosts).mpr fun h ↦
    ⟨(inducedPostCosts_c1_c2 h).1.2, (inducedPostCosts_c1_c2 h).2.2⟩

private lemma inducedPostNet_loads (θ : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    (inducedPostNet.hatIncidence *ᵥ θ.1) 1 = θ.1 1 ∧
      (inducedPostNet.hatIncidence *ᵥ θ.1) 3 = θ.1 2 ∧
      (inducedPostNet.hatIncidence *ᵥ θ.1) 4 = θ.1 1 ∧
      (inducedPostNet.checkIncidence *ᵥ θ.2) 2 = θ.2 0 ∧
      (inducedPostNet.checkIncidence *ᵥ θ.2) 3 = θ.2 1 ∧
      (inducedPostNet.checkIncidence *ᵥ θ.2) 4 = θ.2 0 := by
  obtain ⟨hr0, hr1, hr2, hc0, hc1⟩ := inducedPostNet_routes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [TrafficNetwork.hatIncidence_mulVec_apply, TrafficNetwork.checkIncidence_mulVec_apply,
      Fin.sum_univ_three, Fin.sum_univ_two, hr0, hr1, hr2, hc0, hc1]

/-- First `hat` route travel time on `inducedPostNet` equals `ENNReal.ofReal 4`. -/
theorem inducedPostNet_hatTravelTime_zero (θ : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    inducedPostNet.hatTravelTime inducedPostCosts θ 0 = ENNReal.ofReal 4 := by
  obtain ⟨hr0, _, _, _, _⟩ := inducedPostNet_routes
  rw [inducedPostNet.hatTravelTime_eq_sum_toFinset, hr0]
  simp [inducedPostCosts]

/-- Second `hat` route travel time on `inducedPostNet` for `θ ∈ simplex 3 ×ˢ simplex 2`. -/
theorem inducedPostNet_hatTravelTime_one {θ : (Fin 3 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 2) :
    inducedPostNet.hatTravelTime inducedPostCosts θ 1 =
      ENNReal.ofReal (2 + 2 * θ.1 1 + θ.2 0) := by
  obtain ⟨_, h1, _, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨c0, _, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨_, hr1, _, _, _⟩ := inducedPostNet_routes
  obtain ⟨lh1, _, lh4, _, _, lc4⟩ := inducedPostNet_loads θ
  rw [inducedPostNet.hatTravelTime_eq_sum_toFinset, hr1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal (1 + (inducedPostNet.hatIncidence *ᵥ θ.1) 1) +
      ENNReal.ofReal (1 + (inducedPostNet.hatIncidence *ᵥ θ.1) 4 +
        (inducedPostNet.checkIncidence *ᵥ θ.2) 4) = _
  rw [lh1, lh4, lc4, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf

/-- Third `hat` route travel time on `inducedPostNet` for `θ ∈ simplex 3 ×ˢ simplex 2`. -/
theorem inducedPostNet_hatTravelTime_two {θ : (Fin 3 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 2) :
    inducedPostNet.hatTravelTime inducedPostCosts θ 2 =
      ENNReal.ofReal (1 + 5 * θ.1 2 + 5 * θ.2 1) := by
  obtain ⟨_, _, h2, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨_, c1, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨_, _, hr2, _, _⟩ := inducedPostNet_routes
  obtain ⟨_, lh3, _, _, lc3, _⟩ := inducedPostNet_loads θ
  rw [inducedPostNet.hatTravelTime_eq_sum_toFinset, hr2]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal 1 + ENNReal.ofReal (5 * (inducedPostNet.hatIncidence *ᵥ θ.1) 3 +
      5 * (inducedPostNet.checkIncidence *ᵥ θ.2) 3) = _
  rw [lh3, lc3, ← ENNReal.ofReal_add zero_le_one (by linarith)]
  ring_nf

/-- First `check` route travel time on `inducedPostNet` for `θ ∈ simplex 3 ×ˢ simplex 2`. -/
theorem inducedPostNet_checkTravelTime_zero {θ : (Fin 3 → ℝ) × (Fin 2 → ℝ)}
    (hθ : θ ∈ simplex 3 ×ˢ simplex 2) :
    inducedPostNet.checkTravelTime inducedPostCosts θ 0 =
      ENNReal.ofReal (1 + θ.1 1 + 2 * θ.2 0) := by
  obtain ⟨_, h1, _, _⟩ := mem_simplex_three_iff.mp hθ.1
  obtain ⟨c0, _, _⟩ := mem_simplex_two_iff.mp hθ.2
  obtain ⟨_, _, _, hc0, _⟩ := inducedPostNet_routes
  obtain ⟨_, _, lh4, lc2, _, lc4⟩ := inducedPostNet_loads θ
  rw [inducedPostNet.checkTravelTime_eq_sum_toFinset, hc0]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  change ENNReal.ofReal ((inducedPostNet.checkIncidence *ᵥ θ.2) 2) +
      ENNReal.ofReal (1 + (inducedPostNet.hatIncidence *ᵥ θ.1) 4 +
        (inducedPostNet.checkIncidence *ᵥ θ.2) 4) = _
  rw [lc2, lh4, lc4, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  ring_nf

/-- Second `check` route travel time on `inducedPostNet` equals
`ENNReal.ofReal (5 * θ.1 2 + 5 * θ.2 1)`. -/
theorem inducedPostNet_checkTravelTime_one (θ : (Fin 3 → ℝ) × (Fin 2 → ℝ)) :
    inducedPostNet.checkTravelTime inducedPostCosts θ 1 =
      ENNReal.ofReal (5 * θ.1 2 + 5 * θ.2 1) := by
  obtain ⟨_, _, _, _, hc1⟩ := inducedPostNet_routes
  obtain ⟨_, lh3, _, _, lc3, _⟩ := inducedPostNet_loads θ
  rw [inducedPostNet.checkTravelTime_eq_sum_toFinset, hc1]
  simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.sum_singleton]
  change ENNReal.ofReal (5 * (inducedPostNet.hatIncidence *ᵥ θ.1) 3 +
      5 * (inducedPostNet.checkIncidence *ᵥ θ.2) 3) = _
  rw [lh3, lc3]

/-- Interior Nash equilibrium `((1 / 15, 2 / 3, 4 / 15), (2 / 3, 1 / 3))` of `inducedPostNet`
under `inducedPostCosts`. -/
noncomputable def inducedPostState : (Fin 3 → ℝ) × (Fin 2 → ℝ) :=
  (![1 / 15, 2 / 3, 4 / 15], ![2 / 3, 1 / 3])

/-- Definitional unfolding of `inducedPostState`. -/
theorem inducedPostState_def :
    inducedPostState = (![1 / 15, 2 / 3, 4 / 15], ![2 / 3, 1 / 3]) := by rfl

/-- `inducedPostState` belongs to `simplex 3 ×ˢ simplex 2`. -/
theorem inducedPostState_mem_prod : inducedPostState ∈ simplex 3 ×ˢ simplex 2 := by
  refine ⟨mem_simplex_three_iff.mpr ?_, mem_simplex_two_iff.mpr ?_⟩ <;>
    (simp [inducedPostState]; norm_num)

/-- All three `hat` route travel times at `inducedPostState` equal `ENNReal.ofReal 4`. -/
theorem inducedPostNet_hatTravelTime_postState (i : Fin 3) :
    inducedPostNet.hatTravelTime inducedPostCosts inducedPostState i = ENNReal.ofReal 4 := by
  fin_cases i
  · exact inducedPostNet_hatTravelTime_zero inducedPostState
  · change inducedPostNet.hatTravelTime inducedPostCosts inducedPostState 1 = _
    rw [inducedPostNet_hatTravelTime_one inducedPostState_mem_prod]
    simp [inducedPostState]; norm_num
  · change inducedPostNet.hatTravelTime inducedPostCosts inducedPostState 2 = _
    rw [inducedPostNet_hatTravelTime_two inducedPostState_mem_prod]
    simp [inducedPostState]; norm_num

/-- Both `check` route travel times at `inducedPostState` equal `ENNReal.ofReal 3`. -/
theorem inducedPostNet_checkTravelTime_postState (j : Fin 2) :
    inducedPostNet.checkTravelTime inducedPostCosts inducedPostState j = ENNReal.ofReal 3 := by
  fin_cases j
  · change inducedPostNet.checkTravelTime inducedPostCosts inducedPostState 0 = _
    rw [inducedPostNet_checkTravelTime_zero inducedPostState_mem_prod]
    simp [inducedPostState]; norm_num
  · change inducedPostNet.checkTravelTime inducedPostCosts inducedPostState 1 = _
    rw [inducedPostNet_checkTravelTime_one]
    congr 1; simp [inducedPostState]; norm_num

/-- Mean `hat` travel time at `inducedPostState` equals `ENNReal.ofReal 4`. -/
theorem inducedPostNet_hatMeanTravelTime_postState :
    inducedPostNet.hatMeanTravelTime inducedPostCosts inducedPostState = ENNReal.ofReal 4 :=
  inducedPostNet.hatMeanTravelTime_eq_of_forall_eq inducedPostCosts inducedPostState_mem_prod.1
    fun i _ ↦ inducedPostNet_hatTravelTime_postState i

/-- Mean `check` travel time at `inducedPostState` equals `ENNReal.ofReal 3`. -/
theorem inducedPostNet_checkMeanTravelTime_postState :
    inducedPostNet.checkMeanTravelTime inducedPostCosts inducedPostState = ENNReal.ofReal 3 :=
  inducedPostNet.checkMeanTravelTime_eq_of_forall_eq inducedPostCosts inducedPostState_mem_prod.2
    fun j _ ↦ inducedPostNet_checkTravelTime_postState j

/-- `inducedPostState` is the unique Nash equilibrium of `inducedPostNet` under `inducedPostCosts`
(proved via positive definiteness of the summed variational quadratic form
`2 u₂² + 2 u₂ v₁ + 5 u₃² - 10 u₃ v₁ + 7 v₁² = 2 (u₂ + v₁ / 2)² + 5 (u₃ - v₁)² + (3 / 2) v₁²`). -/
theorem isNashEquilibrium_inducedPostCosts_iff {θ : (Fin 3 → ℝ) × (Fin 2 → ℝ)} :
    inducedPostNet.IsNashEquilibrium inducedPostCosts θ ↔ θ = inducedPostState := by
  have hNash : inducedPostNet.IsNashEquilibrium inducedPostCosts inducedPostState :=
    (isNashEquilibrium_of_levels inducedPostNet inducedPostCosts
      inducedPostState_mem_prod.1 inducedPostState_mem_prod.2
      (fun i _ ↦ inducedPostNet_hatTravelTime_postState i)
      (fun i ↦ (inducedPostNet_hatTravelTime_postState i).ge)
      (fun j _ ↦ inducedPostNet_checkTravelTime_postState j)
      (fun j ↦ (inducedPostNet_checkTravelTime_postState j).ge)).1
  refine ⟨fun hθ ↦ ?_, fun h ↦ h ▸ hNash⟩
  let f : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 3 → ℝ :=
    fun ψ ↦ ![4, 2 + 2 * ψ.1 1 + ψ.2 0, 1 + 5 * ψ.1 2 + 5 * ψ.2 1]
  let g : (Fin 3 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun ψ ↦ ![1 + ψ.1 1 + 2 * ψ.2 0, 5 * ψ.1 2 + 5 * ψ.2 1]
  have hf : ∀ {ψ}, ψ ∈ simplex 3 ×ˢ simplex 2 →
      ∀ i, 0 ≤ f ψ i ∧
        inducedPostNet.hatTravelTime inducedPostCosts ψ i = ENNReal.ofReal (f ψ i) := by
    intro ψ hψ i
    obtain ⟨_, h1, h2, _⟩ := mem_simplex_three_iff.mp hψ.1
    obtain ⟨c0, c1, _⟩ := mem_simplex_two_iff.mp hψ.2
    fin_cases i
    · exact ⟨by simp [f], inducedPostNet_hatTravelTime_zero ψ⟩
    · exact ⟨by simp [f]; linarith, inducedPostNet_hatTravelTime_one hψ⟩
    · exact ⟨by simp [f]; linarith, inducedPostNet_hatTravelTime_two hψ⟩
  have hg : ∀ {ψ}, ψ ∈ simplex 3 ×ˢ simplex 2 →
      ∀ j, 0 ≤ g ψ j ∧
        inducedPostNet.checkTravelTime inducedPostCosts ψ j = ENNReal.ofReal (g ψ j) := by
    intro ψ hψ j
    obtain ⟨_, h1, h2, _⟩ := mem_simplex_three_iff.mp hψ.1
    obtain ⟨c0, c1, _⟩ := mem_simplex_two_iff.mp hψ.2
    fin_cases j
    · exact ⟨by simp [g]; linarith, inducedPostNet_checkTravelTime_zero hψ⟩
    · exact ⟨by simp [g]; linarith, inducedPostNet_checkTravelTime_one ψ⟩
  have hhat := hat_nash_diff_nonpos hθ hNash f
    (hf hθ.isEquilibriumState.mem_prod) (hf inducedPostState_mem_prod)
  have hcheck := check_nash_diff_nonpos hθ hNash g
    (hg hθ.isEquilibriumState.mem_prod) (hg inducedPostState_mem_prod)
  rw [Fin.sum_univ_three] at hhat
  rw [Fin.sum_univ_two] at hcheck
  simp only [f, g, cons_val_zero, cons_val_one] at hhat hcheck
  have h2val : ∀ a b c : ℝ, (![a, b, c] : Fin 3 → ℝ) 2 = c := fun _ _ _ ↦ rfl
  rw [h2val, h2val] at hhat
  obtain ⟨_, _, _, hs1θ⟩ := mem_simplex_three_iff.mp hθ.isEquilibriumState.hat_mem_simplex
  obtain ⟨_, _, hs2θ⟩ := mem_simplex_two_iff.mp hθ.isEquilibriumState.check_mem_simplex
  obtain ⟨_, _, _, hs1φ⟩ := mem_simplex_three_iff.mp inducedPostState_mem_prod.1
  obtain ⟨_, _, hs2φ⟩ := mem_simplex_two_iff.mp inducedPostState_mem_prod.2
  set u2 : ℝ := θ.1 1 - inducedPostState.1 1
  set u3 : ℝ := θ.1 2 - inducedPostState.1 2
  set v1 : ℝ := θ.2 0 - inducedPostState.2 0
  have hv2 : θ.2 1 - inducedPostState.2 1 = -v1 := by dsimp [v1]; linarith
  have hquad : 2 * (u2 + v1 / 2) ^ 2 + 5 * (u3 - v1) ^ 2 + (3 / 2) * v1 ^ 2 ≤ 0 := by
    have hsum := add_le_add hhat hcheck
    have hid : (θ.1 0 - inducedPostState.1 0) * ((4 : ℝ) - 4) +
        u2 * (2 + 2 * θ.1 1 + θ.2 0 - (2 + 2 * inducedPostState.1 1 + inducedPostState.2 0)) +
        u3 * (1 + 5 * θ.1 2 + 5 * θ.2 1 -
          (1 + 5 * inducedPostState.1 2 + 5 * inducedPostState.2 1)) +
        (v1 * (1 + θ.1 1 + 2 * θ.2 0 - (1 + inducedPostState.1 1 + 2 * inducedPostState.2 0)) +
          (θ.2 1 - inducedPostState.2 1) *
            (5 * θ.1 2 + 5 * θ.2 1 - (5 * inducedPostState.1 2 + 5 * inducedPostState.2 1))) =
        2 * (u2 + v1 / 2) ^ 2 + 5 * (u3 - v1) ^ 2 + (3 / 2) * v1 ^ 2 := by
      have hd1 : 1 + 5 * θ.1 2 + 5 * θ.2 1 -
          (1 + 5 * inducedPostState.1 2 + 5 * inducedPostState.2 1) =
          5 * u3 + 5 * (θ.2 1 - inducedPostState.2 1) := by dsimp [u3]; ring
      have hd2 : 5 * θ.1 2 + 5 * θ.2 1 - (5 * inducedPostState.1 2 + 5 * inducedPostState.2 1) =
          5 * u3 + 5 * (θ.2 1 - inducedPostState.2 1) := by dsimp [u3]; ring
      rw [hd1, hd2, hv2]
      dsimp [u2, u3, v1]
      ring
    linarith
  have hsq1 : 0 ≤ (u2 + v1 / 2) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (u3 - v1) ^ 2 := sq_nonneg _
  have hsq3 : 0 ≤ v1 ^ 2 := sq_nonneg _
  have hv1_zero : v1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hu3_zero : u3 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (u3 - v1) ^ 2 = 0)]
  have hu2_zero : u2 = 0 := by linarith [sq_eq_zero_iff.mp (by linarith : (u2 + v1 / 2) ^ 2 = 0)]
  have hh1 : θ.1 1 = inducedPostState.1 1 := sub_eq_zero.mp hu2_zero
  have hh2 : θ.1 2 = inducedPostState.1 2 := sub_eq_zero.mp hu3_zero
  have hc0 : θ.2 0 = inducedPostState.2 0 := sub_eq_zero.mp hv1_zero
  exact eq_of_coords_three_two (by linarith) hh1 hh2 hc0 (by linarith)

/-- Induced Braess paradox for the `check` population: adding shortcut road `5` for the `hat`
population strictly increases the `check` population's equilibrium mean travel time from `35 / 13`
to `3`. -/
theorem inducedPreNet_checkMeanTravelTime_lt_post :
    inducedPreNet.checkMeanTravelTime inducedPreCosts inducedPreState <
      inducedPostNet.checkMeanTravelTime inducedPostCosts inducedPostState := by
  rw [inducedPreNet_checkMeanTravelTime_preState, inducedPostNet_checkMeanTravelTime_postState]
  exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)

/-- Adding shortcut road `5` for the `hat` population leaves the `hat` population's equilibrium
mean travel time unchanged at `ENNReal.ofReal 4`. -/
theorem inducedPreNet_hatMeanTravelTime_eq_post :
    inducedPreNet.hatMeanTravelTime inducedPreCosts inducedPreState =
      inducedPostNet.hatMeanTravelTime inducedPostCosts inducedPostState := by
  rw [inducedPreNet_hatMeanTravelTime_preState, inducedPostNet_hatMeanTravelTime_postState]

end InducedBraess

end Papers.arxiv_2411_12416
