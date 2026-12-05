module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenjiro Takazawa, "Pure Nash Equilibria in
   Weighted Congestion Games with Complementarities and Beyond", arXiv:2401.03861 (v1),
   https://arxiv.org/abs/2401.03861. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.MatroidCongestionGame
public import Papers.arxiv_2401_03861.SortedPotential

import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Congestion Games with Mixed Costs and Their Player-Specific and Set-Functional Extensions

This module formalizes congestion games with mixed costs and their player-specific, weighted, and
set-functional generalizations from Sections 2.4 and 4
of Kenjiro Takazawa, *Pure Nash Equilibria in Weighted Congestion Games with Complementarities and
Beyond* (`arXiv:2401.03861v1`), under standard Lean axioms:
- **Section 2.4 (`main.tex:597-656`)**: `MixedCostCongestionGame`, `HasMonotoneDependence`, and
  Theorem 2.7, supporting arbitrary nonempty matroid strategy families
  (including rank-0 matroids where `∅` is a feasible strategy).
- **Section 4.1 (`main.tex:1147-1255`)**: `PlayerSpecificMixedCostCongestionGame`,
  `MixedCostCongestionGame.toPlayerSpecific`, and Theorem 4.1.
- **Section 4.2 (`main.tex:1257-1336`)**: `SetFunctionalMixedCostCongestionGame`,
  `WeightedMixedCostCongestionGame`, `toSetFunctional`, Theorem 4.2, and non-vacuity and rank-0
  matroid witnesses.

## Source correspondence

Anchored to `main.tex` (`arXiv:2401.03861v1`):

- `\label{SECmixed}` (`main.tex:601-637`): `MixedCostCongestionGame`,
  `MixedCostCongestionGame.cost`, `MixedCostCongestionGame.cost_of_pref_eq_one`,
  `MixedCostCongestionGame.cost_of_pref_eq_zero`, `MixedCostCongestionGame.cost_of_eq_empty`,
  `MixedCostCongestionGame.IsPureNashEquilibrium`, `MixedCostCongestionGame.HasMonotoneDependence`.
- `\label{THMmixed}`, `\label{ENUmd}`
  (`main.tex:639-656`, inside `MixedCostCongestionGame`):
  `exists_isPureNashEquilibrium_of_isSingletonStrategyFamily`,
  `exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_pref_zero_or_one`,
  `exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_hasMonotoneDependence`.
- Section 4.1 (`main.tex:1147-1255`, inside `\label{SECmixed-g}` at `main.tex:1139`), Theorem 4.1
  (`\label{ENUsingleton_g}`, `\label{ENU01_g}` at `main.tex:1175-1255`, inside
  `PlayerSpecificMixedCostCongestionGame`):
  `PlayerSpecificMixedCostCongestionGame`, `PlayerSpecificMixedCostCongestionGame.cost`,
  `PlayerSpecificMixedCostCongestionGame.cost_of_eq_empty`,
  `exists_isPureNashEquilibrium_of_isSingletonStrategyFamily`,
  `exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_pref_zero_or_one`.
- Section 4.2 (`main.tex:1257-1336`), Theorem 4.2 (unlabelled at `main.tex:1283-1291`, reducing
  weighted mixed costs via `\eqref{EQreduction}` at `main.tex:544`):
  `SetFunctionalMixedCostCongestionGame`, `SetFunctionalMixedCostCongestionGame.cost_of_eq_empty`,
  `SetFunctionalMixedCostCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`,
  `WeightedMixedCostCongestionGame`, `WeightedMixedCostCongestionGame.cost_of_eq_empty`,
  `WeightedMixedCostCongestionGame.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily`,
  `exists_rankZero_mixedCost_matroid_isPureNashEquilibrium`.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2401_03861
open scoped NNReal

private lemma finsum_mem_congr_set {E : Type*} {s : Set E} {f g : E → ℝ}
    (h : ∀ e ∈ s, f e = g e) : (∑ᶠ e ∈ s, f e) = ∑ᶠ e ∈ s, g e := by
  refine finsum_congr fun e ↦ ?_; by_cases he : e ∈ s <;> simp [he, h e]

/-! ### Unweighted Congestion Games with Mixed Costs -/

/-- Unweighted congestion game with mixed costs: monotone latency and bottleneck costs
`E → ℕ → ℝ≥0`, preferences `pref i ∈ [0, 1]`, and nonempty strategy spaces. -/
@[ext]
structure MixedCostCongestionGame (N E : Type*) where
  /-- Feasible strategies of each player. -/ strategies : N → Set (Set E)
  /-- Each strategy space is nonempty. -/ strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Resource latency cost `ℓ_e : ℕ → ℝ≥0`. -/ latencyCost : E → ℕ → ℝ≥0
  /-- Monotonicity of `latencyCost`. -/ latencyCost_mono : ∀ e, Monotone (latencyCost e)
  /-- Resource bottleneck cost `b_e : ℕ → ℝ≥0`. -/ bottleneckCost : E → ℕ → ℝ≥0
  /-- Monotonicity of `bottleneckCost`. -/ bottleneckCost_mono : ∀ e, Monotone (bottleneckCost e)
  /-- Player preference parameter `α_i ∈ [0, 1]`. -/ pref : N → ℝ
  /-- Lower bound `0 ≤ α_i`. -/ pref_nonneg : ∀ i, 0 ≤ pref i
  /-- Upper bound `α_i ≤ 1`. -/ pref_le_one : ∀ i, pref i ≤ 1

namespace MixedCostCongestionGame

/-- Mixed cost `γ_i(S)` imposed on player `i` under profile `S`. -/
noncomputable def cost {N E : Type*} (G : MixedCostCongestionGame N E) (i : N)
    (S : N → Set E) : ℝ :=
  G.pref i * (∑ᶠ e ∈ S i, (G.latencyCost e (GameTheory.congestionLoad S e) : ℝ)) +
    (1 - G.pref i) *
      sSup ((fun e ↦ (G.bottleneckCost e (GameTheory.congestionLoad S e) : ℝ)) '' S i)
/-- Definitional equality for `MixedCostCongestionGame.cost`. -/
theorem cost_def {N E : Type*} (G : MixedCostCongestionGame N E) (i : N) (S : N → Set E) :
    G.cost i S = G.pref i * (∑ᶠ e ∈ S i, (G.latencyCost e (GameTheory.congestionLoad S e) : ℝ)) +
      (1 - G.pref i) *
        sSup ((fun e ↦ (G.bottleneckCost e (GameTheory.congestionLoad S e) : ℝ)) '' S i) := by rfl

/-- When `G.pref i = 1`, mixed cost reduces to additive latency cost. -/
theorem cost_of_pref_eq_one {N E : Type*} (G : MixedCostCongestionGame N E) {i : N}
    (hi : G.pref i = 1) (S : N → Set E) :
    G.cost i S = ∑ᶠ e ∈ S i, (G.latencyCost e (GameTheory.congestionLoad S e) : ℝ) := by
  rw [cost_def, hi]; ring
/-- When `G.pref i = 0`, mixed cost reduces to bottleneck cost. -/
theorem cost_of_pref_eq_zero {N E : Type*} (G : MixedCostCongestionGame N E) {i : N}
    (hi : G.pref i = 0) (S : N → Set E) : G.cost i S =
      sSup ((fun e ↦ (G.bottleneckCost e (GameTheory.congestionLoad S e) : ℝ)) '' S i) := by
  rw [cost_def, hi]; ring

/-- An empty strategy incurs zero mixed cost (totalized `sSup ∅ = 0`). -/
theorem cost_of_eq_empty {N E : Type*} (G : MixedCostCongestionGame N E) {i : N} {S : N → Set E}
    (hSi : S i = ∅) : G.cost i S = 0 := by
  rw [cost_def, hSi]; simp

/-- Pure Nash equilibrium in an unweighted congestion game with mixed costs. -/
def IsPureNashEquilibrium {N E : Type*} [DecidableEq N] (G : MixedCostCongestionGame N E)
    (S : N → Set E) : Prop :=
  GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S
/-- Definitional equality for `MixedCostCongestionGame.IsPureNashEquilibrium`. -/
theorem isPureNashEquilibrium_def {N E : Type*} [DecidableEq N] (G : MixedCostCongestionGame N E)
    (S : N → Set E) : G.IsPureNashEquilibrium S =
      GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S :=
  by rfl
@[simp, grind =] theorem isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : MixedCostCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔ (∀ i, S i ∈ G.strategies i) ∧
      ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) :=
  GameTheory.isNashEquilibriumOn_iff

/-- Monotone dependence `b_e(x) = d(ℓ_e(x))` for a monotone function `d : ℝ≥0 → ℝ≥0`. -/
def HasMonotoneDependence {N E : Type*} (G : MixedCostCongestionGame N E) : Prop :=
  ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e x, G.bottleneckCost e x = d (G.latencyCost e x)
/-- Definitional equality for `MixedCostCongestionGame.HasMonotoneDependence`. -/
theorem hasMonotoneDependence_def {N E : Type*} (G : MixedCostCongestionGame N E) :
    G.HasMonotoneDependence =
      ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e x, G.bottleneckCost e x = d (G.latencyCost e x) := by rfl
@[simp, grind =] theorem hasMonotoneDependence_iff {N E : Type*}
    {G : MixedCostCongestionGame N E} : G.HasMonotoneDependence ↔
      ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e x, G.bottleneckCost e x = d (G.latencyCost e x) := by rfl

end MixedCostCongestionGame

/-! ### Player-Specific Congestion Games with Mixed Costs -/

/-- Player-specific congestion game with mixed costs. -/
@[ext]
structure PlayerSpecificMixedCostCongestionGame (N E : Type*) where
  /-- Feasible strategies of each player. -/ strategies : N → Set (Set E)
  /-- Each strategy space is nonempty. -/ strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Player-specific latency cost `ℓ_{i,e} : ℕ → ℝ≥0`. -/ latencyCost : N → E → ℕ → ℝ≥0
  /-- Monotonicity of `latencyCost`. -/ latencyCost_mono : ∀ i e, Monotone (latencyCost i e)
  /-- Player-specific bottleneck cost `b_{i,e} : ℕ → ℝ≥0`. -/ bottleneckCost : N → E → ℕ → ℝ≥0
  /-- Monotonicity. -/ bottleneckCost_mono : ∀ i e, Monotone (bottleneckCost i e)
  /-- Player preference parameter `α_i ∈ [0, 1]`. -/ pref : N → ℝ
  /-- Lower bound `0 ≤ α_i`. -/ pref_nonneg : ∀ i, 0 ≤ pref i
  /-- Upper bound `α_i ≤ 1`. -/ pref_le_one : ∀ i, pref i ≤ 1

namespace PlayerSpecificMixedCostCongestionGame

/-- Player `i`'s mixed cost under strategy profile `S`. -/
noncomputable def cost {N E : Type*} (G : PlayerSpecificMixedCostCongestionGame N E) (i : N)
    (S : N → Set E) : ℝ :=
  G.pref i * (∑ᶠ e ∈ S i, (G.latencyCost i e (GameTheory.congestionLoad S e) : ℝ)) +
    (1 - G.pref i) *
      sSup ((fun e ↦ (G.bottleneckCost i e (GameTheory.congestionLoad S e) : ℝ)) '' S i)
/-- Definitional equality for `PlayerSpecificMixedCostCongestionGame.cost`. -/
theorem cost_def {N E : Type*} (G : PlayerSpecificMixedCostCongestionGame N E) (i : N)
    (S : N → Set E) : G.cost i S =
      G.pref i * (∑ᶠ e ∈ S i, (G.latencyCost i e (GameTheory.congestionLoad S e) : ℝ)) +
        (1 - G.pref i) *
          sSup ((fun e ↦ (G.bottleneckCost i e (GameTheory.congestionLoad S e) : ℝ)) '' S i) := by
  rfl

/-- An empty strategy incurs zero player-specific mixed cost (totalized `sSup ∅ = 0`). -/
theorem cost_of_eq_empty {N E : Type*} (G : PlayerSpecificMixedCostCongestionGame N E) {i : N}
    {S : N → Set E} (hSi : S i = ∅) : G.cost i S = 0 := by
  rw [cost_def, hSi]; simp

/-- Pure Nash equilibrium in a player-specific congestion game with mixed costs. -/
def IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : PlayerSpecificMixedCostCongestionGame N E) (S : N → Set E) : Prop :=
  GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S
/-- Definitional equality for `PlayerSpecificMixedCostCongestionGame.IsPureNashEquilibrium`. -/
theorem isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : PlayerSpecificMixedCostCongestionGame N E) (S : N → Set E) : G.IsPureNashEquilibrium S =
      GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S :=
  by rfl
@[simp, grind =] theorem isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : PlayerSpecificMixedCostCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔ (∀ i, S i ∈ G.strategies i) ∧
      ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) :=
  GameTheory.isNashEquilibriumOn_iff

/-- Every finite player-specific singleton congestion game with mixed costs possesses a pure Nash
equilibrium. -/
theorem exists_isPureNashEquilibrium_of_isSingletonStrategyFamily {N E : Type*}
    [Finite N] [Finite E] [DecidableEq N] (G : PlayerSpecificMixedCostCongestionGame N E)
    (hsing : GameTheory.IsSingletonStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S := by
  obtain ⟨_, hsing_card⟩ := GameTheory.isSingletonStrategyFamily_iff.mp hsing
  let c' : N → E → ℕ → ℝ≥0 := fun i e x ↦
    ⟨G.pref i * (G.latencyCost i e x : ℝ) + (1 - G.pref i) * (G.bottleneckCost i e x : ℝ),
      add_nonneg (mul_nonneg (G.pref_nonneg i) (NNReal.coe_nonneg _))
        (mul_nonneg (sub_nonneg.mpr (G.pref_le_one i)) (NNReal.coe_nonneg _))⟩
  have hc' : ∀ i e, Monotone (c' i e) := fun i e _ _ hxy ↦ Subtype.mk_le_mk.mpr (add_le_add
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (G.latencyCost_mono i e hxy))
      (G.pref_nonneg i))
    (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (G.bottleneckCost_mono i e hxy))
      (sub_nonneg.mpr (G.pref_le_one i))))
  let G' : GameTheory.PlayerSpecificCongestionGame N E :=
    { strategies := G.strategies, strategies_nonempty := G.strategies_nonempty,
      resourceCost := c', resourceCost_mono := hc' }
  have hcost_eq : ∀ (T : N → Set E) (i : N), (T i).ncard = 1 → G'.cost i T = G.cost i T := by
    intro T i hcard; obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp hcard
    rw [GameTheory.PlayerSpecificCongestionGame.cost_def, cost_def, he₀]
    simp [G', c', Set.image_singleton]; rfl
  obtain ⟨S, hS⟩ := G'.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily hsing
  obtain ⟨hfeas, hopt⟩ := GameTheory.PlayerSpecificCongestionGame.isPureNashEquilibrium_iff.mp hS
  dsimp only [G'] at hfeas hopt
  refine ⟨S, isPureNashEquilibrium_iff.mpr ⟨hfeas, fun i B hB ↦ ?_⟩⟩
  have hS_eq := hcost_eq S i (hsing_card i (S i) (hfeas i))
  have hB_eq := hcost_eq (Function.update S i B) i
    (by simpa [Function.update_self] using hsing_card i B hB)
  linarith [hopt i B hB]

/-- Every finite player-specific matroid congestion game with mixed costs and `{0, 1}`-valued
player preferences possesses a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_pref_zero_or_one
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N]
    (G : PlayerSpecificMixedCostCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hpref : ∀ i, G.pref i = 0 ∨ G.pref i = 1) : ∃ S, G.IsPureNashEquilibrium S := by
  classical
  let c'' : N → E → ℕ → ℝ≥0 := fun i e x ↦
    if G.pref i = 1 then G.latencyCost i e x else G.bottleneckCost i e x
  have hc'' : ∀ i e, Monotone (c'' i e) := fun i e _ _ hxy ↦ by
    by_cases hi : G.pref i = 1 <;>
      simp [c'', hi, G.latencyCost_mono i e hxy, G.bottleneckCost_mono i e hxy]
  let G'' : GameTheory.PlayerSpecificCongestionGame N E :=
    { strategies := G.strategies, strategies_nonempty := G.strategies_nonempty,
      resourceCost := c'', resourceCost_mono := hc'' }
  obtain ⟨S, hS⟩ := G''.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat
  obtain ⟨hfeas, hopt⟩ := GameTheory.PlayerSpecificCongestionGame.isPureNashEquilibrium_iff.mp hS
  dsimp only [G''] at hfeas hopt
  obtain ⟨M, hM⟩ := GameTheory.isMatroidStrategyFamily_iff.mp hmat
  refine ⟨S, isPureNashEquilibrium_iff.mpr ⟨hfeas, fun i B hB ↦ ?_⟩⟩
  rcases hpref i with hi0 | hi1
  · rcases (S i).eq_empty_or_nonempty with hSi_empty | _
    · have hcard0 : B.ncard = 0 :=
        (isMatroidStrategyFamily_ncard_eq hmat hB (hfeas i)).trans (by simp [hSi_empty])
      have hB_empty : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hcard0
      rw [hB_empty, ← hSi_empty, Function.update_eq_self]
    · have hi_ne : G.pref i ≠ 1 := by linarith
      let w : E → ℝ := fun e ↦
        (G.bottleneckCost i e ((GameTheory.playersUsing S e \ {i}).ncard + 1) : ℝ)
      have hload : ∀ (X : Set E), ∀ e ∈ X, GameTheory.congestionLoad (Function.update S i X) e =
          (GameTheory.playersUsing S e \ {i}).ncard + 1 := fun X e he ↦ by
        have hins : insert i (GameTheory.playersUsing S e) =
            insert i (GameTheory.playersUsing S e \ {i}) := by
          ext j; by_cases hji : j = i <;> simp [hji]
        rw [GameTheory.congestionLoad_def, GameTheory.playersUsing_update_of_mem he, hins,
          Set.ncard_insert_of_notMem (by simp) (Set.toFinite _)]
      have hG''_eq : ∀ X : Set E, G''.cost i (Function.update S i X) = ∑ᶠ e ∈ X, w e :=
        fun X ↦ by
          rw [GameTheory.PlayerSpecificCongestionGame.cost_def, Function.update_self]
          exact finsum_mem_congr_set fun e he ↦ by simp [G'', c'', hi_ne, w, hload X e he]
      have hG_eq : ∀ X : Set E, G.cost i (Function.update S i X) = sSup (w '' X) := fun X ↦ by
        rw [cost_def, hi0, Function.update_self]; simp only [zero_mul, zero_add, sub_zero, one_mul]
        exact congr_arg sSup (Set.image_congr fun e he ↦ by simp [w, hload X e he])
      have hSi_base : (M i).IsBase (S i) := by have h := hfeas i; rwa [hM i] at h
      have hmin : ∀ X, (M i).IsBase X → (∑ᶠ e ∈ S i, w e) ≤ ∑ᶠ e ∈ X, w e := fun X hX ↦ by
        have hle := hopt i X (by rwa [hM i])
        rwa [← Function.update_eq_self i S, hG''_eq (S i), Function.update_eq_self i S,
          hG''_eq X] at hle
      have hS_cost := hG_eq (S i); rw [Function.update_eq_self i S] at hS_cost
      rw [hS_cost, hG_eq B]
      exact matroid_sSup_le_of_finsum_le w hSi_base hmin (by rwa [hM i] at hB)
  · have hEq : ∀ T : N → Set E, G.cost i T = G''.cost i T := fun T ↦ by
      rw [cost_def, hi1, GameTheory.PlayerSpecificCongestionGame.cost_def]
      simp only [one_mul, sub_self, zero_mul, add_zero]
      exact finsum_mem_congr_set fun e _ ↦ by simp [G'', c'', hi1]
    rw [hEq S, hEq (Function.update S i B)]; exact hopt i B hB

end PlayerSpecificMixedCostCongestionGame

/-! ### Set-Functional and Weighted Mixed-Cost Games -/

/-- Congestion game with mixed and set-functional costs. -/
@[ext]
structure SetFunctionalMixedCostCongestionGame (N E : Type*) where
  /-- Feasible strategies of each player. -/ strategies : N → Set (Set E)
  /-- Each strategy space is nonempty. -/ strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Set-functional latency cost `ℓ_e : Set N → ℝ≥0`. -/ latencyCost : E → Set N → ℝ≥0
  /-- Subset monotonicity of `latencyCost`. -/ latencyCost_mono : ∀ e, Monotone (latencyCost e)
  /-- Set-functional bottleneck cost `b_e : Set N → ℝ≥0`. -/ bottleneckCost : E → Set N → ℝ≥0
  /-- Monotonicity of `bottleneckCost`. -/ bottleneckCost_mono : ∀ e, Monotone (bottleneckCost e)
  /-- Player preference parameter `α_i ∈ [0, 1]`. -/ pref : N → ℝ
  /-- Lower bound `0 ≤ α_i`. -/ pref_nonneg : ∀ i, 0 ≤ pref i
  /-- Upper bound `α_i ≤ 1`. -/ pref_le_one : ∀ i, pref i ≤ 1

namespace SetFunctionalMixedCostCongestionGame

/-- Player `i`'s mixed set-functional cost under strategy profile `S`. -/
noncomputable def cost {N E : Type*} (G : SetFunctionalMixedCostCongestionGame N E) (i : N)
    (S : N → Set E) : ℝ :=
  G.pref i * (∑ᶠ e ∈ S i, (G.latencyCost e (GameTheory.playersUsing S e) : ℝ)) +
    (1 - G.pref i) *
      sSup ((fun e ↦ (G.bottleneckCost e (GameTheory.playersUsing S e) : ℝ)) '' S i)
/-- Definitional equality for `SetFunctionalMixedCostCongestionGame.cost`. -/
theorem cost_def {N E : Type*} (G : SetFunctionalMixedCostCongestionGame N E) (i : N)
    (S : N → Set E) : G.cost i S =
      G.pref i * (∑ᶠ e ∈ S i, (G.latencyCost e (GameTheory.playersUsing S e) : ℝ)) +
        (1 - G.pref i) *
          sSup ((fun e ↦ (G.bottleneckCost e (GameTheory.playersUsing S e) : ℝ)) '' S i) := by rfl

/-- An empty strategy incurs zero set-functional mixed cost (totalized `sSup ∅ = 0`). -/
theorem cost_of_eq_empty {N E : Type*} (G : SetFunctionalMixedCostCongestionGame N E) {i : N}
    {S : N → Set E} (hSi : S i = ∅) : G.cost i S = 0 := by
  rw [cost_def, hSi]; simp

/-- Pure Nash equilibrium in a congestion game with mixed and set-functional costs. -/
def IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : SetFunctionalMixedCostCongestionGame N E) (S : N → Set E) : Prop :=
  GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S
/-- Definitional equality for `SetFunctionalMixedCostCongestionGame.IsPureNashEquilibrium`. -/
theorem isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : SetFunctionalMixedCostCongestionGame N E) (S : N → Set E) : G.IsPureNashEquilibrium S =
      GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S :=
  by rfl
@[simp, grind =] theorem isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : SetFunctionalMixedCostCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔ (∀ i, S i ∈ G.strategies i) ∧
      ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) :=
  GameTheory.isNashEquilibriumOn_iff

/-- Monotone dependence `b_e(X) = d(ℓ_e(X))` for a monotone function `d : ℝ≥0 → ℝ≥0`. -/
def HasMonotoneDependence {N E : Type*} (G : SetFunctionalMixedCostCongestionGame N E) : Prop :=
  ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e X, G.bottleneckCost e X = d (G.latencyCost e X)
/-- Definitional equality for `SetFunctionalMixedCostCongestionGame.HasMonotoneDependence`. -/
theorem hasMonotoneDependence_def {N E : Type*} (G : SetFunctionalMixedCostCongestionGame N E) :
    G.HasMonotoneDependence =
      ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e X, G.bottleneckCost e X = d (G.latencyCost e X) := by rfl
@[simp, grind =] theorem hasMonotoneDependence_iff {N E : Type*}
    {G : SetFunctionalMixedCostCongestionGame N E} : G.HasMonotoneDependence ↔
      ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e X, G.bottleneckCost e X = d (G.latencyCost e X) := by rfl

private lemma sSup_image_coe_nonneg {E : Type*} [Finite E] {B : Set E} (hne : B.Nonempty)
    (f : E → ℝ≥0) : 0 ≤ sSup ((fun e ↦ (f e : ℝ)) '' B) := by
  obtain ⟨e₀, he₀⟩ := hne
  exact (NNReal.coe_nonneg (f e₀)).trans
    (le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ he₀))

private lemma sSup_image_comp_of_monotone {E : Type*} [Finite E] {B : Set E} (hne : B.Nonempty)
    (f : E → ℝ≥0) {d : ℝ≥0 → ℝ≥0} (hd : Monotone d) :
    sSup ((fun e ↦ (d (f e) : ℝ)) '' B) =
      (d ⟨sSup ((fun e ↦ (f e : ℝ)) '' B), sSup_image_coe_nonneg hne f⟩ : ℝ) := by
  classical
  obtain ⟨eStar, heStar_fin, heStar_max⟩ := ((Set.toFinite B).toFinset).exists_max_image f
    ((Set.Finite.toFinset_nonempty (Set.toFinite B)).mpr hne)
  have heStar : eStar ∈ B := (Set.Finite.mem_toFinset _).mp heStar_fin
  have hmax : ∀ e ∈ B, f e ≤ f eStar :=
    fun e he ↦ heStar_max e ((Set.Finite.mem_toFinset _).mpr he)
  have hsup_f : sSup ((fun e ↦ (f e : ℝ)) '' B) = (f eStar : ℝ) := le_antisymm
    (csSup_le (hne.image _) fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ NNReal.coe_le_coe.mpr (hmax e he))
    (le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ heStar))
  have hsup_df : sSup ((fun e ↦ (d (f e) : ℝ)) '' B) = (d (f eStar) : ℝ) := le_antisymm
    (csSup_le (hne.image _) fun _ ⟨e, he, hEq⟩ ↦ hEq ▸ NNReal.coe_le_coe.mpr (hd (hmax e he)))
    (le_csSup (Set.toFinite _).bddAbove (Set.mem_image_of_mem _ heStar))
  have hsub : (⟨sSup ((fun e ↦ (f e : ℝ)) '' B), sSup_image_coe_nonneg hne f⟩ : ℝ≥0) = f eStar :=
    Subtype.ext hsup_f
  rw [hsup_df, hsub]

/-- Every finite matroid congestion game with mixed and set-functional costs whose cost functions
have monotone dependence possesses a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_of_isMatroidStrategyFamily {N E : Type*}
    [Finite N] [Finite E] [DecidableEq N] (G : SetFunctionalMixedCostCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies) (hmd : G.HasMonotoneDependence) :
    ∃ S, G.IsPureNashEquilibrium S := by
  obtain ⟨d, hd, hbd⟩ := hmd
  let G' : SetFunctionalCongestionGame N E :=
    { strategies := G.strategies, strategies_nonempty := G.strategies_nonempty,
      resourceCost := G.latencyCost, resourceCost_mono := G.latencyCost_mono }
  obtain ⟨S, hS⟩ := G'.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat
  obtain ⟨hfeas, hopt⟩ := SetFunctionalCongestionGame.isPureNashEquilibrium_iff.mp hS
  dsimp only [G'] at hfeas hopt
  obtain ⟨M, hM⟩ := GameTheory.isMatroidStrategyFamily_iff.mp hmat
  refine ⟨S, isPureNashEquilibrium_iff.mpr ⟨hfeas, fun i B hB ↦ ?_⟩⟩
  rcases (S i).eq_empty_or_nonempty with hSi_empty | hSi_ne
  · have hcard0 : B.ncard = 0 :=
      (isMatroidStrategyFamily_ncard_eq hmat hB (hfeas i)).trans (by simp [hSi_empty])
    have hB_empty : B = ∅ := (Set.ncard_eq_zero (Set.toFinite B)).mp hcard0
    rw [hB_empty, ← hSi_empty, Function.update_eq_self]
  · have hB_pos : 0 < B.ncard := by
      rw [isMatroidStrategyFamily_ncard_eq hmat hB (hfeas i)]
      exact (Set.ncard_pos (Set.toFinite (S i))).mpr hSi_ne
    have hBne : B.Nonempty := (Set.ncard_pos (Set.toFinite B)).mp hB_pos
    let ℓ : E → ℝ≥0 := fun e ↦ G.latencyCost e (insert i (GameTheory.playersUsing S e))
    have hlat_eq : ∀ X : Set E,
        (∑ᶠ e ∈ X, (G.latencyCost e (GameTheory.playersUsing (Function.update S i X) e) : ℝ)) =
          ∑ᶠ e ∈ X, (ℓ e : ℝ) := fun X ↦
      finsum_mem_congr_set fun e he ↦ by simp [ℓ, GameTheory.playersUsing_update_of_mem he]
    have hSi_base : (M i).IsBase (S i) := by have h := hfeas i; rwa [hM i] at h
    have hB_base : (M i).IsBase B := by rwa [hM i] at hB
    have hmin : ∀ X, (M i).IsBase X → (∑ᶠ e ∈ S i, (ℓ e : ℝ)) ≤ ∑ᶠ e ∈ X, (ℓ e : ℝ) :=
      fun X hX ↦ by
        have hle := hopt i X (by rwa [hM i])
        rw [SetFunctionalCongestionGame.cost_def, SetFunctionalCongestionGame.cost_def,
          Function.update_self] at hle
        simpa only [← hlat_eq (S i), ← hlat_eq X, Function.update_eq_self] using hle
    have hsup_ℓ := matroid_sSup_le_of_finsum_le (fun e ↦ (ℓ e : ℝ)) hSi_base hmin hB_base
    have hbot_eq : ∀ (X : Set E) (hXne : X.Nonempty),
        sSup ((fun e ↦ (G.bottleneckCost e
          (GameTheory.playersUsing (Function.update S i X) e) : ℝ)) '' X) =
          (d ⟨sSup ((fun e ↦ (ℓ e : ℝ)) '' X), sSup_image_coe_nonneg hXne ℓ⟩ : ℝ) :=
      fun X hXne ↦ by
        have himg : ((fun e ↦ (G.bottleneckCost e
            (GameTheory.playersUsing (Function.update S i X) e) : ℝ)) '' X) =
              (fun e ↦ (d (ℓ e) : ℝ)) '' X :=
          Set.image_congr fun e he ↦ by simp [hbd, ℓ, GameTheory.playersUsing_update_of_mem he]
        rw [himg, sSup_image_comp_of_monotone hXne ℓ hd]
    have hbot_S := hbot_eq (S i) hSi_ne
    rw [Function.update_eq_self i S] at hbot_S
    have hlat_S := hlat_eq (S i); rw [Function.update_eq_self i S] at hlat_S
    rw [cost_def, cost_def, Function.update_self, hlat_S, hlat_eq B, hbot_S, hbot_eq B hBne]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmin B hB_base) (G.pref_nonneg i))
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (hd (Subtype.mk_le_mk.mpr hsup_ℓ)))
        (sub_nonneg.mpr (G.pref_le_one i)))

end SetFunctionalMixedCostCongestionGame

/-- Weighted congestion game with mixed costs. -/
@[ext]
structure WeightedMixedCostCongestionGame (N E : Type*) where
  /-- Feasible strategies of each player. -/ strategies : N → Set (Set E)
  /-- Each strategy space is nonempty. -/ strategies_nonempty : ∀ i, (strategies i).Nonempty
  /-- Nonnegative player weight `w_i ∈ ℝ≥0`. -/ weight : N → ℝ≥0
  /-- Weighted latency cost `ℓ_e : ℝ≥0 → ℝ≥0`. -/ latencyCost : E → ℝ≥0 → ℝ≥0
  /-- Monotonicity of `latencyCost`. -/ latencyCost_mono : ∀ e, Monotone (latencyCost e)
  /-- Weighted bottleneck cost `b_e : ℝ≥0 → ℝ≥0`. -/ bottleneckCost : E → ℝ≥0 → ℝ≥0
  /-- Monotonicity of `bottleneckCost`. -/ bottleneckCost_mono : ∀ e, Monotone (bottleneckCost e)
  /-- Player preference parameter `α_i ∈ [0, 1]`. -/ pref : N → ℝ
  /-- Lower bound `0 ≤ α_i`. -/ pref_nonneg : ∀ i, 0 ≤ pref i
  /-- Upper bound `α_i ≤ 1`. -/ pref_le_one : ∀ i, pref i ≤ 1

namespace WeightedMixedCostCongestionGame

/-- Player `i`'s weighted mixed cost under strategy profile `S`. -/
noncomputable def cost {N E : Type*} (G : WeightedMixedCostCongestionGame N E) (i : N)
    (S : N → Set E) : ℝ :=
  G.pref i * (∑ᶠ e ∈ S i, (G.latencyCost e
      (GameTheory.totalPlayerWeight G.weight (GameTheory.playersUsing S e)) : ℝ)) +
    (1 - G.pref i) * sSup ((fun e ↦ (G.bottleneckCost e
      (GameTheory.totalPlayerWeight G.weight (GameTheory.playersUsing S e)) : ℝ)) '' S i)
/-- Definitional equality for `WeightedMixedCostCongestionGame.cost`. -/
theorem cost_def {N E : Type*} (G : WeightedMixedCostCongestionGame N E) (i : N)
    (S : N → Set E) : G.cost i S = G.pref i * (∑ᶠ e ∈ S i, (G.latencyCost e
        (GameTheory.totalPlayerWeight G.weight (GameTheory.playersUsing S e)) : ℝ)) +
      (1 - G.pref i) * sSup ((fun e ↦ (G.bottleneckCost e
        (GameTheory.totalPlayerWeight G.weight (GameTheory.playersUsing S e)) : ℝ)) '' S i) := by
  rfl

/-- An empty strategy incurs zero weighted mixed cost (totalized `sSup ∅ = 0`). -/
theorem cost_of_eq_empty {N E : Type*} (G : WeightedMixedCostCongestionGame N E) {i : N}
    {S : N → Set E} (hSi : S i = ∅) : G.cost i S = 0 := by
  rw [cost_def, hSi]; simp

/-- Pure Nash equilibrium in a weighted congestion game with mixed costs. -/
def IsPureNashEquilibrium {N E : Type*} [DecidableEq N]
    (G : WeightedMixedCostCongestionGame N E) (S : N → Set E) : Prop :=
  GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S
/-- Definitional equality for `WeightedMixedCostCongestionGame.IsPureNashEquilibrium`. -/
theorem isPureNashEquilibrium_def {N E : Type*} [DecidableEq N]
    (G : WeightedMixedCostCongestionGame N E) (S : N → Set E) : G.IsPureNashEquilibrium S =
      GameTheory.IsNashEquilibriumOn G.strategies (fun i x ↦ OrderDual.toDual (G.cost i x)) S :=
  by rfl
@[simp, grind =] theorem isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : WeightedMixedCostCongestionGame N E} {S : N → Set E} :
    G.IsPureNashEquilibrium S ↔ (∀ i, S i ∈ G.strategies i) ∧
      ∀ i, ∀ B ∈ G.strategies i, G.cost i S ≤ G.cost i (Function.update S i B) :=
  GameTheory.isNashEquilibriumOn_iff

/-- Monotone dependence `b_e(w) = d(ℓ_e(w))` for weighted mixed-cost games. -/
def HasMonotoneDependence {N E : Type*} (G : WeightedMixedCostCongestionGame N E) : Prop :=
  ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e w, G.bottleneckCost e w = d (G.latencyCost e w)
/-- Definitional equality for `WeightedMixedCostCongestionGame.HasMonotoneDependence`. -/
theorem hasMonotoneDependence_def {N E : Type*} (G : WeightedMixedCostCongestionGame N E) :
    G.HasMonotoneDependence =
      ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e w, G.bottleneckCost e w = d (G.latencyCost e w) := by rfl
@[simp, grind =] theorem hasMonotoneDependence_iff {N E : Type*}
    {G : WeightedMixedCostCongestionGame N E} : G.HasMonotoneDependence ↔
      ∃ d : ℝ≥0 → ℝ≥0, Monotone d ∧ ∀ e w, G.bottleneckCost e w = d (G.latencyCost e w) := by rfl

/-- Canonical player-weight reduction embedding a `WeightedMixedCostCongestionGame` into
`SetFunctionalMixedCostCongestionGame`. -/
noncomputable def toSetFunctional {N E : Type*} [Finite N]
    (G : WeightedMixedCostCongestionGame N E) : SetFunctionalMixedCostCongestionGame N E :=
  { strategies := G.strategies, strategies_nonempty := G.strategies_nonempty,
    latencyCost := fun e X ↦ G.latencyCost e (GameTheory.totalPlayerWeight G.weight X),
    latencyCost_mono := fun e ↦
      (G.latencyCost_mono e).comp (GameTheory.totalPlayerWeight_mono G.weight),
    bottleneckCost := fun e X ↦ G.bottleneckCost e (GameTheory.totalPlayerWeight G.weight X),
    bottleneckCost_mono := fun e ↦
      (G.bottleneckCost_mono e).comp (GameTheory.totalPlayerWeight_mono G.weight),
    pref := G.pref, pref_nonneg := G.pref_nonneg, pref_le_one := G.pref_le_one }
@[simp, grind =] theorem toSetFunctional_strategies {N E : Type*} [Finite N]
    (G : WeightedMixedCostCongestionGame N E) : G.toSetFunctional.strategies = G.strategies := by
  rfl
@[simp, grind =] theorem toSetFunctional_cost {N E : Type*} [Finite N]
    (G : WeightedMixedCostCongestionGame N E) (i : N) (S : N → Set E) :
    G.toSetFunctional.cost i S = G.cost i S := by rfl
/-- Pure Nash equilibria of `G.toSetFunctional` coincide with those of `G`. -/
theorem toSetFunctional_isPureNashEquilibrium_iff {N E : Type*} [Finite N] [DecidableEq N]
    {G : WeightedMixedCostCongestionGame N E} {S : N → Set E} :
    G.toSetFunctional.IsPureNashEquilibrium S ↔ G.IsPureNashEquilibrium S := by
  simp [SetFunctionalMixedCostCongestionGame.isPureNashEquilibrium_iff, isPureNashEquilibrium_iff]
/-- `HasMonotoneDependence` is preserved by `WeightedMixedCostCongestionGame.toSetFunctional`. -/
theorem HasMonotoneDependence.toSetFunctional {N E : Type*} [Finite N]
    {G : WeightedMixedCostCongestionGame N E} (hmd : G.HasMonotoneDependence) :
    G.toSetFunctional.HasMonotoneDependence := by
  obtain ⟨d, hd, hEq⟩ := hmd
  exact ⟨d, hd, fun e X ↦ hEq e (GameTheory.totalPlayerWeight G.weight X)⟩

/-- Every finite weighted matroid congestion game with mixed costs and monotone dependence possesses
a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_of_isMatroidStrategyFamily {N E : Type*}
    [Finite N] [Finite E] [DecidableEq N] (G : WeightedMixedCostCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies) (hmd : G.HasMonotoneDependence) :
    ∃ S, G.IsPureNashEquilibrium S := by
  obtain ⟨S, hS⟩ := G.toSetFunctional.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    hmat hmd.toSetFunctional
  exact ⟨S, G.toSetFunctional_isPureNashEquilibrium_iff.mp hS⟩

end WeightedMixedCostCongestionGame

namespace MixedCostCongestionGame

/-- Canonical embedding into `PlayerSpecificMixedCostCongestionGame`. -/
def toPlayerSpecific {N E : Type*} (G : MixedCostCongestionGame N E) :
    PlayerSpecificMixedCostCongestionGame N E :=
  { strategies := G.strategies, strategies_nonempty := G.strategies_nonempty,
    latencyCost := fun _ e x ↦ G.latencyCost e x,
    latencyCost_mono := fun _ e ↦ G.latencyCost_mono e,
    bottleneckCost := fun _ e x ↦ G.bottleneckCost e x,
    bottleneckCost_mono := fun _ e ↦ G.bottleneckCost_mono e,
    pref := G.pref, pref_nonneg := G.pref_nonneg, pref_le_one := G.pref_le_one }
@[simp, grind =] theorem toPlayerSpecific_strategies {N E : Type*}
    (G : MixedCostCongestionGame N E) : G.toPlayerSpecific.strategies = G.strategies := by rfl
@[simp, grind =] theorem toPlayerSpecific_cost {N E : Type*} (G : MixedCostCongestionGame N E)
    (i : N) (S : N → Set E) : G.toPlayerSpecific.cost i S = G.cost i S := by rfl
/-- Pure Nash equilibria of `G.toPlayerSpecific` coincide with those of `G`. -/
theorem toPlayerSpecific_isPureNashEquilibrium_iff {N E : Type*} [DecidableEq N]
    {G : MixedCostCongestionGame N E} {S : N → Set E} :
    G.toPlayerSpecific.IsPureNashEquilibrium S ↔ G.IsPureNashEquilibrium S := by
  simp [PlayerSpecificMixedCostCongestionGame.isPureNashEquilibrium_iff,
    isPureNashEquilibrium_iff]

/-- Canonical embedding into `SetFunctionalMixedCostCongestionGame`. -/
noncomputable def toSetFunctional {N E : Type*} [Finite N]
    (G : MixedCostCongestionGame N E) : SetFunctionalMixedCostCongestionGame N E :=
  { strategies := G.strategies, strategies_nonempty := G.strategies_nonempty,
    latencyCost := fun e X ↦ G.latencyCost e X.ncard,
    latencyCost_mono := fun e _ Y hXY ↦
      G.latencyCost_mono e (Set.ncard_le_ncard hXY (Set.toFinite Y)),
    bottleneckCost := fun e X ↦ G.bottleneckCost e X.ncard,
    bottleneckCost_mono := fun e _ Y hXY ↦
      G.bottleneckCost_mono e (Set.ncard_le_ncard hXY (Set.toFinite Y)),
    pref := G.pref, pref_nonneg := G.pref_nonneg, pref_le_one := G.pref_le_one }
@[simp, grind =] theorem toSetFunctional_strategies {N E : Type*} [Finite N]
    (G : MixedCostCongestionGame N E) : G.toSetFunctional.strategies = G.strategies := by rfl
@[simp, grind =] theorem toSetFunctional_cost {N E : Type*} [Finite N]
    (G : MixedCostCongestionGame N E) (i : N) (S : N → Set E) :
    G.toSetFunctional.cost i S = G.cost i S := by
  simp only [SetFunctionalMixedCostCongestionGame.cost_def, cost_def, toSetFunctional,
    GameTheory.congestionLoad_def]
/-- Pure Nash equilibria of `G.toSetFunctional` coincide with those of `G`. -/
theorem toSetFunctional_isPureNashEquilibrium_iff {N E : Type*} [Finite N] [DecidableEq N]
    {G : MixedCostCongestionGame N E} {S : N → Set E} :
    G.toSetFunctional.IsPureNashEquilibrium S ↔ G.IsPureNashEquilibrium S := by
  simp [SetFunctionalMixedCostCongestionGame.isPureNashEquilibrium_iff, isPureNashEquilibrium_iff]
/-- `HasMonotoneDependence` is preserved by `MixedCostCongestionGame.toSetFunctional`. -/
theorem HasMonotoneDependence.toSetFunctional {N E : Type*} [Finite N]
    {G : MixedCostCongestionGame N E} (hmd : G.HasMonotoneDependence) :
    G.toSetFunctional.HasMonotoneDependence := by
  obtain ⟨d, hd, hEq⟩ := hmd; exact ⟨d, hd, fun e X ↦ hEq e X.ncard⟩

/-- Every finite singleton congestion game with mixed costs possesses a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_of_isSingletonStrategyFamily {N E : Type*}
    [Finite N] [Finite E] [DecidableEq N] (G : MixedCostCongestionGame N E)
    (hsing : GameTheory.IsSingletonStrategyFamily G.strategies) :
    ∃ S, G.IsPureNashEquilibrium S := by
  obtain ⟨S, hS⟩ :=
    G.toPlayerSpecific.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily hsing
  exact ⟨S, G.toPlayerSpecific_isPureNashEquilibrium_iff.mp hS⟩

/-- Every finite matroid congestion game with mixed costs and `{0, 1}`-valued player preferences
possesses a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_pref_zero_or_one {N E : Type*}
    [Finite N] [Finite E] [DecidableEq N] (G : MixedCostCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies)
    (hpref : ∀ i, G.pref i = 0 ∨ G.pref i = 1) : ∃ S, G.IsPureNashEquilibrium S := by
  let Gps := G.toPlayerSpecific
  obtain ⟨S, hS⟩ :=
    Gps.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_pref_zero_or_one hmat hpref
  exact ⟨S, G.toPlayerSpecific_isPureNashEquilibrium_iff.mp hS⟩

/-- Every finite matroid congestion game with mixed costs whose cost functions have monotone
dependence possesses a pure Nash equilibrium. -/
theorem exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_hasMonotoneDependence
    {N E : Type*} [Finite N] [Finite E] [DecidableEq N] (G : MixedCostCongestionGame N E)
    (hmat : GameTheory.IsMatroidStrategyFamily G.strategies) (hmd : G.HasMonotoneDependence) :
    ∃ S, G.IsPureNashEquilibrium S := by
  let Gsf := G.toSetFunctional
  obtain ⟨S, hS⟩ :=
    Gsf.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat hmd.toSetFunctional
  exact ⟨S, G.toSetFunctional_isPureNashEquilibrium_iff.mp hS⟩

end MixedCostCongestionGame

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

private lemma unif24_isMatroidStrategyFamily :
    GameTheory.IsMatroidStrategyFamily (fun _ : Fin 2 ↦ {B | (Matroid.unif 2 4).IsBase B}) :=
  GameTheory.isMatroidStrategyFamily_iff.mpr ⟨fun _ ↦ Matroid.unif 2 4, fun _ ↦ rfl⟩

private lemma unif24_ncard {B : Set (Fin 4)} (hB : (Matroid.unif 2 4).IsBase B) :
    B.ncard = 2 := by rw [hB.ncard_eq_rank, Matroid.unif_rank_eq]; decide

/-- Non-vacuity witness for player-specific singleton mixed-cost equilibrium: a two-player
four-resource player-specific singleton mixed-cost game with interior preferences `![1/3, 2/3]`
and distinct player-specific costs. -/
theorem exists_nontrivial_playerSpecificSingletonMixedCostGame_isPureNashEquilibrium :
    ∃ (G : PlayerSpecificMixedCostCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      GameTheory.IsSingletonStrategyFamily G.strategies ∧
        0 < G.pref 0 ∧ G.pref 0 < 1 ∧ 0 < G.pref 1 ∧ G.pref 1 < 1 ∧
        G.latencyCost 0 ≠ G.latencyCost 1 ∧ G.IsPureNashEquilibrium S := by
  have hsing : GameTheory.IsSingletonStrategyFamily
      (fun _ : Fin 2 ↦ {B : Set (Fin 4) | B.ncard = 1}) :=
    GameTheory.isSingletonStrategyFamily_iff.mpr
      ⟨fun _ ↦ ⟨{0}, Set.ncard_singleton 0⟩, fun _ _ hB ↦ hB⟩
  let G : PlayerSpecificMixedCostCongestionGame (Fin 2) (Fin 4) :=
    { strategies := fun _ ↦ {B : Set (Fin 4) | B.ncard = 1},
      strategies_nonempty := fun _ ↦ ⟨{0}, Set.ncard_singleton 0⟩,
      latencyCost := fun i e k ↦ if i = 0 then (e.1 + 1 : ℝ≥0) * (k : ℝ≥0) else (2 * k + 1 : ℝ≥0),
      latencyCost_mono := fun i _ _ _ hxy ↦ by by_cases hi : i = 0 <;> simp [hi, hxy],
      bottleneckCost := fun i _ k ↦ if i = 0 then (k + 2 : ℝ≥0) else (3 * k + 1 : ℝ≥0),
      bottleneckCost_mono := fun i _ _ _ hxy ↦ by by_cases hi : i = 0 <;> simp [hi, hxy],
      pref := ![1 / 3, 2 / 3], pref_nonneg := fun i ↦ by fin_cases i <;> norm_num,
      pref_le_one := fun i ↦ by fin_cases i <;> norm_num }
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium_of_isSingletonStrategyFamily hsing
  refine ⟨G, S, hsing, by norm_num [G], by norm_num [G], by norm_num [G], by norm_num [G],
    fun hEq ↦ ?_, hS⟩
  have h0 := congr_fun (congr_fun hEq 0) 0; simp [G] at h0

/-- Non-vacuity witness for player-specific matroid mixed-cost equilibrium with `{0, 1}`
preferences: a two-player four-resource game on `U_{2, 4}` with mixed `{0, 1}` preferences
`![0, 1]` and distinct costs. -/
theorem exists_nontrivial_playerSpecificMatroidMixedCostGame_pref_zero_or_one :
    ∃ (G : PlayerSpecificMixedCostCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      GameTheory.IsMatroidStrategyFamily G.strategies ∧
        (∀ i, ∀ B ∈ G.strategies i, B.ncard = 2) ∧
        (∀ i, G.pref i = 0 ∨ G.pref i = 1) ∧ G.pref 0 = 0 ∧ G.pref 1 = 1 ∧
        G.latencyCost 0 ≠ G.latencyCost 1 ∧ G.IsPureNashEquilibrium S := by
  let G : PlayerSpecificMixedCostCongestionGame (Fin 2) (Fin 4) :=
    { strategies := fun _ ↦ {B | (Matroid.unif 2 4).IsBase B},
      strategies_nonempty := unif24_isMatroidStrategyFamily.strategies_nonempty,
      latencyCost := fun i _ k ↦ if i = 0 then (k : ℝ≥0) else (2 * k + 1 : ℝ≥0),
      latencyCost_mono := fun i _ _ _ hxy ↦ by by_cases hi : i = 0 <;> simp [hi, hxy],
      bottleneckCost := fun i e k ↦
        if i = 0 then (e.1 + 1 : ℝ≥0) * (k : ℝ≥0) + 1 else (k + 3 : ℝ≥0),
      bottleneckCost_mono := fun i _ _ _ hxy ↦ by by_cases hi : i = 0 <;> simp [hi, hxy],
      pref := ![0, 1], pref_nonneg := fun i ↦ by fin_cases i <;> norm_num,
      pref_le_one := fun i ↦ by fin_cases i <;> norm_num }
  have hpref : ∀ i, G.pref i = 0 ∨ G.pref i = 1 := fun i ↦ by fin_cases i <;> simp [G]
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_pref_zero_or_one
    unif24_isMatroidStrategyFamily hpref
  refine ⟨G, S, unif24_isMatroidStrategyFamily, fun _ _ hB ↦ unif24_ncard hB, hpref, rfl, rfl,
    fun hEq ↦ ?_, hS⟩
  have h0 := congr_fun (congr_fun hEq 0) 0; simp [G] at h0

/-- Non-vacuity witness for set-functional matroid mixed-cost equilibrium with monotone dependence:
a two-player four-resource game on `U_{2, 4}` with interior preferences `![1/4, 3/4]`,
player-asymmetric set-functional costs, and nonlinear monotone dependence `d x = x ^ 2 + 1`. -/
theorem exists_nontrivial_setFunctionalMatroidMixedCostGame_isPureNashEquilibrium :
    ∃ (G : SetFunctionalMixedCostCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
      GameTheory.IsMatroidStrategyFamily G.strategies ∧
        (∀ i, ∀ B ∈ G.strategies i, B.ncard = 2) ∧ G.HasMonotoneDependence ∧
        0 < G.pref 0 ∧ G.pref 0 < 1 ∧ 0 < G.pref 1 ∧ G.pref 1 < 1 ∧
        G.latencyCost 0 {0} ≠ G.latencyCost 0 {1} ∧ G.IsPureNashEquilibrium S := by
  let w : Fin 2 → ℝ≥0 := ![1, 2]
  let d : ℝ≥0 → ℝ≥0 := fun x ↦ x ^ 2 + 1
  have hd : Monotone d := fun _ _ hxy ↦ add_le_add_left (pow_le_pow_left' hxy 2) 1
  let ℓ : Fin 4 → Set (Fin 2) → ℝ≥0 :=
    fun e X ↦ (e.1 + 1 : ℝ≥0) * GameTheory.totalPlayerWeight w X
  have hℓ : ∀ e, Monotone (ℓ e) := fun e _ _ hXY ↦
    mul_le_mul_of_nonneg_left (GameTheory.totalPlayerWeight_mono w hXY) zero_le
  let G : SetFunctionalMixedCostCongestionGame (Fin 2) (Fin 4) :=
    { strategies := fun _ ↦ {B | (Matroid.unif 2 4).IsBase B},
      strategies_nonempty := unif24_isMatroidStrategyFamily.strategies_nonempty,
      latencyCost := ℓ, latencyCost_mono := hℓ,
      bottleneckCost := fun e X ↦ d (ℓ e X), bottleneckCost_mono := fun e ↦ hd.comp (hℓ e),
      pref := ![1 / 4, 3 / 4], pref_nonneg := fun i ↦ by fin_cases i <;> norm_num,
      pref_le_one := fun i ↦ by fin_cases i <;> norm_num }
  have hmd : G.HasMonotoneDependence := ⟨d, hd, fun _ _ ↦ rfl⟩
  obtain ⟨S, hS⟩ := G.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily
    unif24_isMatroidStrategyFamily hmd
  refine ⟨G, S, unif24_isMatroidStrategyFamily, fun _ _ hB ↦ unif24_ncard hB, hmd,
    by norm_num [G], by norm_num [G], by norm_num [G], by norm_num [G], ?_, hS⟩
  simp [G, ℓ, w, GameTheory.totalPlayerWeight_def]

/-- Rank-0 matroid boundary witness: both `PlayerSpecificMixedCostCongestionGame` (case (ii)) and
`SetFunctionalMixedCostCongestionGame` (Theorem 4.2) admit pure Nash equilibria when strategy
spaces are the rank-0 loopy matroid `Matroid.loopyOn Set.univ` (`∅` is a feasible strategy), even
with `d 0 > 0`. -/
theorem exists_rankZero_mixedCost_matroid_isPureNashEquilibrium :
    (∃ (G : PlayerSpecificMixedCostCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
        GameTheory.IsMatroidStrategyFamily G.strategies ∧
        (∀ i, ∅ ∈ G.strategies i) ∧ (∀ i, G.pref i = 0 ∨ G.pref i = 1) ∧
        G.IsPureNashEquilibrium S) ∧
    (∃ (G : SetFunctionalMixedCostCongestionGame (Fin 2) (Fin 4)) (S : Fin 2 → Set (Fin 4)),
        GameTheory.IsMatroidStrategyFamily G.strategies ∧
        (∀ i, ∅ ∈ G.strategies i) ∧ G.HasMonotoneDependence ∧
        0 < G.bottleneckCost 0 ∅ ∧ G.IsPureNashEquilibrium S) := by
  let loopy := Matroid.loopyOn (Set.univ : Set (Fin 4))
  have hmat : GameTheory.IsMatroidStrategyFamily
      (fun _ : Fin 2 ↦ {B : Set (Fin 4) | loopy.IsBase B}) :=
    GameTheory.isMatroidStrategyFamily_iff.mpr ⟨fun _ ↦ loopy, fun _ ↦ rfl⟩
  have hempty : ∀ _ : Fin 2, (∅ : Set (Fin 4)) ∈ {B : Set (Fin 4) | loopy.IsBase B} :=
    fun _ ↦ by simp [loopy]
  let Gps : PlayerSpecificMixedCostCongestionGame (Fin 2) (Fin 4) :=
    { strategies := fun _ ↦ {B : Set (Fin 4) | loopy.IsBase B},
      strategies_nonempty := fun _ ↦ ⟨∅, hempty 0⟩,
      latencyCost := fun _ _ k ↦ (k : ℝ≥0),
      latencyCost_mono := fun _ _ _ _ hxy ↦ Nat.cast_le.mpr hxy,
      bottleneckCost := fun _ _ k ↦ (k + 1 : ℝ≥0),
      bottleneckCost_mono := fun _ _ _ _ hxy ↦ by simp [hxy],
      pref := ![0, 1], pref_nonneg := fun i ↦ by fin_cases i <;> norm_num,
      pref_le_one := fun i ↦ by fin_cases i <;> norm_num }
  have hpref : ∀ i, Gps.pref i = 0 ∨ Gps.pref i = 1 := fun i ↦ by fin_cases i <;> simp [Gps]
  obtain ⟨Sps, hSps⟩ :=
    Gps.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily_of_pref_zero_or_one hmat hpref
  let d : ℝ≥0 → ℝ≥0 := fun x ↦ x + 1
  have hd : Monotone d := fun _ _ hxy ↦ add_le_add_left hxy 1
  let Gsf : SetFunctionalMixedCostCongestionGame (Fin 2) (Fin 4) :=
    { strategies := fun _ ↦ {B : Set (Fin 4) | loopy.IsBase B},
      strategies_nonempty := fun _ ↦ ⟨∅, hempty 0⟩,
      latencyCost := fun _ X ↦ (X.ncard : ℝ≥0),
      latencyCost_mono := fun _ _ Y hXY ↦
        Nat.cast_le.mpr (Set.ncard_le_ncard hXY (Set.toFinite Y)),
      bottleneckCost := fun _ X ↦ d (X.ncard : ℝ≥0),
      bottleneckCost_mono := fun _ _ Y hXY ↦
        hd (Nat.cast_le.mpr (Set.ncard_le_ncard hXY (Set.toFinite Y))),
      pref := ![1 / 4, 3 / 4], pref_nonneg := fun i ↦ by fin_cases i <;> norm_num,
      pref_le_one := fun i ↦ by fin_cases i <;> norm_num }
  have hmd : Gsf.HasMonotoneDependence := ⟨d, hd, fun _ _ ↦ rfl⟩
  obtain ⟨Ssf, hSsf⟩ := Gsf.exists_isPureNashEquilibrium_of_isMatroidStrategyFamily hmat hmd
  exact ⟨⟨Gps, Sps, hmat, hempty, hpref, hSps⟩,
    ⟨Gsf, Ssf, hmat, hempty, hmd, by simp [Gsf, d], hSsf⟩⟩

end Papers.arxiv_2401_03861
