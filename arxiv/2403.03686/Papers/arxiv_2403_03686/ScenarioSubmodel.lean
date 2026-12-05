module

/- Source paper attribution (adapted work):
   Adapted from: Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta,
   "A methodology for the Cross-dock Door Platforms design under uncertainty",
   arXiv:2403.03686 (v1), https://arxiv.org/abs/2403.03686v1.
   Copyright (c) 2024 Laureano F. Escudero, M. Araceli Garín, and Aitziber Unzueta.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
   https://creativecommons.org/licenses/by/4.0/
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Provided without warranties (CC BY 4.0 Section 5 disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.StochasticProgramming.ClusterRelaxation
public import Papers.arxiv_2403_03686.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lazy Heuristic Scenario Submodels and Active-Door Pruning (`CDDP-TS`)

This module formalizes the Lazy Heuristic (`LH`) upper-bound submodels and Step 3 active-door
pruning for the two-stage stochastic Cross-dock Door Design Problem (`CDDP-TS`):

1. **Basic-capacity completion**: lifting any capacity-level assignment `(kStrip, kStack)` to a
   binary first-stage design `designOfLevels`, extracting the unique installed level or falling
   back to basic capacity (`completedStripLevel`, `completedStackLevel`, specialized to level `0`
   on `Fin (n + 1)`), and characterizing exact first-stage costs, capacities, and feasibility.
2. **Independent scenario $\omega$-submodels**: defining scenario-level feasibility
   `CrossDockProblem.IsScenarioSubmodelFeasible`, feasible sets, and optimal recourse values
   $z_2^\omega$ (`CrossDockProblem.scenarioSubmodelOptVal`); proving exact equivalence with
   second-stage feasibility under `designOfLevels`; proving nonemptiness via
   `allOutsourcingScenario`, finiteness, attainment of $z_2^\omega$, exact fixed-first-stage
   scenario separability via
   `Optimization.isMinOn_twoStageRecourseObj_fixed_of_forall_isMinOn` and
   `Optimization.twoStageRecourse_sInf_fixed_eq`, and door-capacity monotonicity of $z_2^\omega$.
3. **Active-door pruning and primal upper bounds**: defining used strip/stack door sets
   (`usedStripDoors`, `usedStackDoors`), cluster-restricted active door sets
   (`usedClusterStripDoors`, `usedClusterStackDoors`), the pruned first-stage design
   `prunedFirstStage`, infrastructure cost $z_1^c$ (`CrossDockProblem.prunedInfraCost`), and total
   cost $z^c$ (`CrossDockProblem.prunedTotalCost`); proving full `CDDP-TS` feasibility of the
   pruned decision, infrastructure-cost reduction under nonnegative installation costs, and valid
   primal upper bounds $z^* \le z^c$.

## Main declarations

- **Basic-capacity completion**: `designOfLevels`, `sum_designOfLevels_α`, `sum_designOfLevels_β`,
  `sum_mul_designOfLevels_α`, `sum_mul_designOfLevels_β`,
  `CrossDockProblem.firstStageCost_designOfLevels`,
  `CrossDockProblem.isFirstStageFeasible_designOfLevels_iff`, `completedStripLevel`,
  `completedStackLevel`, `CrossDockProblem.completedStripLevel_eq_of_eq_one`,
  `CrossDockProblem.completedStripLevel_eq_fallback_of_forall_zero`,
  `CrossDockProblem.completedStackLevel_eq_of_eq_one`,
  `CrossDockProblem.completedStackLevel_eq_fallback_of_forall_zero`, `completedStripLevelZero`,
  `completedStackLevelZero`, `completedDesign`.
- **Scenario $\omega$-submodels**: `CrossDockProblem.HasNonnegNetCapacities`,
  `CrossDockProblem.IsScenarioSubmodelFeasible`,
  `CrossDockProblem.isScenarioSubmodelFeasible_iff_isSecondStageFeasible`,
  `CrossDockProblem.scenarioSubmodelFeasibleSet`, `CrossDockProblem.scenarioSubmodelOptVal`,
  `CrossDockProblem.isScenarioSubmodelFeasible_allOutsourcingScenario`,
  `CrossDockProblem.scenarioSubmodelFeasibleSet_nonempty`,
  `CrossDockProblem.scenarioSubmodelFeasibleSet_finite`,
  `CrossDockProblem.bddBelow_scenarioSubmodel_image`,
  `CrossDockProblem.exists_scenarioSubmodel_optimal`,
  `CrossDockProblem.isMinOn_cddpObj_fixed_of_forall_isMinOn`,
  `CrossDockProblem.cddpObj_fixed_sInf_eq`,
  `CrossDockProblem.cddpOptVal_le_designOfLevels_add_expectedOptVal`,
  `CrossDockProblem.scenarioSubmodelFeasibleSet_mono`,
  `CrossDockProblem.scenarioSubmodelOptVal_antitone`.
- **Active-door pruning & primal upper bounds**: `usedStripDoors`, `usedStackDoors`,
  `usedClusterStripDoors`, `usedClusterStackDoors`, `usedClusterStripDoors_eq_of_subset`,
  `usedClusterStackDoors_eq_of_subset`, `prunedFirstStage`, `CrossDockProblem.prunedInfraCost`,
  `CrossDockProblem.prunedTotalCost`, `CrossDockProblem.firstStageCost_prunedFirstStage`,
  `CrossDockProblem.prunedInfraCost_le_designOfLevels`,
  `CrossDockProblem.isCDDPFeasible_prunedDecision`, `CrossDockProblem.cddpObj_prunedDecision`,
  `CrossDockProblem.cddpOptVal_le_prunedTotalCost`,
  `CrossDockProblem.cddpOptVal_le_prunedInfraCost_add_expectedOptVal`,
  `erratum_completedDesign_violates_cover_when_iBar_lt_card`.

## Source correspondence

Corresponds to Section 4.3, `\eqref{h-omega}` (`\eqref{h1}`, `\eqref{h7}`,
`\eqref{h10}`), and Section 5 Step 3 (`\eqref{z_1}`–`\eqref{z-c}`) of `arXiv:2403.03686v1`.

## Formalization Notes

See `README.md#formalization-notes` (Item 2): basic-capacity completion across all candidate
doors satisfies first-stage cover bounds `\eqref{Q2}`, `\eqref{Q5}` if and only if
$|\mathcal{I}| \le \overline{I}$ and $|\mathcal{J}| \le \overline{J}$
(`isFirstStageFeasible_designOfLevels_iff`,
`erratum_completedDesign_violates_cover_when_iBar_lt_card`), and Step 3 active-door pruning
requires $|\hat{\mathcal{I}}^c| \le \overline{I}$ and $|\hat{\mathcal{J}}^c| \le \overline{J}$
(`isCDDPFeasible_prunedDecision`). Standing domain assumption `HasNonnegNetCapacities` is stated
explicitly on scenario $\omega$-submodel nonemptiness and attainment theorems.
-/

@[expose] public section

namespace Papers.arxiv_2403_03686

open Optimization

/-! ### 1. Lazy heuristic basic-capacity completion -/

section BasicCapacityCompletion

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

/-- First-stage binary design installing exactly capacity level `kStrip i` on every strip door `i`
and capacity level `kStack j` on every stack door `j`. -/
noncomputable def designOfLevels (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j) :
    FirstStageDesign I J KStrip KStack where
  α := fun i k ↦ @ite ℝ (k = kStrip i) (Classical.propDecidable _) 1 0
  β := fun j k ↦ @ite ℝ (k = kStack j) (Classical.propDecidable _) 1 0

lemma designOfLevels_α_def (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (i : I) (k : KStrip i) :
    (designOfLevels kStrip kStack).α i k =
      @ite ℝ (k = kStrip i) (Classical.propDecidable _) 1 0 := rfl

lemma designOfLevels_β_def (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (j : J) (k : KStack j) :
    (designOfLevels kStrip kStack).β j k =
      @ite ℝ (k = kStack j) (Classical.propDecidable _) 1 0 := rfl

@[simp, grind =] lemma designOfLevels_α_self (kStrip : ∀ i : I, KStrip i)
    (kStack : ∀ j : J, KStack j) (i : I) :
    (designOfLevels kStrip kStack).α i (kStrip i) = 1 := by
  simp [designOfLevels_α_def]

lemma designOfLevels_α_of_ne (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (i : I) {k : KStrip i} (hk : k ≠ kStrip i) :
    (designOfLevels kStrip kStack).α i k = 0 := by
  simp [designOfLevels_α_def, hk]

@[simp, grind =] lemma designOfLevels_β_self (kStrip : ∀ i : I, KStrip i)
    (kStack : ∀ j : J, KStack j) (j : J) :
    (designOfLevels kStrip kStack).β j (kStack j) = 1 := by
  simp [designOfLevels_β_def]

lemma designOfLevels_β_of_ne (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (j : J) {k : KStack j} (hk : k ≠ kStack j) :
    (designOfLevels kStrip kStack).β j k = 0 := by
  simp [designOfLevels_β_def, hk]

/-- Every strip-door coordinate of `designOfLevels kStrip kStack` is binary. -/
theorem isBinary_designOfLevels_α (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (i : I) (k : KStrip i) :
    IsBinary ((designOfLevels kStrip kStack).α i k) := by
  by_cases hk : k = kStrip i
  · subst hk; rw [designOfLevels_α_self]; exact isBinary_one
  · rw [designOfLevels_α_of_ne kStrip kStack i hk]; exact isBinary_zero

/-- Every stack-door coordinate of `designOfLevels kStrip kStack` is binary. -/
theorem isBinary_designOfLevels_β (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (j : J) (k : KStack j) :
    IsBinary ((designOfLevels kStrip kStack).β j k) := by
  by_cases hk : k = kStack j
  · subst hk; rw [designOfLevels_β_self]; exact isBinary_one
  · rw [designOfLevels_β_of_ne kStrip kStack j hk]; exact isBinary_zero

/-- Selecting a single level `kStrip i` gives strip clique sum `1`. -/
theorem sum_designOfLevels_α (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (i : I) [Fintype (KStrip i)] :
    ∑ k : KStrip i, (designOfLevels kStrip kStack).α i k = 1 := by
  classical
  rw [Finset.sum_eq_single (kStrip i)]
  · exact designOfLevels_α_self kStrip kStack i
  · intro k _ hk; exact designOfLevels_α_of_ne kStrip kStack i hk
  · intro h; exact absurd (Finset.mem_univ (kStrip i)) h

/-- Selecting a single level `kStack j` gives stack clique sum `1`. -/
theorem sum_designOfLevels_β (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (j : J) [Fintype (KStack j)] :
    ∑ k : KStack j, (designOfLevels kStrip kStack).β j k = 1 := by
  classical
  rw [Finset.sum_eq_single (kStack j)]
  · exact designOfLevels_β_self kStrip kStack j
  · intro k _ hk; exact designOfLevels_β_of_ne kStrip kStack j hk
  · intro h; exact absurd (Finset.mem_univ (kStack j)) h

/-- Summing `f k * (designOfLevels kStrip kStack).α i k` picks out `f (kStrip i)`. -/
theorem sum_mul_designOfLevels_α (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (i : I) [Fintype (KStrip i)] (f : KStrip i → ℝ) :
    ∑ k : KStrip i, f k * (designOfLevels kStrip kStack).α i k = f (kStrip i) := by
  classical
  rw [Finset.sum_eq_single (kStrip i)]
  · rw [designOfLevels_α_self, mul_one]
  · intro k _ hk; rw [designOfLevels_α_of_ne kStrip kStack i hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (kStrip i)) h

/-- Summing `f k * (designOfLevels kStrip kStack).β j k` picks out `f (kStack j)`. -/
theorem sum_mul_designOfLevels_β (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (j : J) [Fintype (KStack j)] (f : KStack j → ℝ) :
    ∑ k : KStack j, f k * (designOfLevels kStrip kStack).β j k = f (kStack j) := by
  classical
  rw [Finset.sum_eq_single (kStack j)]
  · rw [designOfLevels_β_self, mul_one]
  · intro k _ hk; rw [designOfLevels_β_of_ne kStrip kStack j hk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ (kStack j)) h

/-- Completed strip capacity level $k(i)$ of a first-stage design `fs`: returns a level `k` with
`fs.α i k = 1` when one exists, and falls back to the basic capacity level `k0Strip i`
otherwise. -/
noncomputable def completedStripLevel (k0Strip : ∀ i : I, KStrip i)
    (fs : FirstStageDesign I J KStrip KStack) (i : I) : KStrip i :=
  @dite (KStrip i) (∃ k : KStrip i, fs.α i k = 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ k0Strip i)

lemma completedStripLevel_def (k0Strip : ∀ i : I, KStrip i)
    (fs : FirstStageDesign I J KStrip KStack) (i : I) :
    completedStripLevel k0Strip fs i =
      @dite (KStrip i) (∃ k : KStrip i, fs.α i k = 1) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ k0Strip i) := rfl

/-- Completed stack capacity level $k(j)$ of a first-stage design `fs`: returns a level `k` with
`fs.β j k = 1` when one exists, and falls back to the basic capacity level `k0Stack j`
otherwise. -/
noncomputable def completedStackLevel (k0Stack : ∀ j : J, KStack j)
    (fs : FirstStageDesign I J KStrip KStack) (j : J) : KStack j :=
  @dite (KStack j) (∃ k : KStack j, fs.β j k = 1) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ k0Stack j)

lemma completedStackLevel_def (k0Stack : ∀ j : J, KStack j)
    (fs : FirstStageDesign I J KStrip KStack) (j : J) :
    completedStackLevel k0Stack fs j =
      @dite (KStack j) (∃ k : KStack j, fs.β j k = 1) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h) (fun _ ↦ k0Stack j) := rfl

/-- Specialization of `completedStripLevel` to indexed capacity levels `Fin (nStrip i + 1)`,
using basic capacity level `0` as fallback. -/
noncomputable def completedStripLevelZero {nStrip : I → ℕ} {nStack : J → ℕ}
    (fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1)))
    (i : I) : Fin (nStrip i + 1) :=
  completedStripLevel (fun _ ↦ (0 : Fin _)) fs i

lemma completedStripLevelZero_def {nStrip : I → ℕ} {nStack : J → ℕ}
    (fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1)))
    (i : I) :
    completedStripLevelZero fs i = completedStripLevel (fun _ ↦ (0 : Fin _)) fs i := rfl

/-- Specialization of `completedStackLevel` to indexed capacity levels `Fin (nStack j + 1)`,
using basic capacity level `0` as fallback. -/
noncomputable def completedStackLevelZero {nStrip : I → ℕ} {nStack : J → ℕ}
    (fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1)))
    (j : J) : Fin (nStack j + 1) :=
  completedStackLevel (fun _ ↦ (0 : Fin _)) fs j

lemma completedStackLevelZero_def {nStrip : I → ℕ} {nStack : J → ℕ}
    (fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1)))
    (j : J) :
    completedStackLevelZero fs j = completedStackLevel (fun _ ↦ (0 : Fin _)) fs j := rfl

/-- Basic-capacity-completed first-stage design $(\hat{\alpha}, \hat{\beta})$ induced by a
first-stage design `fs` and fallback levels `(k0Strip, k0Stack)`. -/
noncomputable def completedDesign (k0Strip : ∀ i : I, KStrip i) (k0Stack : ∀ j : J, KStack j)
    (fs : FirstStageDesign I J KStrip KStack) : FirstStageDesign I J KStrip KStack :=
  designOfLevels (completedStripLevel k0Strip fs) (completedStackLevel k0Stack fs)

lemma completedDesign_def (k0Strip : ∀ i : I, KStrip i) (k0Stack : ∀ j : J, KStack j)
    (fs : FirstStageDesign I J KStrip KStack) :
    completedDesign k0Strip k0Stack fs =
      designOfLevels (completedStripLevel k0Strip fs) (completedStackLevel k0Stack fs) := rfl

/-- Basic-capacity-completed first-stage design on `Fin (n + 1)` capacity levels using basic
level `0` for uninstalled doors. -/
noncomputable def completedDesignZero {nStrip : I → ℕ} {nStack : J → ℕ}
    (fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1))) :
    FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1)) :=
  designOfLevels (completedStripLevelZero fs) (completedStackLevelZero fs)

lemma completedDesignZero_def {nStrip : I → ℕ} {nStack : J → ℕ}
    (fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1))) :
    completedDesignZero fs =
      designOfLevels (completedStripLevelZero fs) (completedStackLevelZero fs) := rfl

namespace CrossDockProblem

section DesignOfLevelsAPI
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

/-- Nominal strip-door capacity of `designOfLevels kStrip kStack` at door `i` equals
$S_{k(i), i}$. -/
theorem sum_S_mul_designOfLevels_α (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (i : I) [Fintype (KStrip i)] :
    ∑ k : KStrip i, P.S i k * (designOfLevels kStrip kStack).α i k = P.S i (kStrip i) :=
  sum_mul_designOfLevels_α kStrip kStack i (P.S i)

/-- Nominal stack-door capacity of `designOfLevels kStrip kStack` at door `j` equals
$R_{k(j), j}$. -/
theorem sum_R_mul_designOfLevels_β (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (j : J) [Fintype (KStack j)] :
    ∑ k : KStack j, P.R j k * (designOfLevels kStrip kStack).β j k = P.R j (kStack j) :=
  sum_mul_designOfLevels_β kStrip kStack j (P.R j)

/-- First-stage installation cost of `designOfLevels kStrip kStack` equals
$\sum_{i \in \mathcal{I}} F_{k(i), i} + \sum_{j \in \mathcal{J}} F_{k(j), j}$. -/
theorem firstStageCost_designOfLevels [Fintype I] [Fintype J]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j) :
    P.firstStageCost (designOfLevels kStrip kStack) =
      (∑ i : I, P.FStrip i (kStrip i)) + ∑ j : J, P.FStack j (kStack j) := by
  rw [firstStageCost_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ sum_mul_designOfLevels_α kStrip kStack i (P.FStrip i)
  · exact Finset.sum_congr rfl fun j _ ↦ sum_mul_designOfLevels_β kStrip kStack j (P.FStack j)

/-- First-stage feasibility of `designOfLevels kStrip kStack` holds if and only if
$|\mathcal{I}| \le \overline{I}$ and $|\mathcal{J}| \le \overline{J}$. -/
theorem isFirstStageFeasible_designOfLevels_iff [Fintype I] [Fintype J]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j) :
    P.IsFirstStageFeasible (designOfLevels kStrip kStack) ↔
      (Fintype.card I : ℝ) ≤ P.IBar ∧ (Fintype.card J : ℝ) ≤ P.JBar := by
  rw [isFirstStageFeasible_iff]
  have hSumα : ∑ i : I, ∑ k : KStrip i, (designOfLevels kStrip kStack).α i k =
      (Fintype.card I : ℝ) := by
    simp only [sum_designOfLevels_α, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hSumβ : ∑ j : J, ∑ k : KStack j, (designOfLevels kStrip kStack).β j k =
      (Fintype.card J : ℝ) := by
    simp only [sum_designOfLevels_β, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  constructor
  · intro h
    exact ⟨hSumα ▸ h.2.1, hSumβ ▸ h.2.2.2.2.1⟩
  · rintro ⟨hI, hJ⟩
    refine ⟨fun i ↦ (sum_designOfLevels_α kStrip kStack i).le, hSumα.le.trans hI,
      isBinary_designOfLevels_α kStrip kStack,
      fun j ↦ (sum_designOfLevels_β kStrip kStack j).le, hSumβ.le.trans hJ,
      isBinary_designOfLevels_β kStrip kStack⟩

/-- Under first-stage feasibility, if strip door `i` has `fs.α i k = 1`, then
`completedStripLevel k0Strip fs i = k` (the unique installed level $k(i)$). -/
theorem completedStripLevel_eq_of_eq_one [Fintype I] [Fintype J]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    {fs : FirstStageDesign I J KStrip KStack} (hFs : P.IsFirstStageFeasible fs)
    (k0Strip : ∀ i : I, KStrip i) {i : I} {k : KStrip i} (hk : fs.α i k = 1) :
    completedStripLevel k0Strip fs i = k := by
  rw [completedStripLevel_def]
  have hEx : ∃ k' : KStrip i, fs.α i k' = 1 := ⟨k, hk⟩
  rw [dite_eq_left hEx]
  have hSpec : fs.α i (Classical.choose hEx) = 1 := Classical.choose_spec hEx
  rcases eq_zero_or_exists_unique_one_of_sum_le_one (hFs.strip_binary i) (hFs.strip_clique i) with
    hZero | ⟨k₁, _, hkOther⟩
  · exfalso; linarith [hZero k]
  · have hEq₁ : k = k₁ := by
      by_contra hne
      linarith [hkOther k hne]
    have hEq₂ : Classical.choose hEx = k₁ := by
      by_contra hne
      linarith [hkOther (Classical.choose hEx) hne]
    exact hEq₂.trans hEq₁.symm

/-- If strip door `i` has no installed capacity level (`∀ k, fs.α i k = 0`), then
`completedStripLevel k0Strip fs i` equals the fallback basic capacity level `k0Strip i`. -/
theorem completedStripLevel_eq_fallback_of_forall_zero
    {fs : FirstStageDesign I J KStrip KStack} (k0Strip : ∀ i : I, KStrip i)
    {i : I} (hZero : ∀ k : KStrip i, fs.α i k = 0) :
    completedStripLevel k0Strip fs i = k0Strip i := by
  rw [completedStripLevel_def]
  have hNo : ¬ ∃ k : KStrip i, fs.α i k = 1 := by
    rintro ⟨k, hk⟩; linarith [hZero k]
  rw [dite_eq_right hNo]

/-- Under first-stage feasibility, if stack door `j` has `fs.β j k = 1`, then
`completedStackLevel k0Stack fs j = k` (the unique installed level $k(j)$). -/
theorem completedStackLevel_eq_of_eq_one [Fintype I] [Fintype J]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    {fs : FirstStageDesign I J KStrip KStack} (hFs : P.IsFirstStageFeasible fs)
    (k0Stack : ∀ j : J, KStack j) {j : J} {k : KStack j} (hk : fs.β j k = 1) :
    completedStackLevel k0Stack fs j = k := by
  rw [completedStackLevel_def]
  have hEx : ∃ k' : KStack j, fs.β j k' = 1 := ⟨k, hk⟩
  rw [dite_eq_left hEx]
  have hSpec : fs.β j (Classical.choose hEx) = 1 := Classical.choose_spec hEx
  rcases eq_zero_or_exists_unique_one_of_sum_le_one (hFs.stack_binary j) (hFs.stack_clique j) with
    hZero | ⟨k₁, _, hkOther⟩
  · exfalso; linarith [hZero k]
  · have hEq₁ : k = k₁ := by
      by_contra hne
      linarith [hkOther k hne]
    have hEq₂ : Classical.choose hEx = k₁ := by
      by_contra hne
      linarith [hkOther (Classical.choose hEx) hne]
    exact hEq₂.trans hEq₁.symm

/-- If stack door `j` has no installed capacity level (`∀ k, fs.β j k = 0`), then
`completedStackLevel k0Stack fs j` equals the fallback basic capacity level `k0Stack j`. -/
theorem completedStackLevel_eq_fallback_of_forall_zero
    {fs : FirstStageDesign I J KStrip KStack} (k0Stack : ∀ j : J, KStack j)
    {j : J} (hZero : ∀ k : KStack j, fs.β j k = 0) :
    completedStackLevel k0Stack fs j = k0Stack j := by
  rw [completedStackLevel_def]
  have hNo : ¬ ∃ k : KStack j, fs.β j k = 1 := by
    rintro ⟨k, hk⟩; linarith [hZero k]
  rw [dite_eq_right hNo]

/-- Specialization of `completedStripLevel_eq_of_eq_one` to `Fin (nStrip i + 1)` levels. -/
theorem completedStripLevelZero_eq_of_eq_one [Fintype I] [Fintype J]
    {nStrip : I → ℕ} {nStack : J → ℕ}
    (Q : CrossDockProblem I J Ω (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1)) M N)
    {fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1))}
    (hFs : Q.IsFirstStageFeasible fs) {i : I} {k : Fin (nStrip i + 1)} (hk : fs.α i k = 1) :
    completedStripLevelZero fs i = k := by
  rw [completedStripLevelZero_def]
  exact Q.completedStripLevel_eq_of_eq_one hFs (fun _ ↦ 0) hk

/-- Specialization of `completedStripLevel_eq_fallback_of_forall_zero` to `Fin (nStrip i + 1)`
levels, yielding basic level `0`. -/
theorem completedStripLevelZero_eq_zero_of_forall_zero {nStrip : I → ℕ} {nStack : J → ℕ}
    {fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1))}
    {i : I} (hZero : ∀ k : Fin (nStrip i + 1), fs.α i k = 0) :
    completedStripLevelZero fs i = 0 := by
  rw [completedStripLevelZero_def]
  exact CrossDockProblem.completedStripLevel_eq_fallback_of_forall_zero (fun _ ↦ 0) hZero

/-- Specialization of `completedStackLevel_eq_of_eq_one` to `Fin (nStack j + 1)` levels. -/
theorem completedStackLevelZero_eq_of_eq_one [Fintype I] [Fintype J]
    {nStrip : I → ℕ} {nStack : J → ℕ}
    (Q : CrossDockProblem I J Ω (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1)) M N)
    {fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1))}
    (hFs : Q.IsFirstStageFeasible fs) {j : J} {k : Fin (nStack j + 1)} (hk : fs.β j k = 1) :
    completedStackLevelZero fs j = k := by
  rw [completedStackLevelZero_def]
  exact Q.completedStackLevel_eq_of_eq_one hFs (fun _ ↦ 0) hk

/-- Specialization of `completedStackLevel_eq_fallback_of_forall_zero` to `Fin (nStack j + 1)`
levels, yielding basic level `0`. -/
theorem completedStackLevelZero_eq_zero_of_forall_zero {nStrip : I → ℕ} {nStack : J → ℕ}
    {fs : FirstStageDesign I J (fun i ↦ Fin (nStrip i + 1)) (fun j ↦ Fin (nStack j + 1))}
    {j : J} (hZero : ∀ k : Fin (nStack j + 1), fs.β j k = 0) :
    completedStackLevelZero fs j = 0 := by
  rw [completedStackLevelZero_def]
  exact CrossDockProblem.completedStackLevel_eq_fallback_of_forall_zero (fun _ ↦ 0) hZero

end DesignOfLevelsAPI

end CrossDockProblem

end BasicCapacityCompletion

/-! ### 2. Independent scenario $\omega$-submodels and fixed-first-stage separability -/

namespace CrossDockProblem

section ScenarioSubmodels

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

/-- Standing condition that all post-disruption net door capacities $(1 - D_i^\omega) S_{ki}$ and
$(1 - D_j^\omega) R_{kj}$ are nonnegative. -/
def HasNonnegNetCapacities : Prop :=
  (∀ ω i k, 0 ≤ (1 - P.DStrip ω i) * P.S i k) ∧
    (∀ ω j k, 0 ≤ (1 - P.DStack ω j) * P.R j k)

lemma hasNonnegNetCapacities_def :
    P.HasNonnegNetCapacities =
      ((∀ ω i k, 0 ≤ (1 - P.DStrip ω i) * P.S i k) ∧
        (∀ ω j k, 0 ≤ (1 - P.DStack ω j) * P.R j k)) := rfl

@[simp, grind =] lemma hasNonnegNetCapacities_iff :
    P.HasNonnegNetCapacities ↔
      (∀ ω i k, 0 ≤ (1 - P.DStrip ω i) * P.S i k) ∧
        (∀ ω j k, 0 ≤ (1 - P.DStack ω j) * P.R j k) := Iff.rfl

/-- Nonnegative nominal capacities and disruption fractions at most `1` imply
`P.HasNonnegNetCapacities`. -/
theorem hasNonnegNetCapacities_of_le_one
    (hS : ∀ i k, 0 ≤ P.S i k) (hR : ∀ j k, 0 ≤ P.R j k)
    (hDStrip : ∀ ω i, P.DStrip ω i ≤ 1) (hDStack : ∀ ω j, P.DStack ω j ≤ 1) :
    P.HasNonnegNetCapacities :=
  ⟨fun ω i k ↦ mul_nonneg (sub_nonneg.mpr (hDStrip ω i)) (hS i k),
    fun ω j k ↦ mul_nonneg (sub_nonneg.mpr (hDStack ω j)) (hR j k)⟩

section ScenarioSubmodelDef
variable [Fintype I] [Fintype J]

/-- Feasibility of a scenario assignment `sa` in the independent scenario $\omega$-submodel
with fixed capacity levels `(kStrip, kStack)`: strip/stack net-capacity inequalities with
$S_{k(i), i}$ and $R_{k(j), j}$, generalized assignment and outsourcing linking constraints,
binary domains with zero normalization outside eligible door sets, and binary outsourcing
indicators. -/
def IsScenarioSubmodelFeasible (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (sa : ScenarioAssignment I J (M ω) (N ω)) : Prop :=
  (∀ i : I,
    ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m) (Classical.decPred _) Finset.univ,
      P.inVolume ω m * sa.x m (some i) ≤
      (1 - P.DStrip ω i) * P.S i (kStrip i)) ∧
  (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
  ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, IsBinary (sa.x m i)) ∧
    (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
  (∀ j : J,
    ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n) (Classical.decPred _) Finset.univ,
      P.outVolume ω n * sa.y n (some j) ≤
      (1 - P.DStack ω j) * P.R j (kStack j)) ∧
  (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
  ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, IsBinary (sa.y n j)) ∧
    (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
  (IsBinary sa.α0 ∧ IsBinary sa.β0)

lemma isScenarioSubmodelFeasible_def (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) :
    P.IsScenarioSubmodelFeasible kStrip kStack ω sa =
      ((∀ i : I, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ, P.inVolume ω m * sa.x m (some i) ≤
          (1 - P.DStrip ω i) * P.S i (kStrip i)) ∧
      (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
      ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, IsBinary (sa.x m i)) ∧
        (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
      (∀ j : J, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ, P.outVolume ω n * sa.y n (some j) ≤
          (1 - P.DStack ω j) * P.R j (kStack j)) ∧
      (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
      ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, IsBinary (sa.y n j)) ∧
        (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
      (IsBinary sa.α0 ∧ IsBinary sa.β0)) := rfl

@[simp, grind =] lemma isScenarioSubmodelFeasible_iff {kStrip : ∀ i : I, KStrip i}
    {kStack : ∀ j : J, KStack j} {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
    {sa : ScenarioAssignment I J (M ω) (N ω)} :
    P.IsScenarioSubmodelFeasible kStrip kStack ω sa ↔
      (∀ i : I, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ, P.inVolume ω m * sa.x m (some i) ≤
          (1 - P.DStrip ω i) * P.S i (kStrip i)) ∧
      (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
      ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, IsBinary (sa.x m i)) ∧
        (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
      (∀ j : J, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ, P.outVolume ω n * sa.y n (some j) ≤
          (1 - P.DStack ω j) * P.R j (kStack j)) ∧
      (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
      ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, IsBinary (sa.y n j)) ∧
        (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
      (IsBinary sa.α0 ∧ IsBinary sa.β0) := Iff.rfl

/-- Exact equivalence between feasibility in the scenario $\omega$-submodel for `(kStrip, kStack)`
and second-stage feasibility under `designOfLevels kStrip kStack`. -/
theorem isScenarioSubmodelFeasible_iff_isSecondStageFeasible
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) :
    P.IsScenarioSubmodelFeasible kStrip kStack ω sa ↔
      P.IsSecondStageFeasible (designOfLevels kStrip kStack) ω sa := by
  rw [isScenarioSubmodelFeasible_iff, isSecondStageFeasible_iff]
  simp_rw [P.sum_S_mul_designOfLevels_α kStrip kStack,
    P.sum_R_mul_designOfLevels_β kStrip kStack]

/-- Feasible set of the scenario $\omega$-submodel for fixed capacity levels `(kStrip, kStack)`. -/
def scenarioSubmodelFeasibleSet (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] : Set (ScenarioAssignment I J (M ω) (N ω)) :=
  {sa | P.IsScenarioSubmodelFeasible kStrip kStack ω sa}

lemma scenarioSubmodelFeasibleSet_def (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    P.scenarioSubmodelFeasibleSet kStrip kStack ω =
      {sa | P.IsScenarioSubmodelFeasible kStrip kStack ω sa} := rfl

@[simp, grind =] lemma mem_scenarioSubmodelFeasibleSet_iff {kStrip : ∀ i : I, KStrip i}
    {kStack : ∀ j : J, KStack j} {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
    {sa : ScenarioAssignment I J (M ω) (N ω)} :
    sa ∈ P.scenarioSubmodelFeasibleSet kStrip kStack ω ↔
      P.IsScenarioSubmodelFeasible kStrip kStack ω sa := Iff.rfl

/-- Optimal objective value $z_2^\omega$ of the scenario $\omega$-submodel for fixed capacity
levels `(kStrip, kStack)`. -/
noncomputable def scenarioSubmodelOptVal (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] : ℝ :=
  sInf (P.scenarioRecourseCost ω '' P.scenarioSubmodelFeasibleSet kStrip kStack ω)

lemma scenarioSubmodelOptVal_def (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    P.scenarioSubmodelOptVal kStrip kStack ω =
      sInf (P.scenarioRecourseCost ω '' P.scenarioSubmodelFeasibleSet kStrip kStack ω) := rfl

@[simp, grind =] lemma scenarioSubmodelOptVal_apply (kStrip : ∀ i : I, KStrip i)
    (kStack : ∀ j : J, KStack j) (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    P.scenarioSubmodelOptVal kStrip kStack ω =
      sInf (P.scenarioRecourseCost ω '' P.scenarioSubmodelFeasibleSet kStrip kStack ω) := rfl

/-- `allOutsourcingScenario` is feasible in the scenario $\omega$-submodel whenever every door
has nonnegative post-disruption net capacity at `(kStrip, kStack)`. -/
theorem isScenarioSubmodelFeasible_allOutsourcingScenario
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (hCapStrip : ∀ i : I, 0 ≤ (1 - P.DStrip ω i) * P.S i (kStrip i))
    (hCapStack : ∀ j : J, 0 ≤ (1 - P.DStack ω j) * P.R j (kStack j)) :
    P.IsScenarioSubmodelFeasible kStrip kStack ω (allOutsourcingScenario I J (M ω) (N ω)) := by
  refine ⟨fun i ↦ ?_, fun m ↦ ⟨le_rfl, ?_⟩, ⟨fun m i _ ↦ ?_, fun m i hi ↦ ?_⟩,
    fun j ↦ ?_, fun n ↦ ⟨le_rfl, ?_⟩, ⟨fun n j _ ↦ ?_, fun n j hj ↦ ?_⟩,
    ⟨isBinary_one, isBinary_one⟩⟩
  · have hZero : ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
        (Classical.decPred _) Finset.univ,
        P.inVolume ω m * (allOutsourcingScenario I J (M ω) (N ω)).x m (some i) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        change P.inVolume ω m * (0 : ℝ) = 0; ring
    rw [hZero]; exact hCapStrip i
  · rw [P.sum_eligStripAug ω m]
    have hNone : (allOutsourcingScenario I J (M ω) (N ω)).x m none = 1 := rfl
    have hSome : ∀ i : I, (allOutsourcingScenario I J (M ω) (N ω)).x m (some i) = 0 :=
      fun _ ↦ rfl
    simp only [hNone, hSome, Finset.sum_const_zero, add_zero]
  · cases i with
    | none => exact isBinary_one
    | some _ => exact isBinary_zero
  · cases i with
    | none => exact absurd (P.none_mem_eligStripAug ω m) hi
    | some _ => rfl
  · have hZero : ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
        (Classical.decPred _) Finset.univ,
        P.outVolume ω n * (allOutsourcingScenario I J (M ω) (N ω)).y n (some j) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by
        change P.outVolume ω n * (0 : ℝ) = 0; ring
    rw [hZero]; exact hCapStack j
  · rw [P.sum_eligStackAug ω n]
    have hNone : (allOutsourcingScenario I J (M ω) (N ω)).y n none = 1 := rfl
    have hSome : ∀ j : J, (allOutsourcingScenario I J (M ω) (N ω)).y n (some j) = 0 :=
      fun _ ↦ rfl
    simp only [hNone, hSome, Finset.sum_const_zero, add_zero]
  · cases j with
    | none => exact isBinary_one
    | some _ => exact isBinary_zero
  · cases j with
    | none => exact absurd (P.none_mem_eligStackAug ω n) hj
    | some _ => rfl

/-- Nonemptiness of the scenario $\omega$-submodel feasible set under nonnegative net capacities
at `(kStrip, kStack)`. -/
theorem scenarioSubmodelFeasibleSet_nonempty
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (hCapStrip : ∀ i : I, 0 ≤ (1 - P.DStrip ω i) * P.S i (kStrip i))
    (hCapStack : ∀ j : J, 0 ≤ (1 - P.DStack ω j) * P.R j (kStack j)) :
    (P.scenarioSubmodelFeasibleSet kStrip kStack ω).Nonempty :=
  ⟨allOutsourcingScenario I J (M ω) (N ω),
    P.isScenarioSubmodelFeasible_allOutsourcingScenario kStrip kStack ω hCapStrip hCapStack⟩

/-- Nonemptiness of the scenario $\omega$-submodel feasible set under the global standing
condition `P.HasNonnegNetCapacities`. -/
theorem scenarioSubmodelFeasibleSet_nonempty_of_hasNonnegNetCapacities
    (hNet : P.HasNonnegNetCapacities)
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    (P.scenarioSubmodelFeasibleSet kStrip kStack ω).Nonempty :=
  P.scenarioSubmodelFeasibleSet_nonempty kStrip kStack ω
    (fun i ↦ hNet.1 ω i (kStrip i)) (fun j ↦ hNet.2 ω j (kStack j))

/-- Finiteness of the scenario $\omega$-submodel feasible set: every feasible assignment has all
coordinates in `{0, 1}`. -/
theorem scenarioSubmodelFeasibleSet_finite
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    (P.scenarioSubmodelFeasibleSet kStrip kStack ω).Finite := by
  let B := ({0, 1} : Set ℝ)
  have hBFin : B.Finite := (Set.finite_singleton (1 : ℝ)).insert 0
  have : Finite B := hBFin.to_subtype
  let F := B × B × (M ω → Option I → B) × (N ω → Option J → B)
  let toSA : F → ScenarioAssignment I J (M ω) (N ω) := fun u ↦
    { α0 := u.1.1, β0 := u.2.1.1,
      x := fun m i ↦ (u.2.2.1 m i).1, y := fun n j ↦ (u.2.2.2 n j).1 }
  have hSub : P.scenarioSubmodelFeasibleSet kStrip kStack ω ⊆ Set.range toSA := by
    intro sa hsa
    rw [mem_scenarioSubmodelFeasibleSet_iff, isScenarioSubmodelFeasible_iff] at hsa
    have memB : ∀ {r : ℝ}, IsBinary r → r ∈ B := fun hr ↦ by
      rcases hr with rfl | rfl <;> simp [B]
    have hxBin : ∀ m i, IsBinary (sa.x m i) := fun m i ↦ by
      by_cases hi : i ∈ P.eligStripAug ω m
      · exact hsa.2.2.1.1 m i hi
      · rw [hsa.2.2.1.2 m i hi]; exact isBinary_zero
    have hyBin : ∀ n j, IsBinary (sa.y n j) := fun n j ↦ by
      by_cases hj : j ∈ P.eligStackAug ω n
      · exact hsa.2.2.2.2.2.1.1 n j hj
      · rw [hsa.2.2.2.2.2.1.2 n j hj]; exact isBinary_zero
    refine ⟨(⟨sa.α0, memB hsa.2.2.2.2.2.2.1⟩, ⟨sa.β0, memB hsa.2.2.2.2.2.2.2⟩,
      fun m i ↦ ⟨sa.x m i, memB (hxBin m i)⟩, fun n j ↦ ⟨sa.y n j, memB (hyBin n j)⟩), ?_⟩
    ext <;> rfl
  exact (Set.finite_range toSA).subset hSub

/-- Boundedness below of the scenario $\omega$-submodel objective image. -/
theorem bddBelow_scenarioSubmodel_image
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    BddBelow (P.scenarioRecourseCost ω '' P.scenarioSubmodelFeasibleSet kStrip kStack ω) :=
  ((P.scenarioSubmodelFeasibleSet_finite kStrip kStack ω).image (P.scenarioRecourseCost ω)).bddBelow

/-- Every feasible scenario assignment has recourse cost at least $z_2^\omega$. -/
theorem scenarioSubmodelOptVal_le_recourseCost
    {kStrip : ∀ i : I, KStrip i} {kStack : ∀ j : J, KStack j}
    {ω : Ω} [Fintype (M ω)] [Fintype (N ω)] {sa : ScenarioAssignment I J (M ω) (N ω)}
    (hsa : P.IsScenarioSubmodelFeasible kStrip kStack ω sa) :
    P.scenarioSubmodelOptVal kStrip kStack ω ≤ P.scenarioRecourseCost ω sa :=
  csInf_le (P.bddBelow_scenarioSubmodel_image kStrip kStack ω) ⟨sa, hsa, rfl⟩

/-- Attainment of the scenario $\omega$-submodel optimal value $z_2^\omega$: whenever every door
has nonnegative net capacity at `(kStrip, kStack)`, there exists a feasible assignment attaining
`P.scenarioRecourseCost ω sa = P.scenarioSubmodelOptVal kStrip kStack ω`. -/
theorem exists_scenarioSubmodel_optimal
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (hCapStrip : ∀ i : I, 0 ≤ (1 - P.DStrip ω i) * P.S i (kStrip i))
    (hCapStack : ∀ j : J, 0 ≤ (1 - P.DStack ω j) * P.R j (kStack j)) :
    ∃ sa ∈ P.scenarioSubmodelFeasibleSet kStrip kStack ω,
      IsMinOn (P.scenarioRecourseCost ω) (P.scenarioSubmodelFeasibleSet kStrip kStack ω) sa ∧
        P.scenarioRecourseCost ω sa = P.scenarioSubmodelOptVal kStrip kStack ω := by
  classical
  have hFin := P.scenarioSubmodelFeasibleSet_finite kStrip kStack ω
  have hNe := P.scenarioSubmodelFeasibleSet_nonempty kStrip kStack ω hCapStrip hCapStack
  let S : Finset (ScenarioAssignment I J (M ω) (N ω)) := hFin.toFinset
  have hSNe : S.Nonempty := by
    rcases hNe with ⟨sa₀, hsa₀⟩
    exact ⟨sa₀, hFin.mem_toFinset.mpr hsa₀⟩
  obtain ⟨sa, hsaS, hsaMinS⟩ := Finset.exists_min_image S (P.scenarioRecourseCost ω) hSNe
  have hsaMem : sa ∈ P.scenarioSubmodelFeasibleSet kStrip kStack ω := hFin.mem_toFinset.mp hsaS
  have hsaMin : IsMinOn (P.scenarioRecourseCost ω)
      (P.scenarioSubmodelFeasibleSet kStrip kStack ω) sa :=
    fun y hy ↦ hsaMinS y (hFin.mem_toFinset.mpr hy)
  have hEq : P.scenarioSubmodelOptVal kStrip kStack ω = P.scenarioRecourseCost ω sa := by
    rw [scenarioSubmodelOptVal_apply]
    exact PaperLib.Optimization.sInf_eq_value_of_isMinOn hsaMin hsaMem
  exact ⟨sa, hsaMem, hsaMin, hEq.symm⟩

/-- Door-capacity monotonicity of the scenario $\omega$-submodel feasible set: increasing
post-disruption net capacities enlarges the feasible set. -/
theorem scenarioSubmodelFeasibleSet_mono
    {kStrip₁ kStrip₂ : ∀ i : I, KStrip i} {kStack₁ kStack₂ : ∀ j : J, KStack j}
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (hStrip : ∀ i : I, (1 - P.DStrip ω i) * P.S i (kStrip₁ i) ≤
      (1 - P.DStrip ω i) * P.S i (kStrip₂ i))
    (hStack : ∀ j : J, (1 - P.DStack ω j) * P.R j (kStack₁ j) ≤
      (1 - P.DStack ω j) * P.R j (kStack₂ j)) :
    P.scenarioSubmodelFeasibleSet kStrip₁ kStack₁ ω ⊆
      P.scenarioSubmodelFeasibleSet kStrip₂ kStack₂ ω := by
  intro sa hsa
  rw [mem_scenarioSubmodelFeasibleSet_iff, isScenarioSubmodelFeasible_iff] at hsa ⊢
  exact ⟨fun i ↦ (hsa.1 i).trans (hStrip i), hsa.2.1, hsa.2.2.1,
    fun j ↦ (hsa.2.2.2.1 j).trans (hStack j), hsa.2.2.2.2.1, hsa.2.2.2.2.2.1,
    hsa.2.2.2.2.2.2⟩

/-- Door-capacity antitonicity of the optimal scenario recourse cost $z_2^\omega$: enlarging
post-disruption net capacities cannot increase $z_2^\omega$. -/
theorem scenarioSubmodelOptVal_antitone
    {kStrip₁ kStrip₂ : ∀ i : I, KStrip i} {kStack₁ kStack₂ : ∀ j : J, KStack j}
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (hNe : (P.scenarioSubmodelFeasibleSet kStrip₁ kStack₁ ω).Nonempty)
    (hStrip : ∀ i : I, (1 - P.DStrip ω i) * P.S i (kStrip₁ i) ≤
      (1 - P.DStrip ω i) * P.S i (kStrip₂ i))
    (hStack : ∀ j : J, (1 - P.DStack ω j) * P.R j (kStack₁ j) ≤
      (1 - P.DStack ω j) * P.R j (kStack₂ j)) :
    P.scenarioSubmodelOptVal kStrip₂ kStack₂ ω ≤
      P.scenarioSubmodelOptVal kStrip₁ kStack₁ ω := by
  rw [scenarioSubmodelOptVal_apply, scenarioSubmodelOptVal_apply]
  exact PaperLib.Optimization.csInf_le_csInf_of_relaxation
    (P.scenarioSubmodelFeasibleSet_mono ω hStrip hStack) hNe
    (P.bddBelow_scenarioSubmodel_image kStrip₂ kStack₂ ω)

end ScenarioSubmodelDef

section Separability
variable [Fintype I] [Fintype J] [Fintype Ω]
  [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Exact fixed-first-stage scenario separability for `CDDP-TS`: for any fixed first-stage design
`fs` and nonnegative scenario weights, minimizing `P.cddpObj ⟨fs, sec⟩` over all second-stage
feasible assignments decouples into independent scenario minimizations. -/
theorem isMinOn_cddpObj_fixed_of_forall_isMinOn
    {fs : FirstStageDesign I J KStrip KStack}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hw : ∀ ω : Ω, 0 ≤ P.w ω)
    (hMin : ∀ ω : Ω, IsMinOn (P.scenarioRecourseCost ω)
      {sa : ScenarioAssignment I J (M ω) (N ω) | P.IsSecondStageFeasible fs ω sa} (sec ω)) :
    IsMinOn (fun s : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω) ↦ P.cddpObj ⟨fs, s⟩)
      {s : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω) |
        ∀ ω : Ω, P.IsSecondStageFeasible fs ω (s ω)} sec := by
  have hTwo := isMinOn_twoStageRecourseObj_fixed_of_forall_isMinOn
    (f₁ := P.firstStageCost) (w := P.w) (f₂ := fun ω sa ↦ P.scenarioRecourseCost ω sa)
    (Feas₂ := fun ω f sa ↦ P.IsSecondStageFeasible f ω sa) (θ := fs) hw hMin
  intro s hs
  have hStep : twoStageRecourseObj P.firstStageCost P.w
      (fun ω sa ↦ P.scenarioRecourseCost ω sa) fs sec ≤
      twoStageRecourseObj P.firstStageCost P.w
        (fun ω sa ↦ P.scenarioRecourseCost ω sa) fs s := hTwo hs
  change P.cddpObj ⟨fs, sec⟩ ≤ P.cddpObj ⟨fs, s⟩
  rw [P.cddpObj_eq_firstStageCost_add_expectedRecourse,
    P.cddpObj_eq_firstStageCost_add_expectedRecourse]
  exact hStep

/-- Exact infimal second-stage decomposition for fixed `designOfLevels kStrip kStack`: under
nonnegative scenario weights and nonnegative net capacities, the infimal `CDDP-TS` objective with
fixed first-stage levels `(kStrip, kStack)` equals
`P.firstStageCost (designOfLevels kStrip kStack) + ∑ ω, P.w ω * P.scenarioSubmodelOptVal ... ω`. -/
theorem cddpObj_fixed_sInf_eq
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (hw : ∀ ω : Ω, 0 ≤ P.w ω)
    (hCapStrip : ∀ ω i, 0 ≤ (1 - P.DStrip ω i) * P.S i (kStrip i))
    (hCapStack : ∀ ω j, 0 ≤ (1 - P.DStack ω j) * P.R j (kStack j)) :
    sInf ((fun s : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω) ↦
        P.cddpObj ⟨designOfLevels kStrip kStack, s⟩) ''
      {s : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω) |
        ∀ ω : Ω, P.IsSecondStageFeasible (designOfLevels kStrip kStack) ω (s ω)}) =
      P.firstStageCost (designOfLevels kStrip kStack) +
        ∑ ω : Ω, P.w ω * P.scenarioSubmodelOptVal kStrip kStack ω := by
  have hSetEq : ∀ ω : Ω,
      {sa : ScenarioAssignment I J (M ω) (N ω) |
        P.IsSecondStageFeasible (designOfLevels kStrip kStack) ω sa} =
      P.scenarioSubmodelFeasibleSet kStrip kStack ω := fun ω ↦ by
    ext sa
    rw [Set.mem_ofPred_eq, mem_scenarioSubmodelFeasibleSet_iff,
      P.isScenarioSubmodelFeasible_iff_isSecondStageFeasible]
  have hObjEq : (fun s : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω) ↦
      P.cddpObj ⟨designOfLevels kStrip kStack, s⟩) =
      (fun s ↦ twoStageRecourseObj P.firstStageCost P.w
        (fun ω sa ↦ P.scenarioRecourseCost ω sa) (designOfLevels kStrip kStack) s) := by
    funext s
    rw [P.cddpObj_eq_firstStageCost_add_expectedRecourse, twoStageRecourseObj_apply]
  rw [hObjEq]
  have hMain := twoStageRecourse_sInf_fixed_eq
    (f₁ := P.firstStageCost) (w := P.w) (f₂ := fun ω sa ↦ P.scenarioRecourseCost ω sa)
    (Feas₂ := fun ω f sa ↦ P.IsSecondStageFeasible f ω sa)
    (θ := designOfLevels kStrip kStack) hw
    (fun ω ↦ by
      rw [hSetEq ω]
      exact P.scenarioSubmodelFeasibleSet_nonempty kStrip kStack ω
        (hCapStrip ω) (hCapStack ω))
    (fun ω ↦ by
      rw [hSetEq ω]
      exact P.bddBelow_scenarioSubmodel_image kStrip kStack ω)
  rw [hMain]
  congr 1
  exact Finset.sum_congr rfl fun ω _ ↦ by
    rw [hSetEq ω, scenarioSubmodelOptVal_apply]

/-- Unpruned Lazy Heuristic primal upper bound: whenever $|\mathcal{I}| \le \overline{I}$,
$|\mathcal{J}| \le \overline{J}$, and all net capacities are nonnegative, combining
`designOfLevels kStrip kStack` with scenario-optimal recourse decisions yields a globally feasible
`CDDP-TS` decision whose objective equals
`P.firstStageCost (designOfLevels kStrip kStack) + ∑ ω, P.w ω * P.scenarioSubmodelOptVal ... ω`,
upper-bounding `P.cddpOptVal`. -/
theorem cddpOptVal_le_designOfLevels_add_expectedOptVal
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (hI : (Fintype.card I : ℝ) ≤ P.IBar) (hJ : (Fintype.card J : ℝ) ≤ P.JBar)
    (hNet : P.HasNonnegNetCapacities) :
    ∃ sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω),
      P.IsCDDPFeasible ⟨designOfLevels kStrip kStack, sec⟩ ∧
        P.cddpObj ⟨designOfLevels kStrip kStack, sec⟩ =
          P.firstStageCost (designOfLevels kStrip kStack) +
            ∑ ω : Ω, P.w ω * P.scenarioSubmodelOptVal kStrip kStack ω ∧
        P.cddpOptVal ≤
          P.firstStageCost (designOfLevels kStrip kStack) +
            ∑ ω : Ω, P.w ω * P.scenarioSubmodelOptVal kStrip kStack ω := by
  have hOpt : ∀ ω : Ω, ∃ sa ∈ P.scenarioSubmodelFeasibleSet kStrip kStack ω,
      IsMinOn (P.scenarioRecourseCost ω) (P.scenarioSubmodelFeasibleSet kStrip kStack ω) sa ∧
        P.scenarioRecourseCost ω sa = P.scenarioSubmodelOptVal kStrip kStack ω :=
    fun ω ↦ P.exists_scenarioSubmodel_optimal kStrip kStack ω
      (fun i ↦ hNet.1 ω i (kStrip i)) (fun j ↦ hNet.2 ω j (kStack j))
  let sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω) := fun ω ↦ (hOpt ω).choose
  have hSecSpec : ∀ ω : Ω,
      P.IsScenarioSubmodelFeasible kStrip kStack ω (sec ω) ∧
        P.scenarioRecourseCost ω (sec ω) = P.scenarioSubmodelOptVal kStrip kStack ω :=
    fun ω ↦ ⟨(hOpt ω).choose_spec.1, (hOpt ω).choose_spec.2.2⟩
  have hFs : P.IsFirstStageFeasible (designOfLevels kStrip kStack) :=
    (P.isFirstStageFeasible_designOfLevels_iff kStrip kStack).mpr ⟨hI, hJ⟩
  have hSs : ∀ ω : Ω, P.IsSecondStageFeasible (designOfLevels kStrip kStack) ω (sec ω) :=
    fun ω ↦ (P.isScenarioSubmodelFeasible_iff_isSecondStageFeasible
      kStrip kStack ω (sec ω)).mp (hSecSpec ω).1
  have hFeas : P.IsCDDPFeasible ⟨designOfLevels kStrip kStack, sec⟩ := ⟨hFs, hSs⟩
  have hObj : P.cddpObj ⟨designOfLevels kStrip kStack, sec⟩ =
      P.firstStageCost (designOfLevels kStrip kStack) +
        ∑ ω : Ω, P.w ω * P.scenarioSubmodelOptVal kStrip kStack ω := by
    rw [P.cddpObj_eq_firstStageCost_add_expectedRecourse]
    congr 1
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [(hSecSpec ω).2]
  exact ⟨sec, hFeas, hObj, hObj ▸ P.cddpOptVal_le_cddpObj hFeas⟩

end Separability

end ScenarioSubmodels

end CrossDockProblem

/-! ### 3. Active-door pruning and primal upper bounds -/

section ActiveDoorPruning

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

/-- Set of strip doors $\hat{\mathcal{I}}$ used by at least one origin in at least one scenario:
$\{i \in \mathcal{I} \mid \exists \omega \in \Omega,\, m \in \mathcal{M}^\omega,\,
x_{mi}^\omega = 1\}$. -/
noncomputable def usedStripDoors [Fintype I]
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) : Finset I :=
  @Finset.filter I (fun i ↦ ∃ ω : Ω, ∃ m : M ω, (sec ω).x m (some i) = 1)
    (Classical.decPred _) Finset.univ

lemma usedStripDoors_def [Fintype I] (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    usedStripDoors sec =
      @Finset.filter I (fun i ↦ ∃ ω : Ω, ∃ m : M ω, (sec ω).x m (some i) = 1)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_usedStripDoors_iff [Fintype I]
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)} {i : I} :
    i ∈ usedStripDoors sec ↔ ∃ ω : Ω, ∃ m : M ω, (sec ω).x m (some i) = 1 :=
  (@Finset.mem_filter I _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

/-- Set of stack doors $\hat{\mathcal{J}}$ used by at least one destination in at least one
scenario: $\{j \in \mathcal{J} \mid \exists \omega \in \Omega,\, n \in \mathcal{N}^\omega,\,
y_{nj}^\omega = 1\}$. -/
noncomputable def usedStackDoors [Fintype J]
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) : Finset J :=
  @Finset.filter J (fun j ↦ ∃ ω : Ω, ∃ n : N ω, (sec ω).y n (some j) = 1)
    (Classical.decPred _) Finset.univ

lemma usedStackDoors_def [Fintype J] (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    usedStackDoors sec =
      @Finset.filter J (fun j ↦ ∃ ω : Ω, ∃ n : N ω, (sec ω).y n (some j) = 1)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_usedStackDoors_iff [Fintype J]
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)} {j : J} :
    j ∈ usedStackDoors sec ↔ ∃ ω : Ω, ∃ n : N ω, (sec ω).y n (some j) = 1 :=
  (@Finset.mem_filter J _ (Classical.decPred _) Finset.univ j).trans
    (and_iff_right (Finset.mem_univ j))

/-- Cluster-restricted active strip door set
$\hat{\mathcal{I}}^c = \{i \in \mathcal{I}^c \mid \exists \omega, m,\, x_{mi}^\omega = 1\}$. -/
noncomputable def usedClusterStripDoors [Fintype I] (Ic : Finset I)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) : Finset I :=
  @Finset.filter I (fun i ↦ i ∈ usedStripDoors sec) (Classical.decPred _) Ic

lemma usedClusterStripDoors_def [Fintype I] (Ic : Finset I)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    usedClusterStripDoors Ic sec =
      @Finset.filter I (fun i ↦ i ∈ usedStripDoors sec) (Classical.decPred _) Ic := rfl

@[simp, grind =] lemma mem_usedClusterStripDoors_iff [Fintype I] {Ic : Finset I}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)} {i : I} :
    i ∈ usedClusterStripDoors Ic sec ↔ i ∈ Ic ∧ i ∈ usedStripDoors sec :=
  @Finset.mem_filter I _ (Classical.decPred _) Ic i

/-- Cluster-restricted active stack door set
$\hat{\mathcal{J}}^c = \{j \in \mathcal{J}^c \mid \exists \omega, n,\, y_{nj}^\omega = 1\}$. -/
noncomputable def usedClusterStackDoors [Fintype J] (Jc : Finset J)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) : Finset J :=
  @Finset.filter J (fun j ↦ j ∈ usedStackDoors sec) (Classical.decPred _) Jc

lemma usedClusterStackDoors_def [Fintype J] (Jc : Finset J)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    usedClusterStackDoors Jc sec =
      @Finset.filter J (fun j ↦ j ∈ usedStackDoors sec) (Classical.decPred _) Jc := rfl

@[simp, grind =] lemma mem_usedClusterStackDoors_iff [Fintype J] {Jc : Finset J}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)} {j : J} :
    j ∈ usedClusterStackDoors Jc sec ↔ j ∈ Jc ∧ j ∈ usedStackDoors sec :=
  @Finset.mem_filter J _ (Classical.decPred _) Jc j

/-- When every used strip door lies in `Ic`, the cluster-restricted active set
`usedClusterStripDoors Ic sec` coincides with `usedStripDoors sec`. -/
theorem usedClusterStripDoors_eq_of_subset [Fintype I] {Ic : Finset I}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hSub : usedStripDoors sec ⊆ Ic) :
    usedClusterStripDoors Ic sec = usedStripDoors sec := by
  ext i
  rw [mem_usedClusterStripDoors_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSub h, h⟩⟩

/-- When every used stack door lies in `Jc`, the cluster-restricted active set
`usedClusterStackDoors Jc sec` coincides with `usedStackDoors sec`. -/
theorem usedClusterStackDoors_eq_of_subset [Fintype J] {Jc : Finset J}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hSub : usedStackDoors sec ⊆ Jc) :
    usedClusterStackDoors Jc sec = usedStackDoors sec := by
  ext j
  rw [mem_usedClusterStackDoors_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSub h, h⟩⟩

/-- Pruned first-stage design retaining only strip doors in `usedStripDoors sec` at level
`kStrip i` and stack doors in `usedStackDoors sec` at level `kStack j`. -/
noncomputable def prunedFirstStage [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    FirstStageDesign I J KStrip KStack where
  α := fun i k ↦
    @ite ℝ (i ∈ usedStripDoors sec ∧ k = kStrip i) (Classical.propDecidable _) 1 0
  β := fun j k ↦
    @ite ℝ (j ∈ usedStackDoors sec ∧ k = kStack j) (Classical.propDecidable _) 1 0

lemma prunedFirstStage_α_def [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) (i : I) (k : KStrip i) :
    (prunedFirstStage kStrip kStack sec).α i k =
      @ite ℝ (i ∈ usedStripDoors sec ∧ k = kStrip i) (Classical.propDecidable _) 1 0 := rfl

lemma prunedFirstStage_β_def [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) (j : J) (k : KStack j) :
    (prunedFirstStage kStrip kStack sec).β j k =
      @ite ℝ (j ∈ usedStackDoors sec ∧ k = kStack j) (Classical.propDecidable _) 1 0 := rfl

/-- Every strip-door indicator of `prunedFirstStage` is binary. -/
theorem isBinary_prunedFirstStage_α [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) (i : I) (k : KStrip i) :
    IsBinary ((prunedFirstStage kStrip kStack sec).α i k) := by
  rw [prunedFirstStage_α_def]
  by_cases h : i ∈ usedStripDoors sec ∧ k = kStrip i
  · rw [ite_eq_left h]; exact isBinary_one
  · rw [ite_eq_right h]; exact isBinary_zero

/-- Every stack-door indicator of `prunedFirstStage` is binary. -/
theorem isBinary_prunedFirstStage_β [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) (j : J) (k : KStack j) :
    IsBinary ((prunedFirstStage kStrip kStack sec).β j k) := by
  rw [prunedFirstStage_β_def]
  by_cases h : j ∈ usedStackDoors sec ∧ k = kStack j
  · rw [ite_eq_left h]; exact isBinary_one
  · rw [ite_eq_right h]; exact isBinary_zero

/-- Summing `f k * (prunedFirstStage kStrip kStack sec).α i k` yields `f (kStrip i)` for active
strip doors and `0` for unused strip doors. -/
theorem sum_mul_prunedFirstStage_α [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω))
    (i : I) [Fintype (KStrip i)] (f : KStrip i → ℝ) :
    ∑ k : KStrip i, f k * (prunedFirstStage kStrip kStack sec).α i k =
      @ite ℝ (i ∈ usedStripDoors sec) (Classical.propDecidable _) (f (kStrip i)) 0 := by
  classical
  by_cases hi : i ∈ usedStripDoors sec
  · rw [ite_eq_left hi, Finset.sum_eq_single (kStrip i)]
    · rw [prunedFirstStage_α_def, ite_eq_left ⟨hi, rfl⟩, mul_one]
    · intro k _ hk; rw [prunedFirstStage_α_def, ite_eq_right (fun h ↦ hk h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ (kStrip i)) h
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [prunedFirstStage_α_def, ite_eq_right (fun h ↦ hi h.1), mul_zero]

/-- Summing `f k * (prunedFirstStage kStrip kStack sec).β j k` yields `f (kStack j)` for active
stack doors and `0` for unused stack doors. -/
theorem sum_mul_prunedFirstStage_β [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω))
    (j : J) [Fintype (KStack j)] (f : KStack j → ℝ) :
    ∑ k : KStack j, f k * (prunedFirstStage kStrip kStack sec).β j k =
      @ite ℝ (j ∈ usedStackDoors sec) (Classical.propDecidable _) (f (kStack j)) 0 := by
  classical
  by_cases hj : j ∈ usedStackDoors sec
  · rw [ite_eq_left hj, Finset.sum_eq_single (kStack j)]
    · rw [prunedFirstStage_β_def, ite_eq_left ⟨hj, rfl⟩, mul_one]
    · intro k _ hk; rw [prunedFirstStage_β_def, ite_eq_right (fun h ↦ hk h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ (kStack j)) h
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [prunedFirstStage_β_def, ite_eq_right (fun h ↦ hj h.1), mul_zero]

/-- Clique sum for a strip door in `prunedFirstStage` equals `1` if the door is used and `0`
otherwise. -/
theorem sum_prunedFirstStage_α [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω))
    (i : I) [Fintype (KStrip i)] :
    ∑ k : KStrip i, (prunedFirstStage kStrip kStack sec).α i k =
      @ite ℝ (i ∈ usedStripDoors sec) (Classical.propDecidable _) 1 0 := by
  simpa only [one_mul] using
    sum_mul_prunedFirstStage_α kStrip kStack sec i (fun _ ↦ (1 : ℝ))

/-- Clique sum for a stack door in `prunedFirstStage` equals `1` if the door is used and `0`
otherwise. -/
theorem sum_prunedFirstStage_β [Fintype I] [Fintype J]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω))
    (j : J) [Fintype (KStack j)] :
    ∑ k : KStack j, (prunedFirstStage kStrip kStack sec).β j k =
      @ite ℝ (j ∈ usedStackDoors sec) (Classical.propDecidable _) 1 0 := by
  simpa only [one_mul] using
    sum_mul_prunedFirstStage_β kStrip kStack sec j (fun _ ↦ (1 : ℝ))

/-- Total installed strip-door count of `prunedFirstStage` equals `(usedStripDoors sec).card`. -/
theorem sum_sum_prunedFirstStage_α [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    ∑ i : I, ∑ k : KStrip i, (prunedFirstStage kStrip kStack sec).α i k =
      ((usedStripDoors sec).card : ℝ) := by
  classical
  simp_rw [sum_prunedFirstStage_α]
  have hCongr : ∑ i : I, @ite ℝ (i ∈ usedStripDoors sec) (Classical.propDecidable _) 1 0 =
      ∑ i : I, if i ∈ usedStripDoors sec then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by by_cases h : i ∈ usedStripDoors sec <;> simp [h]
  rw [hCongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Total installed stack-door count of `prunedFirstStage` equals `(usedStackDoors sec).card`. -/
theorem sum_sum_prunedFirstStage_β [Fintype I] [Fintype J] [∀ j, Fintype (KStack j)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    ∑ j : J, ∑ k : KStack j, (prunedFirstStage kStrip kStack sec).β j k =
      ((usedStackDoors sec).card : ℝ) := by
  classical
  simp_rw [sum_prunedFirstStage_β]
  have hCongr : ∑ j : J, @ite ℝ (j ∈ usedStackDoors sec) (Classical.propDecidable _) 1 0 =
      ∑ j : J, if j ∈ usedStackDoors sec then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by by_cases h : j ∈ usedStackDoors sec <;> simp [h]
  rw [hCongr, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, mul_one]

namespace CrossDockProblem

section PrunedCostsAndBounds
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J]

/-- Pruned door-infrastructure installation cost
$z_1^c = \sum_{i \in \hat{\mathcal{I}}} F_{k(i), i} + \sum_{j \in \hat{\mathcal{J}}} F_{k(j), j}$
charging installation only for doors used in at least one scenario. -/
noncomputable def prunedInfraCost
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) : ℝ :=
  (∑ i ∈ usedStripDoors sec, P.FStrip i (kStrip i)) +
    ∑ j ∈ usedStackDoors sec, P.FStack j (kStack j)

lemma prunedInfraCost_def
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    P.prunedInfraCost kStrip kStack sec =
      (∑ i ∈ usedStripDoors sec, P.FStrip i (kStrip i)) +
        ∑ j ∈ usedStackDoors sec, P.FStack j (kStack j) := rfl

@[simp, grind =] lemma prunedInfraCost_apply
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    P.prunedInfraCost kStrip kStack sec =
      (∑ i ∈ usedStripDoors sec, P.FStrip i (kStrip i)) +
        ∑ j ∈ usedStackDoors sec, P.FStack j (kStack j) := rfl

/-- Total pruned two-stage cost
$z^c = z_1^c + \sum_{\omega \in \Omega} w^\omega f_2^\omega(x^\omega, y^\omega)$. -/
noncomputable def prunedTotalCost [Fintype Ω] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) : ℝ :=
  P.prunedInfraCost kStrip kStack sec +
    ∑ ω : Ω, P.w ω * P.scenarioRecourseCost ω (sec ω)

lemma prunedTotalCost_def [Fintype Ω] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    P.prunedTotalCost kStrip kStack sec =
      P.prunedInfraCost kStrip kStack sec +
        ∑ ω : Ω, P.w ω * P.scenarioRecourseCost ω (sec ω) := rfl

@[simp, grind =] lemma prunedTotalCost_apply [Fintype Ω] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    P.prunedTotalCost kStrip kStack sec =
      P.prunedInfraCost kStrip kStack sec +
        ∑ ω : Ω, P.w ω * P.scenarioRecourseCost ω (sec ω) := rfl

/-- The first-stage installation cost of `prunedFirstStage kStrip kStack sec` equals
`P.prunedInfraCost kStrip kStack sec`. -/
theorem firstStageCost_prunedFirstStage [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    P.firstStageCost (prunedFirstStage kStrip kStack sec) =
      P.prunedInfraCost kStrip kStack sec := by
  classical
  rw [firstStageCost_apply, prunedInfraCost_apply]
  congr 1
  · calc
      ∑ i : I, ∑ k : KStrip i, P.FStrip i k * (prunedFirstStage kStrip kStack sec).α i k
          = ∑ i : I, @ite ℝ (i ∈ usedStripDoors sec) (Classical.propDecidable _)
              (P.FStrip i (kStrip i)) 0 :=
            Finset.sum_congr rfl fun i _ ↦
              sum_mul_prunedFirstStage_α kStrip kStack sec i (P.FStrip i)
      _ = ∑ i : I, if i ∈ usedStripDoors sec then P.FStrip i (kStrip i) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              by_cases h : i ∈ usedStripDoors sec <;> simp [h]
      _ = ∑ i ∈ usedStripDoors sec, P.FStrip i (kStrip i) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · calc
      ∑ j : J, ∑ k : KStack j, P.FStack j k * (prunedFirstStage kStrip kStack sec).β j k
          = ∑ j : J, @ite ℝ (j ∈ usedStackDoors sec) (Classical.propDecidable _)
              (P.FStack j (kStack j)) 0 :=
            Finset.sum_congr rfl fun j _ ↦
              sum_mul_prunedFirstStage_β kStrip kStack sec j (P.FStack j)
      _ = ∑ j : J, if j ∈ usedStackDoors sec then P.FStack j (kStack j) else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases h : j ∈ usedStackDoors sec <;> simp [h]
      _ = ∑ j ∈ usedStackDoors sec, P.FStack j (kStack j) := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Under nonnegative installation costs, active-door pruning never increases the first-stage
infrastructure cost compared to `designOfLevels kStrip kStack`. -/
theorem prunedInfraCost_le_designOfLevels [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (hCost : P.HasNonnegInstallCosts)
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    P.prunedInfraCost kStrip kStack sec ≤ P.firstStageCost (designOfLevels kStrip kStack) := by
  rw [prunedInfraCost_apply, P.firstStageCost_designOfLevels kStrip kStack]
  exact add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hCost.1 i (kStrip i))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hCost.2 j (kStack j))

/-- First-stage feasibility of `prunedFirstStage kStrip kStack sec` holds if and only if
`((usedStripDoors sec).card : ℝ) ≤ P.IBar` and `((usedStackDoors sec).card : ℝ) ≤ P.JBar`. -/
theorem isFirstStageFeasible_prunedFirstStage_iff
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    P.IsFirstStageFeasible (prunedFirstStage kStrip kStack sec) ↔
      ((usedStripDoors sec).card : ℝ) ≤ P.IBar ∧ ((usedStackDoors sec).card : ℝ) ≤ P.JBar := by
  rw [isFirstStageFeasible_iff, sum_sum_prunedFirstStage_α, sum_sum_prunedFirstStage_β]
  constructor
  · intro h; exact ⟨h.2.1, h.2.2.2.2.1⟩
  · rintro ⟨hI, hJ⟩
    refine ⟨fun i ↦ ?_, hI, isBinary_prunedFirstStage_α kStrip kStack sec,
      fun j ↦ ?_, hJ, isBinary_prunedFirstStage_β kStrip kStack sec⟩
    · rw [sum_prunedFirstStage_α]
      by_cases hi : i ∈ usedStripDoors sec <;> simp [hi]
    · rw [sum_prunedFirstStage_β]
      by_cases hj : j ∈ usedStackDoors sec <;> simp [hj]

/-- Full `CDDP-TS` feasibility of the active-door-pruned decision
`⟨prunedFirstStage kStrip kStack sec, sec⟩`: whenever each `sec ω` is feasible in the scenario
$\omega$-submodel for `(kStrip, kStack)` and the number of active strip and stack doors respect
$\overline{I}$ and $\overline{J}$, uninstalling unused doors preserves all scenario constraints. -/
theorem isCDDPFeasible_prunedDecision
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    {kStrip : ∀ i : I, KStrip i} {kStack : ∀ j : J, KStack j}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hSec : ∀ ω : Ω, P.IsScenarioSubmodelFeasible kStrip kStack ω (sec ω))
    (hI : ((usedStripDoors sec).card : ℝ) ≤ P.IBar)
    (hJ : ((usedStackDoors sec).card : ℝ) ≤ P.JBar) :
    P.IsCDDPFeasible ⟨prunedFirstStage kStrip kStack sec, sec⟩ := by
  refine ⟨(P.isFirstStageFeasible_prunedFirstStage_iff kStrip kStack sec).mpr ⟨hI, hJ⟩,
    fun ω ↦ ?_⟩
  have hω := (P.isScenarioSubmodelFeasible_iff).mp (hSec ω)
  rw [P.isSecondStageFeasible_iff]
  refine ⟨fun i ↦ ?_, hω.2.1, hω.2.2.1, fun j ↦ ?_, hω.2.2.2.2.1, hω.2.2.2.2.2.1,
    hω.2.2.2.2.2.2⟩
  · rw [sum_mul_prunedFirstStage_α kStrip kStack sec i (P.S i)]
    by_cases hi : i ∈ usedStripDoors sec
    · rw [ite_eq_left hi]; exact hω.1 i
    · rw [ite_eq_right hi, mul_zero]
      have hZero : ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ,
          P.inVolume ω m * (sec ω).x m (some i) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hElig : some i ∈ P.eligStripAug ω m := by
          rw [P.some_mem_eligStripAug_iff]
          exact ((@Finset.mem_filter (M ω) _ (Classical.decPred _) Finset.univ m).mp hm).2
        have hBin : IsBinary ((sec ω).x m (some i)) := hω.2.2.1.1 m (some i) hElig
        have hNe1 : (sec ω).x m (some i) ≠ 1 := fun h1 ↦
          hi (mem_usedStripDoors_iff.mpr ⟨ω, m, h1⟩)
        rw [hBin.eq_zero_of_ne_one hNe1, mul_zero]
      rw [hZero]
  · rw [sum_mul_prunedFirstStage_β kStrip kStack sec j (P.R j)]
    by_cases hj : j ∈ usedStackDoors sec
    · rw [ite_eq_left hj]; exact hω.2.2.2.1 j
    · rw [ite_eq_right hj, mul_zero]
      have hZero : ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ,
          P.outVolume ω n * (sec ω).y n (some j) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hElig : some j ∈ P.eligStackAug ω n := by
          rw [P.some_mem_eligStackAug_iff]
          exact ((@Finset.mem_filter (N ω) _ (Classical.decPred _) Finset.univ n).mp hn).2
        have hBin : IsBinary ((sec ω).y n (some j)) := hω.2.2.2.2.2.1.1 n (some j) hElig
        have hNe1 : (sec ω).y n (some j) ≠ 1 := fun h1 ↦
          hj (mem_usedStackDoors_iff.mpr ⟨ω, n, h1⟩)
        rw [hBin.eq_zero_of_ne_one hNe1, mul_zero]
      rw [hZero]

/-- Corollary of `isCDDPFeasible_prunedDecision` when $|\mathcal{I}| \le \overline{I}$ and
$|\mathcal{J}| \le \overline{J}$. -/
theorem isCDDPFeasible_prunedDecision_of_card_le
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    {kStrip : ∀ i : I, KStrip i} {kStack : ∀ j : J, KStack j}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hSec : ∀ ω : Ω, P.IsScenarioSubmodelFeasible kStrip kStack ω (sec ω))
    (hI : (Fintype.card I : ℝ) ≤ P.IBar) (hJ : (Fintype.card J : ℝ) ≤ P.JBar) :
    P.IsCDDPFeasible ⟨prunedFirstStage kStrip kStack sec, sec⟩ := by
  refine P.isCDDPFeasible_prunedDecision hSec ?_ ?_
  · exact le_trans (by exact_mod_cast Finset.card_le_univ (usedStripDoors sec)) hI
  · exact le_trans (by exact_mod_cast Finset.card_le_univ (usedStackDoors sec)) hJ

/-- The `CDDP-TS` objective of the pruned decision `⟨prunedFirstStage kStrip kStack sec, sec⟩`
equals `P.prunedTotalCost kStrip kStack sec`. -/
theorem cddpObj_prunedDecision [Fintype Ω]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    (kStrip : ∀ i : I, KStrip i) (kStack : ∀ j : J, KStack j)
    (sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)) :
    P.cddpObj ⟨prunedFirstStage kStrip kStack sec, sec⟩ =
      P.prunedTotalCost kStrip kStack sec := by
  rw [P.cddpObj_eq_firstStageCost_add_expectedRecourse,
    P.firstStageCost_prunedFirstStage kStrip kStack sec, prunedTotalCost_apply]

/-- Primal upper bound from Step 3 active-door pruning: any family of scenario-submodel feasible
assignments `sec` using at most $\overline{I}$ strip doors and $\overline{J}$ stack doors yields
a valid upper bound `P.cddpOptVal ≤ P.prunedTotalCost kStrip kStack sec`. -/
theorem cddpOptVal_le_prunedTotalCost [Fintype Ω]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    {kStrip : ∀ i : I, KStrip i} {kStack : ∀ j : J, KStack j}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hSec : ∀ ω : Ω, P.IsScenarioSubmodelFeasible kStrip kStack ω (sec ω))
    (hI : ((usedStripDoors sec).card : ℝ) ≤ P.IBar)
    (hJ : ((usedStackDoors sec).card : ℝ) ≤ P.JBar) :
    P.cddpOptVal ≤ P.prunedTotalCost kStrip kStack sec := by
  rw [← P.cddpObj_prunedDecision kStrip kStack sec]
  exact P.cddpOptVal_le_cddpObj (P.isCDDPFeasible_prunedDecision hSec hI hJ)

/-- Primal upper bound $z^* \le z_1^c + \sum_{\omega \in \Omega} w^\omega z_2^\omega$ when each
scenario assignment `sec ω` attains the scenario $\omega$-submodel optimal value $z_2^\omega$. -/
theorem cddpOptVal_le_prunedInfraCost_add_expectedOptVal [Fintype Ω]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    {kStrip : ∀ i : I, KStrip i} {kStack : ∀ j : J, KStack j}
    {sec : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)}
    (hSec : ∀ ω : Ω, P.IsScenarioSubmodelFeasible kStrip kStack ω (sec ω))
    (hOpt : ∀ ω : Ω,
      P.scenarioRecourseCost ω (sec ω) = P.scenarioSubmodelOptVal kStrip kStack ω)
    (hI : ((usedStripDoors sec).card : ℝ) ≤ P.IBar)
    (hJ : ((usedStackDoors sec).card : ℝ) ≤ P.JBar) :
    P.cddpOptVal ≤ P.prunedInfraCost kStrip kStack sec +
      ∑ ω : Ω, P.w ω * P.scenarioSubmodelOptVal kStrip kStack ω := by
  have hLe := P.cddpOptVal_le_prunedTotalCost hSec hI hJ
  rw [prunedTotalCost_apply] at hLe
  simpa only [hOpt] using hLe

end PrunedCostsAndBounds

end CrossDockProblem

end ActiveDoorPruning

/-! ### 4. Cover-bound counterexample for unqualified basic-capacity completion -/

/-- Counterexample for unqualified first-stage feasibility of basic-capacity completion in
Section 4.3 (`CDDP-TS.tex`, lines 555–566): on `{ twoDoorExampleProblem with IBar := 1 }` (`2`
candidate strip doors with budget $\overline{I} = 1$, satisfying all standing cost, weight, and
capacity-ordering assumptions), a first-stage feasible design `fs` installing only strip door `0`
becomes infeasible after `completedDesignZero fs` installs basic level `0` on strip door `1`. -/
theorem erratum_completedDesign_violates_cover_when_iBar_lt_card :
    let P₁ := { twoDoorExampleProblem with IBar := 1 }
    let fs : FirstStageDesign (Fin 2) (Fin 2) (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) :=
      { α := fun i k ↦ if i = 0 ∧ k = 1 then 1 else 0
        β := fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0 }
    P₁.HasOrderedPositiveLevels ∧ P₁.HasNonnegInstallCosts ∧ P₁.HasScenarioWeights ∧
      P₁.HasNonnegNetCapacities ∧ 0 < P₁.IBar ∧ 0 < P₁.JBar ∧
      P₁.IsFirstStageFeasible fs ∧ ¬ P₁.IsFirstStageFeasible (completedDesignZero fs) := by
  intro P₁ fs
  rcases twoDoorExample_witness with ⟨hOrd, hCost, hWt, _, _, _, _⟩
  have hDS : ∀ (ω i : Fin 2), P₁.DStrip ω i ≤ 1 := fun ω i ↦ by
    fin_cases ω <;> fin_cases i <;>
      first | (change (0 : ℝ) ≤ 1; norm_num) | (change (1 / 2 : ℝ) ≤ 1; norm_num)
  have hS0 : ∀ (i : Fin 2) (k : Fin 3), 0 ≤ P₁.S i k := fun i k ↦ by
    fin_cases i <;> fin_cases k <;>
      first | (change (0 : ℝ) ≤ 10; norm_num) | (change (0 : ℝ) ≤ 4; norm_num)
            | (change (0 : ℝ) ≤ 8; norm_num)
  have hNet : P₁.HasNonnegNetCapacities :=
    ⟨fun ω i k ↦ mul_nonneg (sub_nonneg.mpr (hDS ω i)) (hS0 i k),
      fun ω j k ↦ mul_nonneg (sub_nonneg.mpr (hDS ω j)) (hS0 j k)⟩
  have hJB : P₁.JBar = 2 := rfl
  have hFs : P₁.IsFirstStageFeasible fs :=
    ⟨fun i ↦ by fin_cases i <;> simp only [Fin.sum_univ_three, fs] <;> norm_num,
      by simp only [Fin.sum_univ_two, Fin.sum_univ_three, P₁, fs]; norm_num,
      fun i k ↦ by fin_cases i <;> fin_cases k <;> simp [fs],
      fun j ↦ by fin_cases j <;> simp only [Fin.sum_univ_three, fs] <;> norm_num,
      by rw [hJB]; simp only [Fin.sum_univ_two, Fin.sum_univ_three, fs]; norm_num,
      fun j k ↦ by fin_cases j <;> fin_cases k <;> simp [fs]⟩
  have hNot : ¬ P₁.IsFirstStageFeasible (completedDesignZero fs) := by
    rw [completedDesignZero_def, P₁.isFirstStageFeasible_designOfLevels_iff]
    simp [P₁]
  exact ⟨hOrd, hCost, hWt, hNet, by norm_num [P₁], by rw [hJB]; norm_num, hFs, hNot⟩

end Papers.arxiv_2403_03686
