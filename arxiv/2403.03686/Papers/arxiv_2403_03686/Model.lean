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

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Stage Stochastic Cross-Dock Door Design Model (`CDDP-TS`)

This module formalizes the two-stage stochastic binary quadratic programming model (`CDDP-TS`)
for cross-dock door platform design under uncertainty: problem parameters and standing
well-formedness predicates, derived origin/destination commodity volumes, preprocessed eligible
strip and stack door sets, first- and second-stage decision carriers, the quadratic objective,
the generalized-assignment and capacity constraints, structural theorems (outsourcing
characterization, preprocessing exactness, unconditional feasibility, finiteness of the feasible
set, and attainment of the optimal value $z^*$), and a concrete two-door, two-scenario witness.

## Main declarations

- **Parameters & standing conditions**: `CrossDockProblem`,
  `CrossDockProblem.HasOrderedPositiveLevels`, `CrossDockProblem.HasNonnegInstallCosts`,
  `CrossDockProblem.HasScenarioWeights`.
- **Derived volumes & eligible door sets**: `CrossDockProblem.inVolume`,
  `CrossDockProblem.outVolume`, `CrossDockProblem.sum_inVolume_eq_sum_outVolume`,
  `CrossDockProblem.eligStrip`, `CrossDockProblem.eligStack`, `CrossDockProblem.eligStripAug`,
  `CrossDockProblem.eligStackAug`.
- **Decision carriers & objective**: `FirstStageDesign`, `ScenarioAssignment`, `CDDPDecision`,
  `CrossDockProblem.firstStageCost`, `CrossDockProblem.scenarioOutsourceCost`,
  `CrossDockProblem.scenarioQuadCost`, `CrossDockProblem.scenarioRecourseCost`,
  `CrossDockProblem.cddpObj`, `CrossDockProblem.cddpObj_eq_firstStageCost_add_expectedRecourse`.
- **Constraints & feasibility**: `CrossDockProblem.IsFirstStageFeasible`,
  `CrossDockProblem.IsSecondStageFeasible`,
  `CrossDockProblem.IsSecondStageFeasible.scenarioQuadCost_eq_sum_univ`,
  `CrossDockProblem.IsCDDPFeasible`, `CrossDockProblem.cddpFeasibleSet`.
- **Structural theorems**: `IsScenarioOutsourcing`, `IsOutsourcingDecision`,
  `CrossDockProblem.not_isScenarioOutsourcing_iff`,
  `CrossDockProblem.x_none_eq_zero_of_not_isScenarioOutsourcing`,
  `CrossDockProblem.y_none_eq_zero_of_not_isScenarioOutsourcing`,
  `CrossDockProblem.sum_eligStrip_x_eq_one_of_not_isScenarioOutsourcing`,
  `CrossDockProblem.sum_eligStack_y_eq_one_of_not_isScenarioOutsourcing`,
  `CrossDockProblem.eligStrip_nonempty_of_not_isScenarioOutsourcing`,
  `CrossDockProblem.eligStack_nonempty_of_not_isScenarioOutsourcing`,
  `CrossDockProblem.scenarioOutsourceCost_eq_zero_of_not_isScenarioOutsourcing`,
  `CrossDockProblem.not_isOutsourcingDecision_iff`,
  `CrossDockProblem.eq_zero_or_exists_unique_one_of_sum_le_one`,
  `CrossDockProblem.mem_eligStrip_of_raw_cap`, `CrossDockProblem.mem_eligStack_of_raw_cap`,
  `allOutsourcingDecision`, `CrossDockProblem.isCDDPFeasible_allOutsourcingDecision`,
  `CrossDockProblem.cddpFeasibleSet_nonempty`, `CrossDockProblem.cddpFeasibleSet_finite`,
  `CrossDockProblem.cddpOptVal`, `CrossDockProblem.bddBelow_cddpObj_image`,
  `CrossDockProblem.cddpOptVal_le_cddpObj`, `CrossDockProblem.exists_cddp_optimal`.
- **Concrete witness**: `twoDoorExampleProblem`, `twoDoorExampleDecision`,
  `twoDoorExample_witness`.

## Source correspondence

Corresponds to Section 2, `\eqref{CDDP-obj}` (`\eqref{Qa}`–`\eqref{Qb}`),
and `\eqref{CDDP-cons}` (`\eqref{Q1}`–`\eqref{Q130}`) of `arXiv:2403.03686v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_03686

open Optimization

/-! ### 1. Problem parameters and standing well-formedness predicates -/

/-- Parameter specification of a two-stage stochastic Cross-dock Door Design Problem (`CDDP-TS`)
with candidate strip doors `I`, stack doors `J`, scenarios `Ω`, door capacity levels `KStrip` and
`KStack`, and scenario-dependent origin and destination node types `M` and `N`. -/
@[ext]
structure CrossDockProblem (I J Ω : Type*) (KStrip : I → Type*) (KStack : J → Type*)
    (M N : Ω → Type*) where
  /-- Distance $E_{ij}$ between candidate strip door $i$ and stack door $j$. -/
  E : I → J → ℝ
  /-- Nominal capacity $S_{ki}$ of alternative level $k$ in strip door $i$. -/
  S : ∀ i : I, KStrip i → ℝ
  /-- Nominal capacity $R_{kj}$ of alternative level $k$ in stack door $j$. -/
  R : ∀ j : J, KStack j → ℝ
  /-- Upper bound $\overline{I}$ on the number of installed strip doors. -/
  IBar : ℝ
  /-- Upper bound $\overline{J}$ on the number of installed stack doors. -/
  JBar : ℝ
  /-- Strategic installation cost $F_{ki}$ of level $k$ in strip door $i$. -/
  FStrip : ∀ i : I, KStrip i → ℝ
  /-- Strategic installation cost $F_{kj}$ of level $k$ in stack door $j$. -/
  FStack : ∀ j : J, KStack j → ℝ
  /-- Outsourcing penalization parameter $F_0$ for doors $i = 0$ and $j = 0$. -/
  F0 : ℝ
  /-- Scenario likelihood weight $w^\omega$. -/
  w : Ω → ℝ
  /-- Commodity pallet volume $H_{mn}^\omega$ from origin $m$ to destination $n$
  in scenario $\omega$. -/
  H : ∀ ω : Ω, M ω → N ω → ℝ
  /-- Capacity disruption fraction $D_i^\omega$ of strip door $i$ in scenario $\omega$. -/
  DStrip : Ω → I → ℝ
  /-- Capacity disruption fraction $D_j^\omega$ of stack door $j$ in scenario $\omega$. -/
  DStack : Ω → J → ℝ
  /-- Operational handling cost $G_{minj}^\omega$, with `none` denoting outsourcing doors $0$. -/
  G : ∀ ω : Ω, M ω → Option I → N ω → Option J → ℝ

namespace CrossDockProblem

section StandingPredicates

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

/-- Standing condition that positive capacity levels ($1 \le k < k'$) have strictly increasing
nominal capacities $S_{ki} < S_{k'i}$ and $R_{kj} < R_{k'j}$. -/
def HasOrderedPositiveLevels {nStrip : I → ℕ} {nStack : J → ℕ}
    (P : CrossDockProblem I J Ω (fun i ↦ Fin (nStrip i + 1))
      (fun j ↦ Fin (nStack j + 1)) M N) : Prop :=
  (∀ (i : I) (k k' : Fin (nStrip i + 1)), 1 ≤ k.val → k < k' → P.S i k < P.S i k') ∧
    (∀ (j : J) (k k' : Fin (nStack j + 1)), 1 ≤ k.val → k < k' → P.R j k < P.R j k')

lemma hasOrderedPositiveLevels_def {nStrip : I → ℕ} {nStack : J → ℕ}
    (P : CrossDockProblem I J Ω (fun i ↦ Fin (nStrip i + 1))
      (fun j ↦ Fin (nStack j + 1)) M N) :
    P.HasOrderedPositiveLevels =
      ((∀ (i : I) (k k' : Fin (nStrip i + 1)), 1 ≤ k.val → k < k' → P.S i k < P.S i k') ∧
        (∀ (j : J) (k k' : Fin (nStack j + 1)), 1 ≤ k.val → k < k' → P.R j k < P.R j k')) :=
  rfl

@[simp, grind =] lemma hasOrderedPositiveLevels_iff {nStrip : I → ℕ} {nStack : J → ℕ}
    {P : CrossDockProblem I J Ω (fun i ↦ Fin (nStrip i + 1))
      (fun j ↦ Fin (nStack j + 1)) M N} :
    P.HasOrderedPositiveLevels ↔
      (∀ (i : I) (k k' : Fin (nStrip i + 1)), 1 ≤ k.val → k < k' → P.S i k < P.S i k') ∧
        (∀ (j : J) (k k' : Fin (nStack j + 1)), 1 ≤ k.val → k < k' → P.R j k < P.R j k') :=
  Iff.rfl

/-- Strict monotonicity of strip-door capacities on positive levels $1 \le k < k'$. -/
theorem HasOrderedPositiveLevels.s_lt {nStrip : I → ℕ} {nStack : J → ℕ}
    {P : CrossDockProblem I J Ω (fun i ↦ Fin (nStrip i + 1))
      (fun j ↦ Fin (nStack j + 1)) M N}
    (h : P.HasOrderedPositiveLevels) {i : I} {k k' : Fin (nStrip i + 1)}
    (hk : 1 ≤ k.val) (hkk' : k < k') : P.S i k < P.S i k' :=
  h.1 i k k' hk hkk'

/-- Strict monotonicity of stack-door capacities on positive levels $1 \le k < k'$. -/
theorem HasOrderedPositiveLevels.r_lt {nStrip : I → ℕ} {nStack : J → ℕ}
    {P : CrossDockProblem I J Ω (fun i ↦ Fin (nStrip i + 1))
      (fun j ↦ Fin (nStack j + 1)) M N}
    (h : P.HasOrderedPositiveLevels) {j : J} {k k' : Fin (nStack j + 1)}
    (hk : 1 ≤ k.val) (hkk' : k < k') : P.R j k < P.R j k' :=
  h.2 j k k' hk hkk'

/-- Standing condition that all strategic door installation costs $F_{ki}$ and $F_{kj}$ are
nonnegative. -/
def HasNonnegInstallCosts (P : CrossDockProblem I J Ω KStrip KStack M N) : Prop :=
  (∀ i k, 0 ≤ P.FStrip i k) ∧ (∀ j k, 0 ≤ P.FStack j k)

lemma hasNonnegInstallCosts_def (P : CrossDockProblem I J Ω KStrip KStack M N) :
    P.HasNonnegInstallCosts = ((∀ i k, 0 ≤ P.FStrip i k) ∧ (∀ j k, 0 ≤ P.FStack j k)) := rfl

@[simp, grind =] lemma hasNonnegInstallCosts_iff
    {P : CrossDockProblem I J Ω KStrip KStack M N} :
    P.HasNonnegInstallCosts ↔ (∀ i k, 0 ≤ P.FStrip i k) ∧ (∀ j k, 0 ≤ P.FStack j k) := Iff.rfl

/-- Standing condition that scenario weights $w^\omega$ are nonnegative and sum to $1$. -/
def HasScenarioWeights [Fintype Ω] (P : CrossDockProblem I J Ω KStrip KStack M N) : Prop :=
  (∀ ω : Ω, 0 ≤ P.w ω) ∧ ∑ ω : Ω, P.w ω = 1

lemma hasScenarioWeights_def [Fintype Ω] (P : CrossDockProblem I J Ω KStrip KStack M N) :
    P.HasScenarioWeights = ((∀ ω : Ω, 0 ≤ P.w ω) ∧ ∑ ω : Ω, P.w ω = 1) := rfl

@[simp, grind =] lemma hasScenarioWeights_iff [Fintype Ω]
    {P : CrossDockProblem I J Ω KStrip KStack M N} :
    P.HasScenarioWeights ↔ (∀ ω : Ω, 0 ≤ P.w ω) ∧ ∑ ω : Ω, P.w ω = 1 := Iff.rfl

end StandingPredicates

/-! ### 2. Derived volumes and updated eligible door sets -/

section VolumesAndEligibleDoors

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

/-- Total inbound commodity volume $S_m^\omega = \sum_{n \in \mathcal{N}^\omega} H_{mn}^\omega$
entering the cross-dock from origin node $m$ in scenario $\omega$. -/
def inVolume (ω : Ω) [Fintype (N ω)] (m : M ω) : ℝ := ∑ n : N ω, P.H ω m n

lemma inVolume_def (ω : Ω) [Fintype (N ω)] (m : M ω) :
    P.inVolume ω m = ∑ n : N ω, P.H ω m n := rfl

@[simp, grind =] lemma inVolume_apply (ω : Ω) [Fintype (N ω)] (m : M ω) :
    P.inVolume ω m = ∑ n : N ω, P.H ω m n := rfl

/-- Total outbound commodity volume $R_n^\omega = \sum_{m \in \mathcal{M}^\omega} H_{mn}^\omega$
exiting the cross-dock to destination node $n$ in scenario $\omega$. -/
def outVolume (ω : Ω) [Fintype (M ω)] (n : N ω) : ℝ := ∑ m : M ω, P.H ω m n

lemma outVolume_def (ω : Ω) [Fintype (M ω)] (n : N ω) :
    P.outVolume ω n = ∑ m : M ω, P.H ω m n := rfl

@[simp, grind =] lemma outVolume_apply (ω : Ω) [Fintype (M ω)] (n : N ω) :
    P.outVolume ω n = ∑ m : M ω, P.H ω m n := rfl

/-- Nonnegativity of `P.inVolume ω m` when all pallet volumes are nonnegative. -/
theorem inVolume_nonneg {ω : Ω} [Fintype (N ω)] (hH : ∀ m n, 0 ≤ P.H ω m n) (m : M ω) :
    0 ≤ P.inVolume ω m := Finset.sum_nonneg fun n _ ↦ hH m n

/-- Nonnegativity of `P.outVolume ω n` when all pallet volumes are nonnegative. -/
theorem outVolume_nonneg {ω : Ω} [Fintype (M ω)] (hH : ∀ m n, 0 ≤ P.H ω m n) (n : N ω) :
    0 ≤ P.outVolume ω n := Finset.sum_nonneg fun m _ ↦ hH m n

/-- Total pallet balance in scenario $\omega$: the sum of origin volumes equals the sum of
destination volumes. -/
theorem sum_inVolume_eq_sum_outVolume (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    ∑ m : M ω, P.inVolume ω m = ∑ n : N ω, P.outVolume ω n := by
  simp only [inVolume_apply, outVolume_apply]; exact Finset.sum_comm

/-- Updated eligible strip door set $\mathcal{I}_m^\omega \subseteq \mathcal{I}$ for origin
node $m$ in scenario $\omega$: candidate doors $i$ admitting some capacity level $k$ with
$S_m^\omega \le (1 - D_i^\omega) S_{ki}$. -/
noncomputable def eligStrip [Fintype I] (ω : Ω) [Fintype (N ω)] (m : M ω) : Finset I :=
  @Finset.filter I (fun i ↦ ∃ k : KStrip i, P.inVolume ω m ≤ (1 - P.DStrip ω i) * P.S i k)
    (Classical.decPred _) Finset.univ

lemma eligStrip_def [Fintype I] (ω : Ω) [Fintype (N ω)] (m : M ω) :
    P.eligStrip ω m = @Finset.filter I
      (fun i ↦ ∃ k : KStrip i, P.inVolume ω m ≤ (1 - P.DStrip ω i) * P.S i k)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_eligStrip_iff [Fintype I] {ω : Ω} [Fintype (N ω)]
    {m : M ω} {i : I} :
    i ∈ P.eligStrip ω m ↔ ∃ k : KStrip i, P.inVolume ω m ≤ (1 - P.DStrip ω i) * P.S i k :=
  (@Finset.mem_filter I _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

/-- Updated eligible stack door set $\mathcal{J}_n^\omega \subseteq \mathcal{J}$ for
destination node $n$ in scenario $\omega$: candidate doors $j$ admitting some capacity level $k$
with $R_n^\omega \le (1 - D_j^\omega) R_{kj}$. -/
noncomputable def eligStack [Fintype J] (ω : Ω) [Fintype (M ω)] (n : N ω) : Finset J :=
  @Finset.filter J (fun j ↦ ∃ k : KStack j, P.outVolume ω n ≤ (1 - P.DStack ω j) * P.R j k)
    (Classical.decPred _) Finset.univ

lemma eligStack_def [Fintype J] (ω : Ω) [Fintype (M ω)] (n : N ω) :
    P.eligStack ω n = @Finset.filter J
      (fun j ↦ ∃ k : KStack j, P.outVolume ω n ≤ (1 - P.DStack ω j) * P.R j k)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_eligStack_iff [Fintype J] {ω : Ω} [Fintype (M ω)]
    {n : N ω} {j : J} :
    j ∈ P.eligStack ω n ↔ ∃ k : KStack j, P.outVolume ω n ≤ (1 - P.DStack ω j) * P.R j k :=
  (@Finset.mem_filter J _ (Classical.decPred _) Finset.univ j).trans
    (and_iff_right (Finset.mem_univ j))

/-- Augmented eligible strip door set $\mathcal{I}_m^\omega \cup \{0\}$, where `none` represents
the inbound outsourcing door $i = 0$. -/
noncomputable def eligStripAug [Fintype I] (ω : Ω) [Fintype (N ω)] (m : M ω) :
    Finset (Option I) :=
  Finset.cons none ((P.eligStrip ω m).map ⟨Option.some, Option.some_injective I⟩) (by simp)

lemma eligStripAug_def [Fintype I] (ω : Ω) [Fintype (N ω)] (m : M ω) :
    P.eligStripAug ω m = Finset.cons none
      ((P.eligStrip ω m).map ⟨Option.some, Option.some_injective I⟩) (by simp) := rfl

@[simp, grind =] lemma mem_eligStripAug_iff [Fintype I] {ω : Ω} [Fintype (N ω)]
    {m : M ω} {o : Option I} :
    o ∈ P.eligStripAug ω m ↔ o = none ∨ ∃ i ∈ P.eligStrip ω m, o = some i := by
  simp [eligStripAug_def, eq_comm]

/-- The inbound outsourcing door `none` ($i = 0$) belongs to $\mathcal{I}_m^\omega \cup \{0\}$. -/
theorem none_mem_eligStripAug [Fintype I] (ω : Ω) [Fintype (N ω)] (m : M ω) :
    none ∈ P.eligStripAug ω m := by simp [eligStripAug_def]

/-- Door `some i` belongs to $\mathcal{I}_m^\omega \cup \{0\}$ iff $i \in \mathcal{I}_m^\omega$. -/
theorem some_mem_eligStripAug_iff [Fintype I] {ω : Ω} [Fintype (N ω)]
    {m : M ω} {i : I} :
    some i ∈ P.eligStripAug ω m ↔ i ∈ P.eligStrip ω m := by simp [eligStripAug_def]

/-- Summation splitting over $\mathcal{I}_m^\omega \cup \{0\}$. -/
theorem sum_eligStripAug [Fintype I] (ω : Ω) [Fintype (N ω)] (m : M ω) (f : Option I → ℝ) :
    ∑ o ∈ P.eligStripAug ω m, f o = f none + ∑ i ∈ P.eligStrip ω m, f (some i) := by
  rw [eligStripAug_def, Finset.sum_cons, Finset.sum_map]; rfl

/-- Augmented eligible stack door set $\mathcal{J}_n^\omega \cup \{0\}$, where `none` represents
the outbound outsourcing door $j = 0$. -/
noncomputable def eligStackAug [Fintype J] (ω : Ω) [Fintype (M ω)] (n : N ω) :
    Finset (Option J) :=
  Finset.cons none ((P.eligStack ω n).map ⟨Option.some, Option.some_injective J⟩) (by simp)

lemma eligStackAug_def [Fintype J] (ω : Ω) [Fintype (M ω)] (n : N ω) :
    P.eligStackAug ω n = Finset.cons none
      ((P.eligStack ω n).map ⟨Option.some, Option.some_injective J⟩) (by simp) := rfl

@[simp, grind =] lemma mem_eligStackAug_iff [Fintype J] {ω : Ω} [Fintype (M ω)]
    {n : N ω} {o : Option J} :
    o ∈ P.eligStackAug ω n ↔ o = none ∨ ∃ j ∈ P.eligStack ω n, o = some j := by
  simp [eligStackAug_def, eq_comm]

/-- The outbound outsourcing door `none` ($j = 0$) belongs to $\mathcal{J}_n^\omega \cup \{0\}$. -/
theorem none_mem_eligStackAug [Fintype J] (ω : Ω) [Fintype (M ω)] (n : N ω) :
    none ∈ P.eligStackAug ω n := by simp [eligStackAug_def]

/-- Door `some j` belongs to $\mathcal{J}_n^\omega \cup \{0\}$ iff $j \in \mathcal{J}_n^\omega$. -/
theorem some_mem_eligStackAug_iff [Fintype J] {ω : Ω} [Fintype (M ω)]
    {n : N ω} {j : J} :
    some j ∈ P.eligStackAug ω n ↔ j ∈ P.eligStack ω n := by simp [eligStackAug_def]

/-- Summation splitting over $\mathcal{J}_n^\omega \cup \{0\}$. -/
theorem sum_eligStackAug [Fintype J] (ω : Ω) [Fintype (M ω)] (n : N ω) (f : Option J → ℝ) :
    ∑ o ∈ P.eligStackAug ω n, f o = f none + ∑ j ∈ P.eligStack ω n, f (some j) := by
  rw [eligStackAug_def, Finset.sum_cons, Finset.sum_map]; rfl

end VolumesAndEligibleDoors

end CrossDockProblem

/-! ### 3. Decision variables and objective function -/

/-- First-stage strategic infrastructure design variables $(\alpha, \beta)$ selecting installation
capacity levels for strip doors `I` and stack doors `J`. -/
@[ext]
structure FirstStageDesign (I J : Type*) (KStrip : I → Type*) (KStack : J → Type*) where
  /-- Binary indicator $\alpha_{ki}$ equal to $1$ if level $k$ is installed in strip door $i$. -/
  α : ∀ i : I, KStrip i → ℝ
  /-- Binary indicator $\beta_{kj}$ equal to $1$ if level $k$ is installed in stack door $j$. -/
  β : ∀ j : J, KStack j → ℝ

/-- Second-stage scenario assignment variables $(\alpha_0^\omega, \beta_0^\omega, x^\omega,
y^\omega)$ for scenario $\omega$ with origin nodes `Mω` and destination nodes `Nω`. -/
@[ext]
structure ScenarioAssignment (I J Mω Nω : Type*) where
  /-- Inbound outsourcing activation indicator $\alpha_0^\omega$. -/
  α0 : ℝ
  /-- Outbound outsourcing activation indicator $\beta_0^\omega$. -/
  β0 : ℝ
  /-- Origin-to-strip-door assignment indicator $x_{mi}^\omega$ (`none` denotes door $0$). -/
  x : Mω → Option I → ℝ
  /-- Destination-to-stack-door assignment indicator $y_{nj}^\omega$ (`none` denotes door $0$). -/
  y : Nω → Option J → ℝ

/-- Complete two-stage decision for the stochastic Cross-dock Door Design Problem (`CDDP-TS`). -/
@[ext]
structure CDDPDecision (I J Ω : Type*) (KStrip : I → Type*) (KStack : J → Type*)
    (M N : Ω → Type*) where
  /-- First-stage infrastructure design $(\alpha, \beta)$. -/
  firstStage : FirstStageDesign I J KStrip KStack
  /-- Second-stage scenario assignments $(\alpha_0^\omega, \beta_0^\omega, x^\omega, y^\omega)$
  for each scenario $\omega \in \Omega$. -/
  secondStage : ∀ ω : Ω, ScenarioAssignment I J (M ω) (N ω)

namespace CrossDockProblem

section Objective

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

/-- First-stage strategic door installation cost
$\sum_{i, k} F_{ki} \alpha_{ki} + \sum_{j, k} F_{kj} \beta_{kj}$. -/
def firstStageCost [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (fs : FirstStageDesign I J KStrip KStack) : ℝ :=
  (∑ i : I, ∑ k : KStrip i, P.FStrip i k * fs.α i k) +
    (∑ j : J, ∑ k : KStack j, P.FStack j k * fs.β j k)

lemma firstStageCost_def [Fintype I] [Fintype J]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (fs : FirstStageDesign I J KStrip KStack) :
    P.firstStageCost fs = (∑ i : I, ∑ k : KStrip i, P.FStrip i k * fs.α i k) +
      (∑ j : J, ∑ k : KStack j, P.FStack j k * fs.β j k) := rfl

@[simp, grind =] lemma firstStageCost_apply [Fintype I] [Fintype J]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    (fs : FirstStageDesign I J KStrip KStack) :
    P.firstStageCost fs = (∑ i : I, ∑ k : KStrip i, P.FStrip i k * fs.α i k) +
      (∑ j : J, ∑ k : KStack j, P.FStack j k * fs.β j k) := rfl

/-- Scenario outsourcing penalty $F_0 (\alpha_0^\omega + \beta_0^\omega)$. -/
def scenarioOutsourceCost {Mω Nω : Type*} (sa : ScenarioAssignment I J Mω Nω) : ℝ :=
  P.F0 * (sa.α0 + sa.β0)

lemma scenarioOutsourceCost_def {Mω Nω : Type*} (sa : ScenarioAssignment I J Mω Nω) :
    P.scenarioOutsourceCost sa = P.F0 * (sa.α0 + sa.β0) := rfl

@[simp, grind =] lemma scenarioOutsourceCost_apply {Mω Nω : Type*}
    (sa : ScenarioAssignment I J Mω Nω) :
    P.scenarioOutsourceCost sa = P.F0 * (sa.α0 + sa.β0) := rfl

/-- Scenario binary quadratic node-to-door handling cost
$\sum_m \sum_{i \in \mathcal{I}_m^\omega \cup \{0\}} \sum_n
\sum_{j \in \mathcal{J}_n^\omega \cup \{0\}} G_{minj}^\omega x_{mi}^\omega y_{nj}^\omega$. -/
noncomputable def scenarioQuadCost [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) : ℝ :=
  ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
    P.G ω m i n j * sa.x m i * sa.y n j

lemma scenarioQuadCost_def [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) :
    P.scenarioQuadCost ω sa =
      ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        P.G ω m i n j * sa.x m i * sa.y n j := rfl

@[simp, grind =] lemma scenarioQuadCost_apply [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) :
    P.scenarioQuadCost ω sa =
      ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        P.G ω m i n j * sa.x m i * sa.y n j := rfl

/-- Total second-stage scenario recourse cost combining outsourcing penalty and quadratic
handling cost. -/
noncomputable def scenarioRecourseCost [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) : ℝ :=
  P.scenarioOutsourceCost sa + P.scenarioQuadCost ω sa

lemma scenarioRecourseCost_def [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) :
    P.scenarioRecourseCost ω sa = P.scenarioOutsourceCost sa + P.scenarioQuadCost ω sa := rfl

@[simp, grind =] lemma scenarioRecourseCost_apply [Fintype I] [Fintype J]
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) :
    P.scenarioRecourseCost ω sa = P.scenarioOutsourceCost sa + P.scenarioQuadCost ω sa := rfl

section FullObjective
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Full two-stage objective function of `CDDP-TS`, combining first-stage door construction
costs, expected outsourcing penalty, and expected quadratic node-to-door handling costs. -/
noncomputable def cddpObj (d : CDDPDecision I J Ω KStrip KStack M N) : ℝ :=
  P.firstStageCost d.firstStage +
    (∑ ω : Ω, P.w ω * P.scenarioOutsourceCost (d.secondStage ω)) +
    (∑ ω : Ω, P.w ω * P.scenarioQuadCost ω (d.secondStage ω))

lemma cddpObj_def (d : CDDPDecision I J Ω KStrip KStack M N) :
    P.cddpObj d = P.firstStageCost d.firstStage +
      (∑ ω : Ω, P.w ω * P.scenarioOutsourceCost (d.secondStage ω)) +
      (∑ ω : Ω, P.w ω * P.scenarioQuadCost ω (d.secondStage ω)) := rfl

@[simp, grind =] lemma cddpObj_apply (d : CDDPDecision I J Ω KStrip KStack M N) :
    P.cddpObj d = P.firstStageCost d.firstStage +
      (∑ ω : Ω, P.w ω * P.scenarioOutsourceCost (d.secondStage ω)) +
      (∑ ω : Ω, P.w ω * P.scenarioQuadCost ω (d.secondStage ω)) := rfl

/-- Decomposition of `P.cddpObj d` into first-stage construction cost plus expected
scenario recourse cost. -/
theorem cddpObj_eq_firstStageCost_add_expectedRecourse (d : CDDPDecision I J Ω KStrip KStack M N) :
    P.cddpObj d = P.firstStageCost d.firstStage +
      ∑ ω : Ω, P.w ω * P.scenarioRecourseCost ω (d.secondStage ω) := by
  simp only [cddpObj_apply, scenarioRecourseCost_apply, mul_add, Finset.sum_add_distrib]; ring

end FullObjective

end Objective

/-! ### 4. First-stage, second-stage, and full CDDP-TS feasibility constraints -/

section Constraints

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]

/-- First-stage feasibility of a design `fs`: clique, cover, and binary constraints for both
strip and stack doors. -/
def IsFirstStageFeasible (fs : FirstStageDesign I J KStrip KStack) : Prop :=
  (∀ i : I, ∑ k : KStrip i, fs.α i k ≤ 1) ∧
  (∑ i : I, ∑ k : KStrip i, fs.α i k ≤ P.IBar) ∧
  (∀ i k, IsBinary (fs.α i k)) ∧
  (∀ j : J, ∑ k : KStack j, fs.β j k ≤ 1) ∧
  (∑ j : J, ∑ k : KStack j, fs.β j k ≤ P.JBar) ∧
  (∀ j k, IsBinary (fs.β j k))

lemma isFirstStageFeasible_def (fs : FirstStageDesign I J KStrip KStack) :
    P.IsFirstStageFeasible fs = ((∀ i : I, ∑ k : KStrip i, fs.α i k ≤ 1) ∧
      (∑ i : I, ∑ k : KStrip i, fs.α i k ≤ P.IBar) ∧ (∀ i k, IsBinary (fs.α i k)) ∧
      (∀ j : J, ∑ k : KStack j, fs.β j k ≤ 1) ∧
      (∑ j : J, ∑ k : KStack j, fs.β j k ≤ P.JBar) ∧ (∀ j k, IsBinary (fs.β j k))) := rfl

@[simp, grind =] lemma isFirstStageFeasible_iff {fs : FirstStageDesign I J KStrip KStack} :
    P.IsFirstStageFeasible fs ↔ (∀ i : I, ∑ k : KStrip i, fs.α i k ≤ 1) ∧
      (∑ i : I, ∑ k : KStrip i, fs.α i k ≤ P.IBar) ∧ (∀ i k, IsBinary (fs.α i k)) ∧
      (∀ j : J, ∑ k : KStack j, fs.β j k ≤ 1) ∧
      (∑ j : J, ∑ k : KStack j, fs.β j k ≤ P.JBar) ∧ (∀ j k, IsBinary (fs.β j k)) := Iff.rfl

section FirstStageProjections
variable {P} {fs : FirstStageDesign I J KStrip KStack}

/-- Strip-door clique constraint: at most one capacity level per strip door. -/
theorem IsFirstStageFeasible.strip_clique (h : P.IsFirstStageFeasible fs) (i : I) :
    ∑ k : KStrip i, fs.α i k ≤ 1 := h.1 i

/-- Strip-door cover constraint: total installed strip doors at most $\overline{I}$. -/
theorem IsFirstStageFeasible.strip_cover (h : P.IsFirstStageFeasible fs) :
    ∑ i : I, ∑ k : KStrip i, fs.α i k ≤ P.IBar := h.2.1

/-- Integrality of strip-door installation indicators $\alpha_{ki} \in \{0, 1\}$. -/
theorem IsFirstStageFeasible.strip_binary (h : P.IsFirstStageFeasible fs) (i : I)
    (k : KStrip i) : IsBinary (fs.α i k) := h.2.2.1 i k

/-- Stack-door clique constraint: at most one capacity level per stack door. -/
theorem IsFirstStageFeasible.stack_clique (h : P.IsFirstStageFeasible fs) (j : J) :
    ∑ k : KStack j, fs.β j k ≤ 1 := h.2.2.2.1 j

/-- Stack-door cover constraint: total installed stack doors at most $\overline{J}$. -/
theorem IsFirstStageFeasible.stack_cover (h : P.IsFirstStageFeasible fs) :
    ∑ j : J, ∑ k : KStack j, fs.β j k ≤ P.JBar := h.2.2.2.2.1

/-- Integrality of stack-door installation indicators $\beta_{kj} \in \{0, 1\}$. -/
theorem IsFirstStageFeasible.stack_binary (h : P.IsFirstStageFeasible fs) (j : J)
    (k : KStack j) : IsBinary (fs.β j k) := h.2.2.2.2.2 j k

end FirstStageProjections

/-- Second-stage feasibility of a scenario assignment `sa` in scenario `ω` given first-stage
design `fs`: net capacity inequalities, generalized assignment and outsourcing linking
constraints, binary domains on eligible pairs, zero normalization outside eligible door sets,
and binary outsourcing indicators. -/
def IsSecondStageFeasible (fs : FirstStageDesign I J KStrip KStack)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)]
    (sa : ScenarioAssignment I J (M ω) (N ω)) : Prop :=
  (∀ i : I,
    ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m) (Classical.decPred _) Finset.univ,
      P.inVolume ω m * sa.x m (some i) ≤
      (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k) ∧
  (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
  ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, IsBinary (sa.x m i)) ∧
    (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
  (∀ j : J,
    ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n) (Classical.decPred _) Finset.univ,
      P.outVolume ω n * sa.y n (some j) ≤
      (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k) ∧
  (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
  ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, IsBinary (sa.y n j)) ∧
    (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
  (IsBinary sa.α0 ∧ IsBinary sa.β0)

lemma isSecondStageFeasible_def (fs : FirstStageDesign I J KStrip KStack)
    (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] (sa : ScenarioAssignment I J (M ω) (N ω)) :
    P.IsSecondStageFeasible fs ω sa =
      ((∀ i : I, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ, P.inVolume ω m * sa.x m (some i) ≤
          (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k) ∧
      (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
      ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, IsBinary (sa.x m i)) ∧
        (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
      (∀ j : J, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ, P.outVolume ω n * sa.y n (some j) ≤
          (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k) ∧
      (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
      ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, IsBinary (sa.y n j)) ∧
        (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
      (IsBinary sa.α0 ∧ IsBinary sa.β0)) := rfl

@[simp, grind =] lemma isSecondStageFeasible_iff {fs : FirstStageDesign I J KStrip KStack}
    {ω : Ω} [Fintype (M ω)] [Fintype (N ω)] {sa : ScenarioAssignment I J (M ω) (N ω)} :
    P.IsSecondStageFeasible fs ω sa ↔
      (∀ i : I, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ, P.inVolume ω m * sa.x m (some i) ≤
          (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k) ∧
      (∀ m : M ω, sa.x m none ≤ sa.α0 ∧ ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1) ∧
      ((∀ m : M ω, ∀ i ∈ P.eligStripAug ω m, IsBinary (sa.x m i)) ∧
        (∀ m : M ω, ∀ i ∉ P.eligStripAug ω m, sa.x m i = 0)) ∧
      (∀ j : J, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ, P.outVolume ω n * sa.y n (some j) ≤
          (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k) ∧
      (∀ n : N ω, sa.y n none ≤ sa.β0 ∧ ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1) ∧
      ((∀ n : N ω, ∀ j ∈ P.eligStackAug ω n, IsBinary (sa.y n j)) ∧
        (∀ n : N ω, ∀ j ∉ P.eligStackAug ω n, sa.y n j = 0)) ∧
      (IsBinary sa.α0 ∧ IsBinary sa.β0) := Iff.rfl

section SecondStageProjections

variable {P} {fs : FirstStageDesign I J KStrip KStack} {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
  {sa : ScenarioAssignment I J (M ω) (N ω)}

/-- Strip-door net capacity constraint in scenario $\omega$. -/
theorem IsSecondStageFeasible.strip_cap (h : P.IsSecondStageFeasible fs ω sa) (i : I) :
    ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m) (Classical.decPred _) Finset.univ,
      P.inVolume ω m * sa.x m (some i) ≤
      (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k := h.1 i

/-- Linking inequality $x_{m0}^\omega \le \alpha_0^\omega$ for origin outsourcing. -/
theorem IsSecondStageFeasible.x_outsource_le (h : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) : sa.x m none ≤ sa.α0 := (h.2.1 m).1

/-- Origin assignment equality $\sum_{i \in \mathcal{I}_m^\omega \cup \{0\}} x_{mi}^\omega = 1$. -/
theorem IsSecondStageFeasible.x_sum_elig (h : P.IsSecondStageFeasible fs ω sa) (m : M ω) :
    ∑ i ∈ P.eligStripAug ω m, sa.x m i = 1 := (h.2.1 m).2

/-- Binary integrality of $x_{mi}^\omega$ for eligible pairs
$i \in \mathcal{I}_m^\omega \cup \{0\}$. -/
theorem IsSecondStageFeasible.x_binary_elig (h : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) {i : Option I} (hi : i ∈ P.eligStripAug ω m) : IsBinary (sa.x m i) :=
  h.2.2.1.1 m i hi

/-- Normalization $x_{mi}^\omega = 0$ for ineligible pairs
$i \notin \mathcal{I}_m^\omega \cup \{0\}$. -/
theorem IsSecondStageFeasible.x_zero_not_elig (h : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) {i : Option I} (hi : i ∉ P.eligStripAug ω m) : sa.x m i = 0 :=
  h.2.2.1.2 m i hi

/-- Stack-door net capacity constraint in scenario $\omega$. -/
theorem IsSecondStageFeasible.stack_cap (h : P.IsSecondStageFeasible fs ω sa) (j : J) :
    ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n) (Classical.decPred _) Finset.univ,
      P.outVolume ω n * sa.y n (some j) ≤
      (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k := h.2.2.2.1 j

/-- Linking inequality $y_{n0}^\omega \le \beta_0^\omega$ for destination outsourcing. -/
theorem IsSecondStageFeasible.y_outsource_le (h : P.IsSecondStageFeasible fs ω sa)
    (n : N ω) : sa.y n none ≤ sa.β0 := (h.2.2.2.2.1 n).1

/-- Destination assignment equality
$\sum_{j \in \mathcal{J}_n^\omega \cup \{0\}} y_{nj}^\omega = 1$. -/
theorem IsSecondStageFeasible.y_sum_elig (h : P.IsSecondStageFeasible fs ω sa) (n : N ω) :
    ∑ j ∈ P.eligStackAug ω n, sa.y n j = 1 := (h.2.2.2.2.1 n).2

/-- Binary integrality of $y_{nj}^\omega$ for eligible pairs
$j \in \mathcal{J}_n^\omega \cup \{0\}$. -/
theorem IsSecondStageFeasible.y_binary_elig (h : P.IsSecondStageFeasible fs ω sa)
    (n : N ω) {j : Option J} (hj : j ∈ P.eligStackAug ω n) : IsBinary (sa.y n j) :=
  h.2.2.2.2.2.1.1 n j hj

/-- Normalization $y_{nj}^\omega = 0$ for ineligible pairs
$j \notin \mathcal{J}_n^\omega \cup \{0\}$. -/
theorem IsSecondStageFeasible.y_zero_not_elig (h : P.IsSecondStageFeasible fs ω sa)
    (n : N ω) {j : Option J} (hj : j ∉ P.eligStackAug ω n) : sa.y n j = 0 :=
  h.2.2.2.2.2.1.2 n j hj

/-- Binary integrality of the inbound outsourcing indicator $\alpha_0^\omega \in \{0, 1\}$. -/
theorem IsSecondStageFeasible.α0_binary (h : P.IsSecondStageFeasible fs ω sa) :
    IsBinary sa.α0 := h.2.2.2.2.2.2.1

/-- Binary integrality of the outbound outsourcing indicator $\beta_0^\omega \in \{0, 1\}$. -/
theorem IsSecondStageFeasible.β0_binary (h : P.IsSecondStageFeasible fs ω sa) :
    IsBinary sa.β0 := h.2.2.2.2.2.2.2

/-- Every coordinate $x_{mi}^\omega$ of a second-stage feasible assignment is binary. -/
theorem IsSecondStageFeasible.x_binary (h : P.IsSecondStageFeasible fs ω sa)
    (m : M ω) (i : Option I) : IsBinary (sa.x m i) := by
  by_cases hi : i ∈ P.eligStripAug ω m
  · exact h.x_binary_elig m hi
  · rw [h.x_zero_not_elig m hi]; exact isBinary_zero

/-- Every coordinate $y_{nj}^\omega$ of a second-stage feasible assignment is binary. -/
theorem IsSecondStageFeasible.y_binary (h : P.IsSecondStageFeasible fs ω sa)
    (n : N ω) (j : Option J) : IsBinary (sa.y n j) := by
  by_cases hj : j ∈ P.eligStackAug ω n
  · exact h.y_binary_elig n hj
  · rw [h.y_zero_not_elig n hj]; exact isBinary_zero

/-- Sum of $x_{mi}^\omega$ over all $i \in \mathrm{Option}\, I$ equals $1$. -/
theorem IsSecondStageFeasible.x_sum_univ (h : P.IsSecondStageFeasible fs ω sa) (m : M ω) :
    ∑ i : Option I, sa.x m i = 1 := by
  rw [← h.x_sum_elig m]
  exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ h.x_zero_not_elig m hi).symm

/-- Sum of $y_{nj}^\omega$ over all $j \in \mathrm{Option}\, J$ equals $1$. -/
theorem IsSecondStageFeasible.y_sum_univ (h : P.IsSecondStageFeasible fs ω sa) (n : N ω) :
    ∑ j : Option J, sa.y n j = 1 := by
  rw [← h.y_sum_elig n]
  exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ h.y_zero_not_elig n hj).symm

/-- Under second-stage feasibility, the filtered strip-door volume sum coincides with the full
sum over all origin nodes $m \in \mathcal{M}^\omega$. -/
theorem IsSecondStageFeasible.sum_filter_inVolume_mul_x_eq
    (h : P.IsSecondStageFeasible fs ω sa) (i : I) :
    ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m) (Classical.decPred _) Finset.univ,
      P.inVolume ω m * sa.x m (some i) =
      ∑ m : M ω, P.inVolume ω m * sa.x m (some i) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
  have hZero : sa.x m (some i) = 0 :=
    h.x_zero_not_elig m (by simpa [some_mem_eligStripAug_iff] using hm)
  simp [hZero]

/-- Strip-door net capacity inequality summed over all origin nodes $m \in \mathcal{M}^\omega$. -/
theorem IsSecondStageFeasible.strip_cap_univ (h : P.IsSecondStageFeasible fs ω sa) (i : I) :
    ∑ m : M ω, P.inVolume ω m * sa.x m (some i) ≤
      (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k := by
  rw [← h.sum_filter_inVolume_mul_x_eq i]; exact h.strip_cap i

/-- Under second-stage feasibility, the filtered stack-door volume sum coincides with the full
sum over all destination nodes $n \in \mathcal{N}^\omega$. -/
theorem IsSecondStageFeasible.sum_filter_outVolume_mul_y_eq
    (h : P.IsSecondStageFeasible fs ω sa) (j : J) :
    ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n) (Classical.decPred _) Finset.univ,
      P.outVolume ω n * sa.y n (some j) =
      ∑ n : N ω, P.outVolume ω n * sa.y n (some j) := by
  refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn ↦ ?_
  have hZero : sa.y n (some j) = 0 :=
    h.y_zero_not_elig n (by simpa [some_mem_eligStackAug_iff] using hn)
  simp [hZero]

/-- Stack-door net capacity inequality summed over all destination nodes
$n \in \mathcal{N}^\omega$. -/
theorem IsSecondStageFeasible.stack_cap_univ (h : P.IsSecondStageFeasible fs ω sa) (j : J) :
    ∑ n : N ω, P.outVolume ω n * sa.y n (some j) ≤
      (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k := by
  rw [← h.sum_filter_outVolume_mul_y_eq j]; exact h.stack_cap j

/-- Under second-stage feasibility, `P.scenarioQuadCost ω sa` agrees with the full sum over
`Option I` and `Option J`. -/
theorem IsSecondStageFeasible.scenarioQuadCost_eq_sum_univ
    (h : P.IsSecondStageFeasible fs ω sa) :
    P.scenarioQuadCost ω sa =
      ∑ m : M ω, ∑ i : Option I, ∑ n : N ω, ∑ j : Option J,
        P.G ω m i n j * sa.x m i * sa.y n j := by
  rw [scenarioQuadCost_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [h.x_zero_not_elig m hi]]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [h.y_zero_not_elig n hj]

end SecondStageProjections

section FullFeasibility
variable [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Full two-stage feasibility of a decision `d` for `CDDP-TS`. -/
def IsCDDPFeasible (d : CDDPDecision I J Ω KStrip KStack M N) : Prop :=
  P.IsFirstStageFeasible d.firstStage ∧
    ∀ ω : Ω, P.IsSecondStageFeasible d.firstStage ω (d.secondStage ω)

lemma isCDDPFeasible_def (d : CDDPDecision I J Ω KStrip KStack M N) :
    P.IsCDDPFeasible d = (P.IsFirstStageFeasible d.firstStage ∧
      ∀ ω : Ω, P.IsSecondStageFeasible d.firstStage ω (d.secondStage ω)) := rfl

@[simp, grind =] lemma isCDDPFeasible_iff {d : CDDPDecision I J Ω KStrip KStack M N} :
    P.IsCDDPFeasible d ↔ P.IsFirstStageFeasible d.firstStage ∧
      ∀ ω : Ω, P.IsSecondStageFeasible d.firstStage ω (d.secondStage ω) := Iff.rfl

/-- Projection to first-stage feasibility from `P.IsCDDPFeasible d`. -/
theorem IsCDDPFeasible.firstStage_feasible {P : CrossDockProblem I J Ω KStrip KStack M N}
    {d : CDDPDecision I J Ω KStrip KStack M N} (h : P.IsCDDPFeasible d) :
    P.IsFirstStageFeasible d.firstStage := h.1

/-- Projection to scenario `ω` second-stage feasibility from `P.IsCDDPFeasible d`. -/
theorem IsCDDPFeasible.secondStage_feasible {P : CrossDockProblem I J Ω KStrip KStack M N}
    {d : CDDPDecision I J Ω KStrip KStack M N} (h : P.IsCDDPFeasible d) (ω : Ω) :
    P.IsSecondStageFeasible d.firstStage ω (d.secondStage ω) := h.2 ω

/-- The feasible set of `CDDP-TS` decisions. -/
def cddpFeasibleSet : Set (CDDPDecision I J Ω KStrip KStack M N) := {d | P.IsCDDPFeasible d}

lemma cddpFeasibleSet_def : P.cddpFeasibleSet = {d | P.IsCDDPFeasible d} := rfl

@[simp, grind =] lemma mem_cddpFeasibleSet_iff {d : CDDPDecision I J Ω KStrip KStack M N} :
    d ∈ P.cddpFeasibleSet ↔ P.IsCDDPFeasible d := Iff.rfl

end FullFeasibility

end Constraints

end CrossDockProblem

/-! ### 5. Structural theorems of the CDDP-TS model -/

section Outsourcing

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

/-- Predicate asserting that a scenario assignment `sa` uses an inbound or outbound outsourcing
door (`α0 = 1` or `β0 = 1`). -/
def IsScenarioOutsourcing {Mω Nω : Type*} (sa : ScenarioAssignment I J Mω Nω) : Prop :=
  sa.α0 = 1 ∨ sa.β0 = 1

lemma isScenarioOutsourcing_def {Mω Nω : Type*} (sa : ScenarioAssignment I J Mω Nω) :
    IsScenarioOutsourcing sa = (sa.α0 = 1 ∨ sa.β0 = 1) := rfl

@[simp, grind =] lemma isScenarioOutsourcing_iff {Mω Nω : Type*}
    {sa : ScenarioAssignment I J Mω Nω} :
    IsScenarioOutsourcing sa ↔ sa.α0 = 1 ∨ sa.β0 = 1 := Iff.rfl

/-- Predicate asserting that a two-stage decision `d` uses outsourcing in at least one
scenario `ω : Ω`. -/
def IsOutsourcingDecision (d : CDDPDecision I J Ω KStrip KStack M N) : Prop :=
  ∃ ω : Ω, IsScenarioOutsourcing (d.secondStage ω)

lemma isOutsourcingDecision_def (d : CDDPDecision I J Ω KStrip KStack M N) :
    IsOutsourcingDecision d = (∃ ω : Ω, IsScenarioOutsourcing (d.secondStage ω)) := rfl

@[simp, grind =] lemma isOutsourcingDecision_iff
    {d : CDDPDecision I J Ω KStrip KStack M N} :
    IsOutsourcingDecision d ↔ ∃ ω : Ω, IsScenarioOutsourcing (d.secondStage ω) := Iff.rfl

end Outsourcing

namespace CrossDockProblem

section OutsourcingTheorems

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable {P : CrossDockProblem I J Ω KStrip KStack M N}
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
variable {fs : FirstStageDesign I J KStrip KStack} {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]
variable {sa : ScenarioAssignment I J (M ω) (N ω)}

/-- For a second-stage feasible assignment, non-outsourcing is equivalent to
$\alpha_0^\omega = 0 \land \beta_0^\omega = 0$. -/
theorem not_isScenarioOutsourcing_iff (h : P.IsSecondStageFeasible fs ω sa) :
    ¬ IsScenarioOutsourcing sa ↔ sa.α0 = 0 ∧ sa.β0 = 0 := by
  rw [isScenarioOutsourcing_iff, not_or]
  refine ⟨fun ⟨hα, hβ⟩ ↦ ⟨h.α0_binary.eq_zero_of_ne_one hα, h.β0_binary.eq_zero_of_ne_one hβ⟩,
    fun ⟨hα, hβ⟩ ↦ ⟨by rw [hα]; norm_num, by rw [hβ]; norm_num⟩⟩

/-- In a non-outsourcing second-stage feasible solution, every origin outsourcing variable
$x_{m0}^\omega$ vanishes. -/
theorem x_none_eq_zero_of_not_isScenarioOutsourcing (h : P.IsSecondStageFeasible fs ω sa)
    (hNonOut : ¬ IsScenarioOutsourcing sa) (m : M ω) : sa.x m none = 0 := by
  have hα0 : sa.α0 = 0 := ((not_isScenarioOutsourcing_iff h).mp hNonOut).1
  have hLe : sa.x m none ≤ 0 := hα0 ▸ h.x_outsource_le m
  have hNonneg : 0 ≤ sa.x m none := (h.x_binary m none).nonneg
  linarith

/-- In a non-outsourcing second-stage feasible solution, every destination outsourcing variable
$y_{n0}^\omega$ vanishes. -/
theorem y_none_eq_zero_of_not_isScenarioOutsourcing (h : P.IsSecondStageFeasible fs ω sa)
    (hNonOut : ¬ IsScenarioOutsourcing sa) (n : N ω) : sa.y n none = 0 := by
  have hβ0 : sa.β0 = 0 := ((not_isScenarioOutsourcing_iff h).mp hNonOut).2
  have hLe : sa.y n none ≤ 0 := hβ0 ▸ h.y_outsource_le n
  have hNonneg : 0 ≤ sa.y n none := (h.y_binary n none).nonneg
  linarith

/-- In a non-outsourcing second-stage feasible solution, each origin $m$ is assigned to an
eligible physical strip door: $\sum_{i \in \mathcal{I}_m^\omega} x_{mi}^\omega = 1$. -/
theorem sum_eligStrip_x_eq_one_of_not_isScenarioOutsourcing (h : P.IsSecondStageFeasible fs ω sa)
    (hNonOut : ¬ IsScenarioOutsourcing sa) (m : M ω) :
    ∑ i ∈ P.eligStrip ω m, sa.x m (some i) = 1 := by
  have hSum := h.x_sum_elig m
  rw [P.sum_eligStripAug ω m (sa.x m), x_none_eq_zero_of_not_isScenarioOutsourcing h hNonOut m,
    zero_add] at hSum
  exact hSum

/-- In a non-outsourcing second-stage feasible solution, each destination $n$ is assigned to an
eligible physical stack door: $\sum_{j \in \mathcal{J}_n^\omega} y_{nj}^\omega = 1$. -/
theorem sum_eligStack_y_eq_one_of_not_isScenarioOutsourcing (h : P.IsSecondStageFeasible fs ω sa)
    (hNonOut : ¬ IsScenarioOutsourcing sa) (n : N ω) :
    ∑ j ∈ P.eligStack ω n, sa.y n (some j) = 1 := by
  have hSum := h.y_sum_elig n
  rw [P.sum_eligStackAug ω n (sa.y n), y_none_eq_zero_of_not_isScenarioOutsourcing h hNonOut n,
    zero_add] at hSum
  exact hSum

/-- Any origin $m$ in a non-outsourcing second-stage feasible solution must have a nonempty
eligible strip door set $\mathcal{I}_m^\omega$. -/
theorem eligStrip_nonempty_of_not_isScenarioOutsourcing (h : P.IsSecondStageFeasible fs ω sa)
    (hNonOut : ¬ IsScenarioOutsourcing sa) (m : M ω) : (P.eligStrip ω m).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hSum := sum_eligStrip_x_eq_one_of_not_isScenarioOutsourcing h hNonOut m
  rw [hEmpty, Finset.sum_empty] at hSum
  norm_num at hSum

/-- Any destination $n$ in a non-outsourcing second-stage feasible solution must have a nonempty
eligible stack door set $\mathcal{J}_n^\omega$. -/
theorem eligStack_nonempty_of_not_isScenarioOutsourcing (h : P.IsSecondStageFeasible fs ω sa)
    (hNonOut : ¬ IsScenarioOutsourcing sa) (n : N ω) : (P.eligStack ω n).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hSum := sum_eligStack_y_eq_one_of_not_isScenarioOutsourcing h hNonOut n
  rw [hEmpty, Finset.sum_empty] at hSum
  norm_num at hSum

/-- In a non-outsourcing scenario assignment, the outsourcing penalty vanishes. -/
theorem scenarioOutsourceCost_eq_zero_of_not_isScenarioOutsourcing
    (h : P.IsSecondStageFeasible fs ω sa) (hNonOut : ¬ IsScenarioOutsourcing sa) :
    P.scenarioOutsourceCost sa = 0 := by
  rcases (not_isScenarioOutsourcing_iff h).mp hNonOut with ⟨hα0, hβ0⟩
  simp [scenarioOutsourceCost_apply, hα0, hβ0]

end OutsourcingTheorems

/-- For a feasible `CDDP-TS` decision `d`, `¬ IsOutsourcingDecision d` holds if and only if
$\alpha_0^\omega = 0$ and $\beta_0^\omega = 0$ in every scenario $\omega \in \Omega$. -/
theorem not_isOutsourcingDecision_iff {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*}
    {M N : Ω → Type*} [Fintype I] [Fintype J]
    [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    {P : CrossDockProblem I J Ω KStrip KStack M N}
    {d : CDDPDecision I J Ω KStrip KStack M N} (h : P.IsCDDPFeasible d) :
    ¬ IsOutsourcingDecision d ↔
      ∀ ω : Ω, (d.secondStage ω).α0 = 0 ∧ (d.secondStage ω).β0 = 0 := by
  rw [isOutsourcingDecision_iff, not_exists]
  exact forall_congr' fun ω ↦ P.not_isScenarioOutsourcing_iff (h.secondStage_feasible ω)

section PreprocessingExactness

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable {P : CrossDockProblem I J Ω KStrip KStack M N}

/-- A binary vector with sum at most $1$ is either identically zero or equals $1$ at a unique
coordinate and $0$ everywhere else. -/
theorem eq_zero_or_exists_unique_one_of_sum_le_one {κ : Type*} [Fintype κ] {a : κ → ℝ}
    (hBin : ∀ k : κ, IsBinary (a k)) (hSum : ∑ k : κ, a k ≤ 1) :
    (∀ k : κ, a k = 0) ∨ ∃ k : κ, a k = 1 ∧ ∀ k' : κ, k' ≠ k → a k' = 0 := by
  classical
  by_cases hZero : ∀ k : κ, a k = 0
  · exact Or.inl hZero
  · push Not at hZero
    rcases hZero with ⟨k, hkNe⟩
    have hk1 : a k = 1 := (hBin k).eq_one_of_ne_zero hkNe
    refine Or.inr ⟨k, hk1, fun k' hk' ↦ ?_⟩
    have hPair : a k + a k' ≤ ∑ x : κ, a x := by
      have hLe := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({k, k'} : Finset κ))
        (fun x _ _ ↦ (hBin x).nonneg)
      rwa [Finset.sum_pair hk'.symm] at hLe
    have hNonneg : 0 ≤ a k' := (hBin k').nonneg
    linarith

private lemma sum_mul_eq_of_clique_one {κ : Type*} [Fintype κ] (c a : κ → ℝ) {k₀ : κ}
    (h1 : a k₀ = 1) (hOther : ∀ k : κ, k ≠ k₀ → a k = 0) :
    ∑ k : κ, c k * a k = c k₀ := by
  classical
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ c k * a k) (Finset.mem_univ k₀)]
  have hRest : ∑ k ∈ Finset.univ.erase k₀, c k * a k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hOther k (Finset.ne_of_mem_erase hk), mul_zero]
  rw [hRest, add_zero, h1, mul_one]

section RawCap
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  {fs : FirstStageDesign I J KStrip KStack} {ω : Ω} [Fintype (M ω)] [Fintype (N ω)]

/-- Preprocessing exactness for strip doors: if a raw binary assignment vector satisfies the full
strip-door capacity constraint at door `i` under a first-stage feasible design, and origin `m`
has positive volume `0 < P.inVolume ω m`, then assigning `m` to door `i` forces
`i ∈ P.eligStrip ω m`. -/
theorem mem_eligStrip_of_raw_cap (hFs : P.IsFirstStageFeasible fs)
    (hNonneg : ∀ m' : M ω, 0 ≤ P.inVolume ω m') {m : M ω} (hmPos : 0 < P.inVolume ω m)
    {xRaw : M ω → Option I → ℝ} {i : I} (hBin : ∀ m' : M ω, IsBinary (xRaw m' (some i)))
    (hCap : ∑ m' : M ω, P.inVolume ω m' * xRaw m' (some i) ≤
      (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k)
    (hx : xRaw m (some i) = 1) : i ∈ P.eligStrip ω m := by
  have hSingle : P.inVolume ω m * xRaw m (some i) ≤
      ∑ m' : M ω, P.inVolume ω m' * xRaw m' (some i) :=
    Finset.single_le_sum (fun m' _ ↦ mul_nonneg (hNonneg m') (hBin m').nonneg) (Finset.mem_univ m)
  have hVolLe : P.inVolume ω m ≤ (1 - P.DStrip ω i) * ∑ k : KStrip i, P.S i k * fs.α i k := by
    have hEq : P.inVolume ω m * xRaw m (some i) = P.inVolume ω m := by rw [hx, mul_one]
    linarith
  rcases eq_zero_or_exists_unique_one_of_sum_le_one (hFs.strip_binary i) (hFs.strip_clique i) with
    hAllZero | ⟨k, hk1, hkOther⟩
  · have hSumZero : ∑ k : KStrip i, P.S i k * fs.α i k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hAllZero k]
    rw [hSumZero, mul_zero] at hVolLe; linarith
  · rw [sum_mul_eq_of_clique_one (P.S i) (fs.α i) hk1 hkOther] at hVolLe
    exact P.mem_eligStrip_iff.mpr ⟨k, hVolLe⟩

/-- Preprocessing exactness for stack doors: if a raw binary assignment vector satisfies the full
stack-door capacity constraint at door `j` under a first-stage feasible design, and destination `n`
has positive volume `0 < P.outVolume ω n`, then assigning `n` to door `j` forces
`j ∈ P.eligStack ω n`. -/
theorem mem_eligStack_of_raw_cap (hFs : P.IsFirstStageFeasible fs)
    (hNonneg : ∀ n' : N ω, 0 ≤ P.outVolume ω n') {n : N ω} (hnPos : 0 < P.outVolume ω n)
    {yRaw : N ω → Option J → ℝ} {j : J} (hBin : ∀ n' : N ω, IsBinary (yRaw n' (some j)))
    (hCap : ∑ n' : N ω, P.outVolume ω n' * yRaw n' (some j) ≤
      (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k)
    (hy : yRaw n (some j) = 1) : j ∈ P.eligStack ω n := by
  have hSingle : P.outVolume ω n * yRaw n (some j) ≤
      ∑ n' : N ω, P.outVolume ω n' * yRaw n' (some j) :=
    Finset.single_le_sum (fun n' _ ↦ mul_nonneg (hNonneg n') (hBin n').nonneg) (Finset.mem_univ n)
  have hVolLe : P.outVolume ω n ≤ (1 - P.DStack ω j) * ∑ k : KStack j, P.R j k * fs.β j k := by
    have hEq : P.outVolume ω n * yRaw n (some j) = P.outVolume ω n := by rw [hy, mul_one]
    linarith
  rcases eq_zero_or_exists_unique_one_of_sum_le_one (hFs.stack_binary j) (hFs.stack_clique j) with
    hAllZero | ⟨k, hk1, hkOther⟩
  · have hSumZero : ∑ k : KStack j, P.R j k * fs.β j k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [hAllZero k]
    rw [hSumZero, mul_zero] at hVolLe; linarith
  · rw [sum_mul_eq_of_clique_one (P.R j) (fs.β j) hk1 hkOther] at hVolLe
    exact P.mem_eligStack_iff.mpr ⟨k, hVolLe⟩

end RawCap

end PreprocessingExactness

end CrossDockProblem

section ExistenceAndAttainment

variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

/-- Canonical all-outsourcing first-stage design with zero installed doors
($\alpha = 0, \beta = 0$). -/
def allOutsourcingFirstStage : FirstStageDesign I J KStrip KStack where
  α := fun _ _ ↦ 0
  β := fun _ _ ↦ 0

/-- Canonical all-outsourcing scenario assignment ($\alpha_0 = 1, \beta_0 = 1$, every origin and
destination assigned to outsourcing door `none`). -/
def allOutsourcingScenario (I J Mω Nω : Type*) : ScenarioAssignment I J Mω Nω where
  α0 := 1
  β0 := 1
  x := fun _ i ↦ Option.elim i 1 (fun _ ↦ 0)
  y := fun _ j ↦ Option.elim j 1 (fun _ ↦ 0)

/-- Canonical all-outsourcing `CDDP-TS` decision sending every node in every scenario to the
outsourcing doors. -/
def allOutsourcingDecision : CDDPDecision I J Ω KStrip KStack M N where
  firstStage := allOutsourcingFirstStage
  secondStage := fun _ ↦ allOutsourcingScenario I J (M _) (N _)

namespace CrossDockProblem

section FeasibilityAndFinite
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]

/-- `allOutsourcingFirstStage` is first-stage feasible whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$. -/
theorem isFirstStageFeasible_allOutsourcingFirstStage (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.IsFirstStageFeasible (allOutsourcingFirstStage : FirstStageDesign I J KStrip KStack) := by
  refine ⟨fun _ ↦ ?_, ?_, fun _ _ ↦ isBinary_zero, fun _ ↦ ?_, ?_, fun _ _ ↦ isBinary_zero⟩ <;>
    simp [allOutsourcingFirstStage, hIBar, hJBar]

/-- `allOutsourcingScenario` is second-stage feasible for `allOutsourcingFirstStage` in every
scenario `ω`. -/
theorem isSecondStageFeasible_allOutsourcingScenario (ω : Ω) [Fintype (M ω)] [Fintype (N ω)] :
    P.IsSecondStageFeasible (allOutsourcingFirstStage : FirstStageDesign I J KStrip KStack)
      ω (allOutsourcingScenario I J (M ω) (N ω)) := by
  refine ⟨fun i ↦ ?_, fun m ↦ ⟨le_rfl, ?_⟩, ⟨fun m i _ ↦ ?_, fun m i hi ↦ ?_⟩,
    fun j ↦ ?_, fun n ↦ ⟨le_rfl, ?_⟩, ⟨fun n j _ ↦ ?_, fun n j hj ↦ ?_⟩,
    ⟨isBinary_one, isBinary_one⟩⟩
  · simp [allOutsourcingFirstStage, allOutsourcingScenario]
  · rw [P.sum_eligStripAug ω m]; simp [allOutsourcingScenario]
  · cases i with | none => exact isBinary_one | some _ => exact isBinary_zero
  · cases i with | none => exact absurd (P.none_mem_eligStripAug ω m) hi | some _ => rfl
  · simp [allOutsourcingFirstStage, allOutsourcingScenario]
  · rw [P.sum_eligStackAug ω n]; simp [allOutsourcingScenario]
  · cases j with | none => exact isBinary_one | some _ => exact isBinary_zero
  · cases j with | none => exact absurd (P.none_mem_eligStackAug ω n) hj | some _ => rfl

variable [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Unconditional feasibility of `allOutsourcingDecision` whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$. -/
theorem isCDDPFeasible_allOutsourcingDecision (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.IsCDDPFeasible (allOutsourcingDecision : CDDPDecision I J Ω KStrip KStack M N) :=
  ⟨P.isFirstStageFeasible_allOutsourcingFirstStage hIBar hJBar,
    fun ω ↦ P.isSecondStageFeasible_allOutsourcingScenario ω⟩

/-- Nonemptiness of the `CDDP-TS` feasible set whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$. -/
theorem cddpFeasibleSet_nonempty (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.cddpFeasibleSet.Nonempty :=
  ⟨allOutsourcingDecision, P.isCDDPFeasible_allOutsourcingDecision hIBar hJBar⟩

/-- Finiteness of the `CDDP-TS` feasible set over finite index sets: every feasible decision has
all coordinates in `{0, 1}`. -/
theorem cddpFeasibleSet_finite [Finite Ω] : P.cddpFeasibleSet.Finite := by
  let B := ({0, 1} : Set ℝ)
  have hBFin : B.Finite := (Set.finite_singleton (1 : ℝ)).insert 0
  have : Finite B := hBFin.to_subtype
  let F := ((i : I) → KStrip i → B) × ((j : J) → KStack j → B) ×
    ((ω : Ω) → B × B × (M ω → Option I → B) × (N ω → Option J → B))
  let toCDDP : F → CDDPDecision I J Ω KStrip KStack M N := fun u ↦
    { firstStage := { α := fun i k ↦ (u.1 i k).1, β := fun j k ↦ (u.2.1 j k).1 }
      secondStage := fun ω ↦
        { α0 := (u.2.2 ω).1.1, β0 := (u.2.2 ω).2.1.1,
          x := fun m i ↦ ((u.2.2 ω).2.2.1 m i).1, y := fun n j ↦ ((u.2.2 ω).2.2.2 n j).1 } }
  have hSub : P.cddpFeasibleSet ⊆ Set.range toCDDP := by
    intro d hd
    rw [mem_cddpFeasibleSet_iff] at hd
    have memB : ∀ {r : ℝ}, IsBinary r → r ∈ B := fun hr ↦ by
      rcases hr with rfl | rfl <;> simp [B]
    refine ⟨(fun i k ↦ ⟨d.firstStage.α i k, memB (hd.1.strip_binary i k)⟩,
      fun j k ↦ ⟨d.firstStage.β j k, memB (hd.1.stack_binary j k)⟩,
      fun ω ↦ (⟨(d.secondStage ω).α0, memB (hd.2 ω).α0_binary⟩,
        ⟨(d.secondStage ω).β0, memB (hd.2 ω).β0_binary⟩,
        fun m i ↦ ⟨(d.secondStage ω).x m i, memB ((hd.2 ω).x_binary m i)⟩,
        fun n j ↦ ⟨(d.secondStage ω).y n j, memB ((hd.2 ω).y_binary n j)⟩)), ?_⟩
    ext <;> rfl
  exact (Set.finite_range toCDDP).subset hSub

end FeasibilityAndFinite

section Attainment
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [Fintype Ω] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Optimal objective value $z^* = \inf \{z(d) \mid d \text{ CDDP-TS feasible}\}$. -/
noncomputable def cddpOptVal : ℝ := sInf (P.cddpObj '' P.cddpFeasibleSet)

lemma cddpOptVal_def : P.cddpOptVal = sInf (P.cddpObj '' P.cddpFeasibleSet) := rfl

@[simp, grind =] lemma cddpOptVal_apply :
    P.cddpOptVal = sInf (P.cddpObj '' P.cddpFeasibleSet) := rfl

/-- Boundedness below of the `CDDP-TS` feasible objective image. -/
theorem bddBelow_cddpObj_image : BddBelow (P.cddpObj '' P.cddpFeasibleSet) :=
  (P.cddpFeasibleSet_finite.image P.cddpObj).bddBelow

/-- Every feasible `CDDP-TS` decision has objective value at least $z^*$. -/
theorem cddpOptVal_le_cddpObj {d : CDDPDecision I J Ω KStrip KStack M N}
    (hd : P.IsCDDPFeasible d) : P.cddpOptVal ≤ P.cddpObj d :=
  csInf_le P.bddBelow_cddpObj_image ⟨d, hd, rfl⟩

/-- Attainment of the optimal value $z^*$: whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$, there exists a feasible `CDDP-TS` decision achieving `P.cddpObj d =
P.cddpOptVal`. -/
theorem exists_cddp_optimal (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    ∃ d : CDDPDecision I J Ω KStrip KStack M N,
      P.IsCDDPFeasible d ∧ IsMinOn P.cddpObj P.cddpFeasibleSet d ∧ P.cddpObj d = P.cddpOptVal := by
  classical
  have hNe : P.cddpFeasibleSet.Nonempty := P.cddpFeasibleSet_nonempty hIBar hJBar
  let S : Finset (CDDPDecision I J Ω KStrip KStack M N) := P.cddpFeasibleSet_finite.toFinset
  have hSNe : S.Nonempty := by
    rcases hNe with ⟨d₀, hd₀⟩
    exact ⟨d₀, P.cddpFeasibleSet_finite.mem_toFinset.mpr hd₀⟩
  obtain ⟨d, hdS, hdMinS⟩ := Finset.exists_min_image S P.cddpObj hSNe
  have hdMem : d ∈ P.cddpFeasibleSet := P.cddpFeasibleSet_finite.mem_toFinset.mp hdS
  have hdMin : IsMinOn P.cddpObj P.cddpFeasibleSet d := fun y hy ↦
    hdMinS y (P.cddpFeasibleSet_finite.mem_toFinset.mpr hy)
  have hEq : P.cddpOptVal = P.cddpObj d := by
    rw [cddpOptVal_apply]; exact PaperLib.Optimization.sInf_eq_value_of_isMinOn hdMin hdMem
  exact ⟨d, hdMem, hdMin, hEq.symm⟩

end Attainment

end CrossDockProblem

end ExistenceAndAttainment

/-! ### 6. Concrete two-door, two-scenario non-outsourcing example -/

section ConcreteWitness

/-- Concrete two-door, two-scenario `CrossDockProblem` instance with three capacity levels per
door (`0` basic, `1` medium, `2` large), asymmetric scenario volumes, and capacity disruptions
in scenario `1` disabling strip door `0` for origin `0` and stack door `0` for both destinations. -/
noncomputable def twoDoorExampleProblem :
    CrossDockProblem (Fin 2) (Fin 2) (Fin 2)
      (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  E i j := if i = j then 1 else 3
  S _ k := if k = 0 then 10 else if k = 1 then 4 else 8
  R _ k := if k = 0 then 10 else if k = 1 then 4 else 8
  IBar := 2
  JBar := 2
  FStrip _ k := if k = 0 then 1000 else if k = 1 then 10 else 25
  FStack _ k := if k = 0 then 1000 else if k = 1 then 12 else 28
  F0 := 10000
  w ω := if ω = 0 then 2 / 5 else 3 / 5
  H ω m n :=
    if ω = 0 then
      if m = 0 then (if n = 0 then 3 else 2) else (if n = 0 then 1 else 2)
    else
      if m = 0 then (if n = 0 then 2 else 4) else (if n = 0 then 1 else 1)
  DStrip ω i := if ω = 1 ∧ i = 0 then 1 / 2 else 0
  DStack ω j := if ω = 1 ∧ j = 0 then 1 / 2 else 0
  G ω m i n j :=
    match i, j with
    | some i', some j' =>
      (if i' = j' then 1 else 3) *
        (if ω = 0 then
          if m = 0 then (if n = 0 then 3 else 2) else (if n = 0 then 1 else 2)
        else
          if m = 0 then (if n = 0 then 2 else 4) else (if n = 0 then 1 else 1))
    | _, _ => 10000

/-- Concrete non-outsourcing feasible decision for `twoDoorExampleProblem`, installing level `1`
on doors `0` and level `2` on doors `1`. -/
noncomputable def twoDoorExampleDecision :
    CDDPDecision (Fin 2) (Fin 2) (Fin 2)
      (fun _ ↦ Fin 3) (fun _ ↦ Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  firstStage :=
    { α := fun i k ↦ if (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 2) then 1 else 0
      β := fun j k ↦ if (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 2) then 1 else 0 }
  secondStage := fun ω ↦
    if ω = 0 then
      { α0 := 0, β0 := 0,
        x := fun m i ↦ if (m = 0 ∧ i = some 1) ∨ (m = 1 ∧ i = some 0) then 1 else 0,
        y := fun n j ↦ if (n = 0 ∧ j = some 0) ∨ (n = 1 ∧ j = some 1) then 1 else 0 }
    else
      { α0 := 0, β0 := 0,
        x := fun m i ↦ if (m = 0 ∧ i = some 1) ∨ (m = 1 ∧ i = some 0) then 1 else 0,
        y := fun _ j ↦ if j = some 1 then 1 else 0 }

private lemma sum_filter_le_of_nonneg {α : Type*} [Fintype α] (s : Finset α)
    {f : α → ℝ} {rhs : ℝ} (hNonneg : ∀ a, 0 ≤ f a) (hUniv : ∑ a : α, f a ≤ rhs) :
    ∑ a ∈ s, f a ≤ rhs :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun a _ _ ↦ hNonneg a).trans hUniv

private lemma sum_elig_eq_one_of_zero_outside {α : Type*} [Fintype α] (s : Finset α)
    {f : α → ℝ} (hOut : ∀ a ∉ s, f a = 0) (hUniv : ∑ a : α, f a = 1) :
    ∑ a ∈ s, f a = 1 := by
  rw [← hUniv]
  exact Finset.sum_subset (Finset.subset_univ s) fun a _ ha ↦ hOut a ha

/-- Verification of all standing conditions, `CDDP-TS` feasibility, non-outsourcing, nontrivial
preprocessing exclusion `(0 : Fin 2) ∉ eligStrip 1 0`, and objective upper bound for
`twoDoorExampleProblem` and `twoDoorExampleDecision`. -/
theorem twoDoorExample_witness :
    twoDoorExampleProblem.HasOrderedPositiveLevels ∧
      twoDoorExampleProblem.HasNonnegInstallCosts ∧
      twoDoorExampleProblem.HasScenarioWeights ∧
      twoDoorExampleProblem.IsCDDPFeasible twoDoorExampleDecision ∧
      ¬ IsOutsourcingDecision twoDoorExampleDecision ∧
      (0 : Fin 2) ∉ twoDoorExampleProblem.eligStrip (1 : Fin 2) (0 : Fin 2) ∧
      twoDoorExampleProblem.cddpOptVal ≤
        twoDoorExampleProblem.cddpObj twoDoorExampleDecision := by
  have hOrd : twoDoorExampleProblem.HasOrderedPositiveLevels := by
    refine ⟨fun i k k' hk hlt ↦ ?_, fun j k k' hk hlt ↦ ?_⟩ <;>
      fin_cases k <;> fin_cases k' <;> simp_all [twoDoorExampleProblem] <;> norm_num
  have hCost : twoDoorExampleProblem.HasNonnegInstallCosts := by
    refine ⟨fun i k ↦ ?_, fun j k ↦ ?_⟩ <;>
      [fin_cases i; fin_cases j] <;> fin_cases k <;> norm_num [twoDoorExampleProblem]
  have hWt : twoDoorExampleProblem.HasScenarioWeights := by
    refine ⟨fun ω ↦ ?_, ?_⟩
    · fin_cases ω <;> norm_num [twoDoorExampleProblem]
    · simp only [Fin.sum_univ_two, twoDoorExampleProblem]; norm_num
  have hFs : twoDoorExampleProblem.IsFirstStageFeasible twoDoorExampleDecision.firstStage := by
    refine ⟨fun i ↦ ?_, ?_, fun i k ↦ ?_, fun j ↦ ?_, ?_, fun j k ↦ ?_⟩
    · fin_cases i <;> simp only [Fin.sum_univ_three, twoDoorExampleDecision] <;> norm_num
    · simp only [Fin.sum_univ_two, Fin.sum_univ_three, twoDoorExampleProblem,
        twoDoorExampleDecision]
      norm_num
    · fin_cases i <;> fin_cases k <;> simp [twoDoorExampleDecision]
    · fin_cases j <;> simp only [Fin.sum_univ_three, twoDoorExampleDecision] <;> norm_num
    · simp only [Fin.sum_univ_two, Fin.sum_univ_three, twoDoorExampleProblem,
        twoDoorExampleDecision]
      norm_num
    · fin_cases j <;> fin_cases k <;> simp [twoDoorExampleDecision]
  have hSs : ∀ ω : Fin 2, twoDoorExampleProblem.IsSecondStageFeasible
      twoDoorExampleDecision.firstStage ω (twoDoorExampleDecision.secondStage ω) := by
    intro ω
    have hxZero : ∀ m i, i ∉ twoDoorExampleProblem.eligStripAug ω m →
        (twoDoorExampleDecision.secondStage ω).x m i = 0 := by
      intro m i hi
      rcases i with _ | i
      · exact absurd (twoDoorExampleProblem.none_mem_eligStripAug ω m) hi
      · fin_cases ω <;> fin_cases m <;> fin_cases i <;>
          first
          | (simp [twoDoorExampleDecision]; done)
          | (exfalso; apply hi
             rw [CrossDockProblem.some_mem_eligStripAug_iff, CrossDockProblem.mem_eligStrip_iff]
             first
             | (refine ⟨1, ?_⟩; simp [Fin.sum_univ_two, twoDoorExampleProblem]; norm_num; done)
             | (refine ⟨2, ?_⟩; simp [Fin.sum_univ_two, twoDoorExampleProblem]; norm_num))
    have hyZero : ∀ n j, j ∉ twoDoorExampleProblem.eligStackAug ω n →
        (twoDoorExampleDecision.secondStage ω).y n j = 0 := by
      intro n j hj
      rcases j with _ | j
      · exact absurd (twoDoorExampleProblem.none_mem_eligStackAug ω n) hj
      · fin_cases ω <;> fin_cases n <;> fin_cases j <;>
          first
          | (simp [twoDoorExampleDecision]; done)
          | (exfalso; apply hj
             rw [CrossDockProblem.some_mem_eligStackAug_iff, CrossDockProblem.mem_eligStack_iff]
             first
             | (refine ⟨1, ?_⟩; simp [Fin.sum_univ_two, twoDoorExampleProblem]; norm_num; done)
             | (refine ⟨2, ?_⟩; simp [Fin.sum_univ_two, twoDoorExampleProblem]; norm_num))
    refine ⟨fun i ↦ sum_filter_le_of_nonneg _ ?_ ?_, fun m ↦ ⟨?_, ?_⟩, ⟨fun m i _ ↦ ?_, hxZero⟩,
      fun j ↦ sum_filter_le_of_nonneg _ ?_ ?_, fun n ↦ ⟨?_, ?_⟩, ⟨fun n j _ ↦ ?_, hyZero⟩,
      ⟨?_, ?_⟩⟩
    · intro m
      fin_cases ω <;> fin_cases m <;> fin_cases i <;>
        simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply,
          twoDoorExampleProblem, twoDoorExampleDecision] <;> norm_num
    · fin_cases ω <;> fin_cases i <;>
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, CrossDockProblem.inVolume_apply,
          twoDoorExampleProblem, twoDoorExampleDecision] <;> norm_num
    · fin_cases ω <;> fin_cases m <;> simp [twoDoorExampleDecision]
    · refine sum_elig_eq_one_of_zero_outside _ (hxZero m) ?_
      rw [Fintype.sum_option]
      fin_cases ω <;> fin_cases m <;> simp only [Fin.sum_univ_two, twoDoorExampleDecision] <;>
        norm_num
    · fin_cases ω <;> fin_cases m <;> rcases i with _ | i <;>
        (try fin_cases i) <;> simp [twoDoorExampleDecision]
    · intro n
      fin_cases ω <;> fin_cases n <;> fin_cases j <;>
        simp only [Fin.sum_univ_two, CrossDockProblem.outVolume_apply,
          twoDoorExampleProblem, twoDoorExampleDecision] <;> norm_num
    · fin_cases ω <;> fin_cases j <;>
        simp only [Fin.sum_univ_two, Fin.sum_univ_three, CrossDockProblem.outVolume_apply,
          twoDoorExampleProblem, twoDoorExampleDecision] <;> norm_num
    · fin_cases ω <;> fin_cases n <;> simp [twoDoorExampleDecision]
    · refine sum_elig_eq_one_of_zero_outside _ (hyZero n) ?_
      rw [Fintype.sum_option]
      fin_cases ω <;> fin_cases n <;> simp only [Fin.sum_univ_two, twoDoorExampleDecision] <;>
        norm_num
    · fin_cases ω <;> fin_cases n <;> rcases j with _ | j <;>
        (try fin_cases j) <;> simp [twoDoorExampleDecision]
    · fin_cases ω <;> simp [twoDoorExampleDecision]
    · fin_cases ω <;> simp [twoDoorExampleDecision]
  have hFeas : twoDoorExampleProblem.IsCDDPFeasible twoDoorExampleDecision := ⟨hFs, hSs⟩
  have hNonOut : ¬ IsOutsourcingDecision twoDoorExampleDecision := by
    rw [isOutsourcingDecision_iff]
    rintro ⟨ω, hω⟩
    fin_cases ω <;> simp [isScenarioOutsourcing_iff, twoDoorExampleDecision] at hω
  have hNotElig : (0 : Fin 2) ∉ twoDoorExampleProblem.eligStrip (1 : Fin 2) (0 : Fin 2) := by
    rw [CrossDockProblem.mem_eligStrip_iff]
    rintro ⟨k, hk⟩
    fin_cases k <;> simp only [Fin.sum_univ_two, CrossDockProblem.inVolume_apply,
      twoDoorExampleProblem] at hk <;> norm_num at hk
  exact ⟨hOrd, hCost, hWt, hFeas, hNonOut, hNotElig,
    twoDoorExampleProblem.cddpOptVal_le_cddpObj hFeas⟩

end ConcreteWitness

end Papers.arxiv_2403_03686
