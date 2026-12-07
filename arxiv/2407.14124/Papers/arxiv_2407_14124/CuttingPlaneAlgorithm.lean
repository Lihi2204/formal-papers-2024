module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Vistnes, Vijay Venu Vadlamudi,
   Oddbjørn Gjerde, "A Fast and Scalable Iterative Solution of a Socio-Economic
   Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control",
   arXiv:2407.14124 (v1), https://arxiv.org/abs/2407.14124. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14124.RadialSeparation
public import Papers.arxiv_2407_14124.SCOPFAnalysis
public import Papers.arxiv_2407_14124.SCOPFFormulation

import PaperLib.Optimization.Benders.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iterative Cutting-Plane C-SCOPF Algorithm, Screening, and Finite Exact Convergence

Formalizes the iterative cutting-plane decomposition algorithm for two-stage post-contingency
Corrective Security-Constrained Optimal Power Flow (C-SCOPF), including active thermal-limit cut
sets, relaxed master problems, pre-iteration radial-separation corrective handling, Method I/III
contingency screening and overload ranking, exact post-contingency PTDF cut generation, finite
termination in at most $(2|\mathcal{K}| + 1)|\mathcal{B}|$ iterations with exact objective
equality to the direct C-SCOPF formulation, and an end-to-end execution witness on
`fourBusRadialSeparationParams` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_14124.ActiveCutSet`, `ActiveCutSet.full`, `ActiveCutSet.card`,
  `ActiveCutSet.card_le`, `ActiveCutSet.card_le_of_le`, `ActiveCutSet.card_lt_of_ssubset`:
  active pre-contingency, short-term, and long-term branch thermal cut sets with inclusion order
  and exact cardinality bound $(2|\mathcal{K}| + 1)|\mathcal{B}|$.
- `IsMasterFeasible`, `masterOptVal`, `masterOptVal_le_masterOptVal_of_le`,
  `masterOptVal_le_optValCSCOPF`, `isCompact_masterFeasibleSet`, `exists_isMinOn_master`:
  relaxed master problem, monotonicity under cut addition, lower-bound property relative to
  `optValCSCOPF`, compactness, and optimal schedule attainment.
- `IsSeparationHandled`, `screenedShortFlows`, `screenedShortFlows_eq_shortBranchFlows`,
  `shortTermMaxOverload`, `isSortedByShortOverload`, `exists_sorted_contingency_list`:
  pre-iteration island-shedding handling, unified Method I / radial-island contingency screening,
  and non-increasing short-term overload contingency ranking.
- `method3CutRow`, `method3CutRow_dotProduct_eq_postBranchFlows`, `isBaseBranchViolated`,
  `isShortCutViolated`, `isLongCutViolated`, `IsValidCuttingPlaneStep`,
  `cuttingPlaneNextCutSet`, `isValidCuttingPlaneStep_cuttingPlaneNextCutSet`: Method III /
  radial-island cut-row exactness and valid cutting-plane step transitions.
- `masterOptVal_eq_optValCSCOPF_of_feasible`, `cuttingPlane_finite_termination`,
  `exists_cuttingPlane_trajectory`: exact objective value recovery at feasibility and finite
  termination of every valid cutting-plane sequence in at most
  `(2 * Fintype.card K + 1) * Fintype.card E - A₀.card` iterations.
- `fourBusRadialCuttingPlane_witness`: concrete end-to-end cutting-plane execution witness on
  `fourBusRadialSeparationParams` (`fourBusLoopRadialGrid` with radial-separating contingency `0`).

## Source correspondence

Formalizes Contribution 1a (p. 2) and Subsection III-C (p. 4) of Matias Vistnes, Vijay Venu
Vadlamudi, and Oddbjørn Gjerde, `arXiv:2407.14124v1`.
-/

public section

open Matrix

namespace Papers.arxiv_2407_14124

/-! ### 1. Active Cut Sets and Cardinality Bounds -/

/-- Active thermal-limit cut set recording pre-contingency branches (`baseBranches`), short-term
post-contingency branch cuts (`shortCuts`), and long-term post-contingency branch cuts
(`longCuts`) enforced in the relaxed master problem. -/
@[ext]
structure ActiveCutSet (E K : Type*) where
  /-- Active pre-contingency branch thermal limits. -/
  baseBranches : Finset E
  /-- Active short-term post-contingency contingency-branch cuts `(k, m)`. -/
  shortCuts : Finset (K × E)
  /-- Active long-term post-contingency contingency-branch cuts `(k, m)`. -/
  longCuts : Finset (K × E)

namespace ActiveCutSet

section OrderAndCard

variable {E K : Type*}

instance : EmptyCollection (ActiveCutSet E K) := ⟨⟨∅, ∅, ∅⟩⟩

@[simp, grind =] theorem empty_baseBranches : (∅ : ActiveCutSet E K).baseBranches = ∅ := rfl
@[simp, grind =] theorem empty_shortCuts : (∅ : ActiveCutSet E K).shortCuts = ∅ := rfl
@[simp, grind =] theorem empty_longCuts : (∅ : ActiveCutSet E K).longCuts = ∅ := rfl

/-- Complete active cut set containing all pre-contingency, short-term, and long-term branch
thermal limits. -/
@[expose] def full [Fintype E] [Fintype K] : ActiveCutSet E K :=
  ⟨Finset.univ, Finset.univ, Finset.univ⟩
theorem full_def [Fintype E] [Fintype K] :
    (full : ActiveCutSet E K) = ⟨Finset.univ, Finset.univ, Finset.univ⟩ := rfl
@[simp, grind =] theorem full_baseBranches [Fintype E] [Fintype K] :
    (full : ActiveCutSet E K).baseBranches = Finset.univ := rfl
@[simp, grind =] theorem full_shortCuts [Fintype E] [Fintype K] :
    (full : ActiveCutSet E K).shortCuts = Finset.univ := rfl
@[simp, grind =] theorem full_longCuts [Fintype E] [Fintype K] :
    (full : ActiveCutSet E K).longCuts = Finset.univ := rfl

instance : PartialOrder (ActiveCutSet E K) where
  le A₁ A₂ :=
    A₁.baseBranches ⊆ A₂.baseBranches ∧ A₁.shortCuts ⊆ A₂.shortCuts ∧ A₁.longCuts ⊆ A₂.longCuts
  le_refl _ := ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  le_antisymm _ _ h₁ h₂ := ActiveCutSet.ext
    (Finset.Subset.antisymm h₁.1 h₂.1) (Finset.Subset.antisymm h₁.2.1 h₂.2.1)
    (Finset.Subset.antisymm h₁.2.2 h₂.2.2)

instance : HasSSubset (ActiveCutSet E K) := ⟨(· < ·)⟩

@[grind =] theorem le_iff (A₁ A₂ : ActiveCutSet E K) :
    A₁ ≤ A₂ ↔
      A₁.baseBranches ⊆ A₂.baseBranches ∧ A₁.shortCuts ⊆ A₂.shortCuts ∧
        A₁.longCuts ⊆ A₂.longCuts := Iff.rfl

@[simp, grind =] theorem ssubset_iff (A₁ A₂ : ActiveCutSet E K) :
    (A₁ ⊂ A₂) ↔ A₁ < A₂ := Iff.rfl

/-- Every active cut set is bounded above by `ActiveCutSet.full`. -/
theorem le_full [Fintype E] [Fintype K] (A : ActiveCutSet E K) : A ≤ full :=
  ⟨Finset.subset_univ _, Finset.subset_univ _, Finset.subset_univ _⟩

/-- Total number of active thermal-limit cuts in `A`. -/
@[expose] def card (A : ActiveCutSet E K) : ℕ :=
  A.baseBranches.card + A.shortCuts.card + A.longCuts.card
theorem card_def (A : ActiveCutSet E K) :
    A.card = A.baseBranches.card + A.shortCuts.card + A.longCuts.card := rfl
@[simp, grind =] theorem card_apply (A : ActiveCutSet E K) :
    A.card = A.baseBranches.card + A.shortCuts.card + A.longCuts.card := rfl

@[simp, grind =] theorem card_empty : (∅ : ActiveCutSet E K).card = 0 := rfl

/-- Total cardinality of `ActiveCutSet.full` equals `(2 * Fintype.card K + 1) * Fintype.card E`. -/
theorem card_full [Fintype E] [Fintype K] :
    (full : ActiveCutSet E K).card = (2 * Fintype.card K + 1) * Fintype.card E := by
  simp only [card_apply, full_baseBranches, full_shortCuts, full_longCuts, Finset.card_univ,
    Fintype.card_prod]
  ring

/-- Universal cardinality upper bound `A.card ≤ (2 * Fintype.card K + 1) * Fintype.card E`. -/
theorem card_le [Fintype E] [Fintype K] (A : ActiveCutSet E K) :
    A.card ≤ (2 * Fintype.card K + 1) * Fintype.card E := by
  have hb : A.baseBranches.card ≤ Fintype.card E := Finset.card_le_univ _
  have hs : A.shortCuts.card ≤ Fintype.card K * Fintype.card E := by
    simpa [Fintype.card_prod] using (Finset.card_le_univ A.shortCuts)
  have hl : A.longCuts.card ≤ Fintype.card K * Fintype.card E := by
    simpa [Fintype.card_prod] using (Finset.card_le_univ A.longCuts)
  rw [card_apply]
  have hsum : A.baseBranches.card + A.shortCuts.card + A.longCuts.card ≤
      Fintype.card E + Fintype.card K * Fintype.card E + Fintype.card K * Fintype.card E := by
    omega
  have hmul : Fintype.card E + Fintype.card K * Fintype.card E +
      Fintype.card K * Fintype.card E = (2 * Fintype.card K + 1) * Fintype.card E := by ring
  omega

/-- Monotonicity of `ActiveCutSet.card` under `A₁ ≤ A₂`. -/
theorem card_le_of_le {A₁ A₂ : ActiveCutSet E K} (hle : A₁ ≤ A₂) : A₁.card ≤ A₂.card := by
  rw [le_iff] at hle
  rw [card_apply, card_apply]
  have hb := Finset.card_le_card hle.1
  have hs := Finset.card_le_card hle.2.1
  have hl := Finset.card_le_card hle.2.2
  omega

/-- Strict cardinality increase `A₁.card < A₂.card` under strict inclusion `A₁ ⊂ A₂`. -/
theorem card_lt_of_ssubset {A₁ A₂ : ActiveCutSet E K} (hss : A₁ ⊂ A₂) : A₁.card < A₂.card := by
  rw [ssubset_iff, lt_iff_le_and_ne] at hss
  rcases hss with ⟨hle, hne⟩
  have hsub := (le_iff A₁ A₂).mp hle
  have hb := Finset.card_le_card hsub.1
  have hs := Finset.card_le_card hsub.2.1
  have hl := Finset.card_le_card hsub.2.2
  rw [card_apply, card_apply]
  by_cases hbeq : A₁.baseBranches = A₂.baseBranches
  · by_cases hseq : A₁.shortCuts = A₂.shortCuts
    · have hlne : A₁.longCuts ≠ A₂.longCuts := fun hleq ↦ hne (ActiveCutSet.ext hbeq hseq hleq)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub.2.2, hlne⟩)
      omega
    · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub.2.1, hseq⟩)
      omega
  · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub.1, hbeq⟩)
    omega

end OrderAndCard

end ActiveCutSet

/-! ### 2. Relaxed Master Problem, Monotonicity, Lower Bound, and Attainment -/

section RelaxedMaster

variable {V E Gen Dem K : Type*}

/-- Feasibility predicate for the relaxed master problem parameterized by active cut set `A`:
enforces pre-contingency power balance, generator and demand bounds, load-shedding caps,
ramping limits, post-contingency island-zeroing on disconnected non-reference buses, and ONLY the
branch thermal limits recorded in `A.baseBranches`, `A.shortCuts`, and `A.longCuts`. -/
@[expose] def IsMasterFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (A : ActiveCutSet E K)
    (s : CSCOPFSchedule Gen Dem K) : Prop :=
  IsPowerBalanced P.demand s.genBase s.shedBase ∧
    (∀ g : Gen, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g) ∧
    (∀ d : Dem, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d) ∧
    ∑ d : Dem, s.shedBase d ≤ P.maxLoadShedBase ∧
    (∀ l ∈ A.baseBranches, -P.branchLimitBase l ≤ baseBranchFlows P s l ∧
      baseBranchFlows P s l ≤ P.branchLimitBase l) ∧
    (∀ k : K,
      IsPowerBalanced P.demand (s.genBase + s.genDeltaShort k) (s.shedBase + s.shedShort k) ∧
      (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
        shortNodalInjection P s k v = 0) ∧
      (∀ g : Gen, 0 ≤ s.genBase g + s.genDeltaShort k g ∧
        s.genBase g + s.genDeltaShort k g ≤ P.genMax g) ∧
      (∀ g : Gen, |s.genDeltaShort k g| ≤ P.rampLimitShort k g) ∧
      (∀ d : Dem, 0 ≤ s.shedShort k d ∧ s.shedBase d + s.shedShort k d ≤ P.demand d) ∧
      ∑ d : Dem, s.shedShort k d ≤ P.maxLoadShedShort k) ∧
    (∀ km ∈ A.shortCuts, -P.branchLimitShort km.1 km.2 ≤ shortBranchFlows P s km.1 km.2 ∧
      shortBranchFlows P s km.1 km.2 ≤ P.branchLimitShort km.1 km.2) ∧
    (∀ k : K,
      IsPowerBalanced P.demand (s.genBase + s.genDeltaLong k) (s.shedBase + s.shedLong k) ∧
      (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
        longNodalInjection P s k v = 0) ∧
      (∀ g : Gen, 0 ≤ s.genBase g + s.genDeltaLong k g ∧
        s.genBase g + s.genDeltaLong k g ≤ P.genMax g) ∧
      (∀ g : Gen, |s.genDeltaLong k g| ≤ P.rampLimitLong k g) ∧
      (∀ d : Dem, 0 ≤ s.shedLong k d ∧ s.shedBase d + s.shedLong k d ≤ P.demand d) ∧
      ∑ d : Dem, s.shedLong k d ≤ P.maxLoadShedLong k) ∧
    (∀ km ∈ A.longCuts, -P.branchLimitLong km.1 km.2 ≤ longBranchFlows P s km.1 km.2 ∧
      longBranchFlows P s km.1 km.2 ≤ P.branchLimitLong km.1 km.2)

theorem IsMasterFeasible_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (A : ActiveCutSet E K)
    (s : CSCOPFSchedule Gen Dem K) :
    IsMasterFeasible P A s =
      (IsPowerBalanced P.demand s.genBase s.shedBase ∧
        (∀ g : Gen, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g) ∧
        (∀ d : Dem, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d) ∧
        ∑ d : Dem, s.shedBase d ≤ P.maxLoadShedBase ∧
        (∀ l ∈ A.baseBranches, -P.branchLimitBase l ≤ baseBranchFlows P s l ∧
          baseBranchFlows P s l ≤ P.branchLimitBase l) ∧
        (∀ k : K,
          IsPowerBalanced P.demand (s.genBase + s.genDeltaShort k) (s.shedBase + s.shedShort k) ∧
          (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
            shortNodalInjection P s k v = 0) ∧
          (∀ g : Gen, 0 ≤ s.genBase g + s.genDeltaShort k g ∧
            s.genBase g + s.genDeltaShort k g ≤ P.genMax g) ∧
          (∀ g : Gen, |s.genDeltaShort k g| ≤ P.rampLimitShort k g) ∧
          (∀ d : Dem, 0 ≤ s.shedShort k d ∧ s.shedBase d + s.shedShort k d ≤ P.demand d) ∧
          ∑ d : Dem, s.shedShort k d ≤ P.maxLoadShedShort k) ∧
        (∀ km ∈ A.shortCuts, -P.branchLimitShort km.1 km.2 ≤ shortBranchFlows P s km.1 km.2 ∧
          shortBranchFlows P s km.1 km.2 ≤ P.branchLimitShort km.1 km.2) ∧
        (∀ k : K,
          IsPowerBalanced P.demand (s.genBase + s.genDeltaLong k) (s.shedBase + s.shedLong k) ∧
          (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
            longNodalInjection P s k v = 0) ∧
          (∀ g : Gen, 0 ≤ s.genBase g + s.genDeltaLong k g ∧
            s.genBase g + s.genDeltaLong k g ≤ P.genMax g) ∧
          (∀ g : Gen, |s.genDeltaLong k g| ≤ P.rampLimitLong k g) ∧
          (∀ d : Dem, 0 ≤ s.shedLong k d ∧ s.shedBase d + s.shedLong k d ≤ P.demand d) ∧
          ∑ d : Dem, s.shedLong k d ≤ P.maxLoadShedLong k) ∧
        (∀ km ∈ A.longCuts, -P.branchLimitLong km.1 km.2 ≤ longBranchFlows P s km.1 km.2 ∧
          longBranchFlows P s km.1 km.2 ≤ P.branchLimitLong km.1 km.2)) := rfl

@[grind =] theorem isMasterFeasible_iff [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (A : ActiveCutSet E K)
    (s : CSCOPFSchedule Gen Dem K) :
    IsMasterFeasible P A s ↔
      IsPowerBalanced P.demand s.genBase s.shedBase ∧
        (∀ g : Gen, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g) ∧
        (∀ d : Dem, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d) ∧
        ∑ d : Dem, s.shedBase d ≤ P.maxLoadShedBase ∧
        (∀ l ∈ A.baseBranches, -P.branchLimitBase l ≤ baseBranchFlows P s l ∧
          baseBranchFlows P s l ≤ P.branchLimitBase l) ∧
        (∀ k : K,
          IsPowerBalanced P.demand (s.genBase + s.genDeltaShort k) (s.shedBase + s.shedShort k) ∧
          (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
            shortNodalInjection P s k v = 0) ∧
          (∀ g : Gen, 0 ≤ s.genBase g + s.genDeltaShort k g ∧
            s.genBase g + s.genDeltaShort k g ≤ P.genMax g) ∧
          (∀ g : Gen, |s.genDeltaShort k g| ≤ P.rampLimitShort k g) ∧
          (∀ d : Dem, 0 ≤ s.shedShort k d ∧ s.shedBase d + s.shedShort k d ≤ P.demand d) ∧
          ∑ d : Dem, s.shedShort k d ≤ P.maxLoadShedShort k) ∧
        (∀ km ∈ A.shortCuts, -P.branchLimitShort km.1 km.2 ≤ shortBranchFlows P s km.1 km.2 ∧
          shortBranchFlows P s km.1 km.2 ≤ P.branchLimitShort km.1 km.2) ∧
        (∀ k : K,
          IsPowerBalanced P.demand (s.genBase + s.genDeltaLong k) (s.shedBase + s.shedLong k) ∧
          (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
            longNodalInjection P s k v = 0) ∧
          (∀ g : Gen, 0 ≤ s.genBase g + s.genDeltaLong k g ∧
            s.genBase g + s.genDeltaLong k g ≤ P.genMax g) ∧
          (∀ g : Gen, |s.genDeltaLong k g| ≤ P.rampLimitLong k g) ∧
          (∀ d : Dem, 0 ≤ s.shedLong k d ∧ s.shedBase d + s.shedLong k d ≤ P.demand d) ∧
          ∑ d : Dem, s.shedLong k d ≤ P.maxLoadShedLong k) ∧
        (∀ km ∈ A.longCuts, -P.branchLimitLong km.1 km.2 ≤ longBranchFlows P s km.1 km.2 ∧
          longBranchFlows P s km.1 km.2 ≤ P.branchLimitLong km.1 km.2) := Iff.rfl

/-- Every full C-SCOPF-feasible schedule satisfies `IsMasterFeasible P A s` for every active cut
set `A`. -/
theorem IsCSCOPFFeasible.isMasterFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    {s : CSCOPFSchedule Gen Dem K} (hs : IsCSCOPFFeasible P s) (A : ActiveCutSet E K) :
    IsMasterFeasible P A s := by
  rw [isCSCOPFFeasible_iff, isBaseStateFeasible_iff] at hs
  rw [isMasterFeasible_iff]
  refine ⟨hs.1.1, hs.1.2.1, hs.1.2.2.1, hs.1.2.2.2.1, fun l _ ↦ hs.1.2.2.2.2 l,
    fun k ↦ ?_, fun km _ ↦ (hs.2.1 km.1).2.2.2.2.2.2 km.2,
    fun k ↦ ?_, fun km _ ↦ (hs.2.2 km.1).2.2.2.2.2.2 km.2⟩
  · have hk := hs.2.1 k
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1⟩
  · have hk := hs.2.2 k
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1⟩

/-- Enlarging the active cut set `A₁ ≤ A₂` tightens the master feasible set. -/
theorem IsMasterFeasible.mono_cutSet [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    {A₁ A₂ : ActiveCutSet E K} {s : CSCOPFSchedule Gen Dem K} (hle : A₁ ≤ A₂)
    (hm : IsMasterFeasible P A₂ s) : IsMasterFeasible P A₁ s := by
  rw [ActiveCutSet.le_iff] at hle
  rw [isMasterFeasible_iff] at hm ⊢
  obtain ⟨h1, h2, h3, h4, hb, hs_st, hs_cuts, hl_st, hl_cuts⟩ := hm
  exact ⟨h1, h2, h3, h4, fun l hl ↦ hb l (hle.1 hl), hs_st, fun km hkm ↦ hs_cuts km (hle.2.1 hkm),
    hl_st, fun km hkm ↦ hl_cuts km (hle.2.2 hkm)⟩

/-- With `ActiveCutSet.full`, `IsMasterFeasible P ActiveCutSet.full s` is equivalent to full
two-stage C-SCOPF feasibility `IsCSCOPFFeasible P s`. -/
theorem isMasterFeasible_full_iff [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    IsMasterFeasible P ActiveCutSet.full s ↔ IsCSCOPFFeasible P s := by
  refine ⟨fun hm ↦ ?_, fun hs ↦ hs.isMasterFeasible ActiveCutSet.full⟩
  rw [isMasterFeasible_iff] at hm
  obtain ⟨h1, h2, h3, h4, hb, hs_st, hs_cuts, hl_st, hl_cuts⟩ := hm
  rw [isCSCOPFFeasible_iff, isBaseStateFeasible_iff]
  refine ⟨⟨h1, h2, h3, h4, fun l ↦ hb l (Finset.mem_univ l)⟩, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hk := hs_st k
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
      fun l ↦ hs_cuts (k, l) (Finset.mem_univ _)⟩
  · have hk := hl_st k
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2,
      fun l ↦ hl_cuts (k, l) (Finset.mem_univ _)⟩

/-- Under `IsWellFormedParams P`, every master-feasible schedule has nonnegative base cost,
recourse cost, and EOC objective. -/
theorem baseCost_and_recourse_nonneg_of_isMasterFeasible [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [Fintype K] [DecidableEq V] [DecidableEq E]
    {P : CSCOPFParams V E Gen Dem K} {A : ActiveCutSet E K} {s : CSCOPFSchedule Gen Dem K}
    (hwf : IsWellFormedParams P) (hm : IsMasterFeasible P A s) :
    0 ≤ baseCost P s ∧ 0 ≤ expectedRecourseCost P s ∧ baseCost P s ≤ eocObjective P s := by
  obtain ⟨_, hcg, hv0, hprob, hrcs, hrcl, hvs, hvl, _⟩ := hwf
  rw [isMasterFeasible_iff] at hm
  obtain ⟨_, hgb, hdb, _, _, hs_st, _, hl_st, _⟩ := hm
  have hb : 0 ≤ baseCost P s :=
    add_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hcg g) (hgb g).1)
      (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hv0 d) (hdb d).1)
  have hr : 0 ≤ expectedRecourseCost P s := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hprob k) (add_nonneg ?_ ?_)
    · exact add_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hrcs k g) (abs_nonneg _))
        (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hvs k d) ((hs_st k).2.2.2.2.1 d).1)
    · exact add_nonneg (Finset.sum_nonneg fun g _ ↦ mul_nonneg (hrcl k g) (abs_nonneg _))
        (Finset.sum_nonneg fun d _ ↦ mul_nonneg (hvl k d) ((hl_st k).2.2.2.2.1 d).1)
  exact ⟨hb, hr, by rw [eocObjective_apply]; linarith⟩

/-- Optimal objective value of the relaxed master problem for active cut set `A`. -/
@[expose]
noncomputable def masterOptVal [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (A : ActiveCutSet E K) : ℝ :=
  sInf (eocObjective P '' {s | IsMasterFeasible P A s})
theorem masterOptVal_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (A : ActiveCutSet E K) :
    masterOptVal P A = sInf (eocObjective P '' {s | IsMasterFeasible P A s}) := rfl
@[simp, grind =] theorem masterOptVal_apply [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (A : ActiveCutSet E K) :
    masterOptVal P A = sInf (eocObjective P '' {s | IsMasterFeasible P A s}) := rfl

private lemma bddBelow_masterObjective [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hwf : IsWellFormedParams P) (A : ActiveCutSet E K) :
    BddBelow (eocObjective P '' {s | IsMasterFeasible P A s}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨s, hm, rfl⟩
  have ⟨hb, _, hle⟩ := baseCost_and_recourse_nonneg_of_isMasterFeasible hwf hm
  linarith

/-- **Monotonicity of Master Optimal Value**: adding thermal cuts (`A₁ ≤ A₂`) produces a
monotonically non-decreasing sequence of relaxed master lower bounds
`masterOptVal P A₁ ≤ masterOptVal P A₂`. -/
theorem masterOptVal_le_masterOptVal_of_le [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hwf : IsWellFormedParams P) {A₁ A₂ : ActiveCutSet E K}
    (hfeas : {s | IsMasterFeasible P A₂ s}.Nonempty) (hle : A₁ ≤ A₂) :
    masterOptVal P A₁ ≤ masterOptVal P A₂ := by
  rw [masterOptVal_def, masterOptVal_def]
  exact PaperLib.Optimization.csInf_le_csInf_of_relaxation
    (fun _ hs ↦ hs.mono_cutSet hle) hfeas (bddBelow_masterObjective hwf A₁)

/-- **Master Relaxation Lower-Bound Property**: for every active cut set `A`, the relaxed master
optimal value lower-bounds the full C-SCOPF optimal value `masterOptVal P A ≤ optValCSCOPF P`. -/
theorem masterOptVal_le_optValCSCOPF [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hwf : IsWellFormedParams P) (hfeas : {s | IsCSCOPFFeasible P s}.Nonempty)
    (A : ActiveCutSet E K) :
    masterOptVal P A ≤ optValCSCOPF P := by
  rw [masterOptVal_def, optValCSCOPF_def]
  exact PaperLib.Optimization.csInf_le_csInf_of_relaxation
    (fun _ hs ↦ hs.isMasterFeasible A) hfeas (bddBelow_masterObjective hwf A)

@[fun_prop] private lemma continuous_mulVec_const_master {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) : Continuous (fun x : n → ℝ ↦ M *ᵥ x) := by
  refine continuous_pi fun i ↦ ?_
  simpa only [Matrix.mulVec, dotProduct] using by fun_prop

private lemma continuous_nodalInjection_master [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (genBus : Gen → V) (demBus : Dem → V) (demand : Dem → ℝ)
    {X : Type*} [TopologicalSpace X] {ug : X → Gen → ℝ} {ud : X → Dem → ℝ}
    (hug : Continuous ug) (hud : Continuous ud) :
    Continuous (fun x ↦ nodalInjection genBus demBus demand (ug x) (ud x)) := by
  have h1 : Continuous (fun x ↦ ElectricalNetwork.assignmentMatrix genBus *ᵥ ug x) :=
    (continuous_mulVec_const_master (ElectricalNetwork.assignmentMatrix genBus)).comp hug
  have h2 : Continuous (fun x ↦ ElectricalNetwork.assignmentMatrix demBus *ᵥ (demand - ud x)) :=
    (continuous_mulVec_const_master (ElectricalNetwork.assignmentMatrix demBus)).comp
      ((continuous_const (y := demand)).sub hud)
  exact h1.sub h2

private lemma isClosed_isMasterFeasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (A : ActiveCutSet E K) :
    IsClosed {s : CSCOPFSchedule Gen Dem K | IsMasterFeasible P A s} := by
  have hbf_cont : Continuous (baseBranchFlows P) :=
    (continuous_mulVec_const_master P.grid.ptdfMatrix).comp (continuous_nodalInjection_master
      P.genBus P.demBus P.demand CSCOPFSchedule.continuous_genBase
      CSCOPFSchedule.continuous_shedBase)
  have h1 : IsClosed {s : CSCOPFSchedule Gen Dem K |
      IsPowerBalanced P.demand s.genBase s.shedBase} := by
    simp only [isPowerBalanced_iff]; exact isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {s : CSCOPFSchedule Gen Dem K |
      ∀ g, 0 ≤ s.genBase g ∧ s.genBase g ≤ P.genMax g} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter fun g ↦ ?_
    have hc : Continuous (fun s : CSCOPFSchedule Gen Dem K ↦ s.genBase g) := by fun_prop
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have h3 : IsClosed {s : CSCOPFSchedule Gen Dem K |
      ∀ d, 0 ≤ s.shedBase d ∧ s.shedBase d ≤ P.demand d} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter fun d ↦ ?_
    have hc : Continuous (fun s : CSCOPFSchedule Gen Dem K ↦ s.shedBase d) := by fun_prop
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have h4 : IsClosed {s : CSCOPFSchedule Gen Dem K | ∑ d, s.shedBase d ≤ P.maxLoadShedBase} :=
    isClosed_le (by fun_prop) continuous_const
  have hb_cuts : IsClosed {s : CSCOPFSchedule Gen Dem K |
      ∀ l ∈ A.baseBranches, -P.branchLimitBase l ≤ baseBranchFlows P s l ∧
        baseBranchFlows P s l ≤ P.branchLimitBase l} := by
    rw [Set.ofPred_forall]; refine isClosed_iInter fun l ↦ ?_
    rw [Set.ofPred_forall]; refine isClosed_iInter fun _ ↦ ?_
    exact (isClosed_le continuous_const ((continuous_apply l).comp hbf_cont)).inter
      (isClosed_le ((continuous_apply l).comp hbf_cont) continuous_const)
  have hstage : ∀ (rampLim : K → Gen → ℝ) (shedCap : K → ℝ)
      (Δug : CSCOPFSchedule Gen Dem K → K → Gen → ℝ)
      (Δud : CSCOPFSchedule Gen Dem K → K → Dem → ℝ),
      Continuous Δug → Continuous Δud →
      IsClosed {s : CSCOPFSchedule Gen Dem K | ∀ k : K,
        IsPowerBalanced P.demand (s.genBase + Δug s k) (s.shedBase + Δud s k) ∧
        (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
          nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s k)
            (s.shedBase + Δud s k) v = 0) ∧
        (∀ g : Gen, 0 ≤ s.genBase g + Δug s k g ∧ s.genBase g + Δug s k g ≤ P.genMax g) ∧
        (∀ g : Gen, |Δug s k g| ≤ rampLim k g) ∧
        (∀ d : Dem, 0 ≤ Δud s k d ∧ s.shedBase d + Δud s k d ≤ P.demand d) ∧
        ∑ d : Dem, Δud s k d ≤ shedCap k} := by
    intro rampLim shedCap Δug Δud hΔug hΔud
    rw [Set.ofPred_forall]; refine isClosed_iInter fun k ↦ ?_
    have hug : Continuous (fun s ↦ s.genBase + Δug s k) :=
      CSCOPFSchedule.continuous_genBase.add ((continuous_apply k).comp hΔug)
    have hud : Continuous (fun s ↦ s.shedBase + Δud s k) :=
      CSCOPFSchedule.continuous_shedBase.add ((continuous_apply k).comp hΔud)
    have hinj : Continuous (fun s ↦
        nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s k) (s.shedBase + Δud s k)) :=
      continuous_nodalInjection_master P.genBus P.demBus P.demand hug hud
    have hc1 : IsClosed {s : CSCOPFSchedule Gen Dem K |
        IsPowerBalanced P.demand (s.genBase + Δug s k) (s.shedBase + Δud s k)} := by
      simp only [isPowerBalanced_iff]; exact isClosed_eq (by fun_prop) (by fun_prop)
    have hc2 : IsClosed {s : CSCOPFSchedule Gen Dem K |
        ∀ v, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
          nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s k)
            (s.shedBase + Δud s k) v = 0} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun v ↦ ?_
      by_cases hv : P.grid.IsPostRefReachable (P.outageBranch k) v
      · have : {s : CSCOPFSchedule Gen Dem K |
            ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
              nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s k)
                (s.shedBase + Δud s k) v = 0} = Set.univ :=
          Set.eq_univ_of_forall fun _ hnv ↦ absurd hv hnv
        rw [this]; exact isClosed_univ
      · have : {s : CSCOPFSchedule Gen Dem K |
            ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
              nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s k)
                (s.shedBase + Δud s k) v = 0} =
            {s | nodalInjection P.genBus P.demBus P.demand (s.genBase + Δug s k)
              (s.shedBase + Δud s k) v = 0} :=
          Set.ext fun _ ↦ ⟨fun h ↦ h hv, fun h _ ↦ h⟩
        rw [this]; exact isClosed_eq ((continuous_apply v).comp hinj) continuous_const
    have hc3 : IsClosed {s : CSCOPFSchedule Gen Dem K |
        ∀ g, 0 ≤ s.genBase g + Δug s k g ∧ s.genBase g + Δug s k g ≤ P.genMax g} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun g ↦ ?_
      have hc : Continuous (fun s ↦ s.genBase g + Δug s k g) := (continuous_apply g).comp hug
      exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hc4 : IsClosed {s : CSCOPFSchedule Gen Dem K | ∀ g, |Δug s k g| ≤ rampLim k g} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun g ↦ ?_
      have hc : Continuous (fun s ↦ |Δug s k g|) :=
        ((continuous_apply g).comp ((continuous_apply k).comp hΔug)).abs
      exact isClosed_le hc continuous_const
    have hc5 : IsClosed {s : CSCOPFSchedule Gen Dem K |
        ∀ d, 0 ≤ Δud s k d ∧ s.shedBase d + Δud s k d ≤ P.demand d} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun d ↦ ?_
      have hd1 : Continuous (fun s ↦ Δud s k d) :=
        (continuous_apply d).comp ((continuous_apply k).comp hΔud)
      have hd2 : Continuous (fun s ↦ s.shedBase d + Δud s k d) := (continuous_apply d).comp hud
      exact (isClosed_le continuous_const hd1).inter (isClosed_le hd2 continuous_const)
    have hd_cont : ∀ d, Continuous (fun s ↦ Δud s k d) := fun d ↦
      (continuous_apply d).comp ((continuous_apply k).comp hΔud)
    have hc6 : IsClosed {s : CSCOPFSchedule Gen Dem K | ∑ d, Δud s k d ≤ shedCap k} :=
      isClosed_le (by fun_prop) continuous_const
    simpa only [Set.ofPred_and] using
      hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter hc6))))
  have hcuts : ∀ (branchLim : K → E → ℝ) (cuts : Finset (K × E))
      (Δug : CSCOPFSchedule Gen Dem K → K → Gen → ℝ)
      (Δud : CSCOPFSchedule Gen Dem K → K → Dem → ℝ),
      Continuous Δug → Continuous Δud →
      IsClosed {s : CSCOPFSchedule Gen Dem K |
        ∀ km ∈ cuts, -branchLim km.1 km.2 ≤ postBranchFlows P.grid (P.outageBranch km.1)
            (nodalInjection P.genBus P.demBus P.demand
              (s.genBase + Δug s km.1) (s.shedBase + Δud s km.1)) km.2 ∧
          postBranchFlows P.grid (P.outageBranch km.1)
            (nodalInjection P.genBus P.demBus P.demand
              (s.genBase + Δug s km.1) (s.shedBase + Δud s km.1)) km.2 ≤
            branchLim km.1 km.2} := by
    intro branchLim cuts Δug Δud hΔug hΔud
    rw [Set.ofPred_forall]; refine isClosed_iInter fun km ↦ ?_
    rw [Set.ofPred_forall]; refine isClosed_iInter fun _ ↦ ?_
    have hug : Continuous (fun s ↦ s.genBase + Δug s km.1) :=
      CSCOPFSchedule.continuous_genBase.add ((continuous_apply km.1).comp hΔug)
    have hud : Continuous (fun s ↦ s.shedBase + Δud s km.1) :=
      CSCOPFSchedule.continuous_shedBase.add ((continuous_apply km.1).comp hΔud)
    have hinj : Continuous (fun s ↦ nodalInjection P.genBus P.demBus P.demand
        (s.genBase + Δug s km.1) (s.shedBase + Δud s km.1)) :=
      continuous_nodalInjection_master P.genBus P.demBus P.demand hug hud
    have hfl : Continuous (fun s ↦ postBranchFlows P.grid (P.outageBranch km.1)
        (nodalInjection P.genBus P.demBus P.demand
          (s.genBase + Δug s km.1) (s.shedBase + Δud s km.1)) km.2) :=
      (continuous_apply km.2).comp ((continuous_mulVec_const_master
        (effectivePostPTDFMatrix P.grid (P.outageBranch km.1))).comp hinj)
    exact (isClosed_le continuous_const hfl).inter (isClosed_le hfl continuous_const)
  have hall := h1.inter (h2.inter (h3.inter (h4.inter (hb_cuts.inter
      ((hstage P.rampLimitShort P.maxLoadShedShort _ _
          CSCOPFSchedule.continuous_genDeltaShort CSCOPFSchedule.continuous_shedShort).inter
        ((hcuts P.branchLimitShort A.shortCuts _ _
            CSCOPFSchedule.continuous_genDeltaShort CSCOPFSchedule.continuous_shedShort).inter
          ((hstage P.rampLimitLong P.maxLoadShedLong _ _
              CSCOPFSchedule.continuous_genDeltaLong CSCOPFSchedule.continuous_shedLong).inter
            (hcuts P.branchLimitLong A.longCuts _ _
              CSCOPFSchedule.continuous_genDeltaLong CSCOPFSchedule.continuous_shedLong))))))))
  convert hall using 1
  ext s
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, isMasterFeasible_iff,
    shortBranchFlows_apply, longBranchFlows_apply]
  exact Iff.rfl

/-- Compactness of the relaxed master feasible set `{s | IsMasterFeasible P A s}`. -/
theorem isCompact_masterFeasibleSet [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (A : ActiveCutSet E K) :
    IsCompact {s : CSCOPFSchedule Gen Dem K | IsMasterFeasible P A s} := by
  let B :=
    (Set.univ.pi fun g ↦ Set.Icc 0 (P.genMax g)) ×ˢ
      (Set.univ.pi fun d ↦ Set.Icc 0 (P.demand d)) ×ˢ
      (Set.univ.pi fun k ↦ Set.univ.pi fun g ↦
        Set.Icc (-P.rampLimitShort k g) (P.rampLimitShort k g)) ×ˢ
      (Set.univ.pi fun (_ : K) ↦ Set.univ.pi fun d ↦ Set.Icc 0 (P.demand d)) ×ˢ
      (Set.univ.pi fun k ↦ Set.univ.pi fun g ↦
        Set.Icc (-P.rampLimitLong k g) (P.rampLimitLong k g)) ×ˢ
      (Set.univ.pi fun (_ : K) ↦ Set.univ.pi fun d ↦ Set.Icc 0 (P.demand d))
  have hB : IsCompact B :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod <|
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine (hB.image CSCOPFSchedule.tupleCLE.symm.continuous).of_isClosed_subset
    (isClosed_isMasterFeasible P A) fun s hs ↦ ?_
  change IsMasterFeasible P A s at hs
  rw [isMasterFeasible_iff] at hs
  obtain ⟨_, hgb, hdb, _, _, hs_st, _, hl_st, _⟩ := hs
  refine ⟨s.toTuple, ?_, CSCOPFSchedule.ofTuple_toTuple s⟩
  simp only [B, CSCOPFSchedule.toTuple_apply, Set.mem_prod, Set.mem_pi, Set.mem_univ, Set.mem_Icc]
  exact ⟨fun g _ ↦ hgb g, fun d _ ↦ hdb d,
    fun k _ g _ ↦ abs_le.mp ((hs_st k).2.2.2.1 g),
    fun k _ d _ ↦ ⟨((hs_st k).2.2.2.2.1 d).1, by linarith [(hdb d).1, ((hs_st k).2.2.2.2.1 d).2]⟩,
    fun k _ g _ ↦ abs_le.mp ((hl_st k).2.2.2.1 g),
    fun k _ d _ ↦ ⟨((hl_st k).2.2.2.2.1 d).1, by linarith [(hdb d).1, ((hl_st k).2.2.2.2.1 d).2]⟩⟩

/-- Global minimum attainment for the relaxed master problem: whenever `{s | IsMasterFeasible P A
s}` is nonempty, `eocObjective P` attains `masterOptVal P A`. -/
theorem exists_isMinOn_master [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [Fintype K]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K} {A : ActiveCutSet E K}
    (hfeas : {s | IsMasterFeasible P A s}.Nonempty) :
    ∃ s_opt : CSCOPFSchedule Gen Dem K, IsMasterFeasible P A s_opt ∧
      IsMinOn (eocObjective P) {s | IsMasterFeasible P A s} s_opt ∧
      eocObjective P s_opt = masterOptVal P A := by
  obtain ⟨s_opt, hs_opt, hmin⟩ := (isCompact_masterFeasibleSet P A).exists_isMinOn hfeas
    (continuous_eocObjective P).continuousOn
  exact ⟨s_opt, hs_opt, hmin, (PaperLib.Optimization.sInf_eq_value_of_isMinOn hmin hs_opt).symm⟩

end RelaxedMaster

/-! ### 3. Pre-Iteration Separation Handling and Contingency Screening -/

section Screening

variable {V E Gen Dem K : Type*}

/-- Pre-iteration system-separation corrective handling predicate: for every contingency `k`
that separates the network from `P.grid.refBus`, corrective load shedding and generation
redispatch enforce zero net active power injection on every disconnected non-reference bus in
both the short-term and long-term post-contingency states. -/
@[expose] def IsSeparationHandled [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) : Prop :=
  ∀ k : K, ¬ P.grid.IsPostRefConnected (P.outageBranch k) →
    (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
      shortNodalInjection P s k v = 0) ∧
    (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
      longNodalInjection P s k v = 0)

theorem IsSeparationHandled_def [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    IsSeparationHandled P s =
      (∀ k : K, ¬ P.grid.IsPostRefConnected (P.outageBranch k) →
        (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
          shortNodalInjection P s k v = 0) ∧
        (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
          longNodalInjection P s k v = 0)) := rfl

@[grind =] theorem isSeparationHandled_iff [Fintype Gen] [Fintype Dem] [DecidableEq V]
    (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K) :
    IsSeparationHandled P s ↔
      ∀ k : K, ¬ P.grid.IsPostRefConnected (P.outageBranch k) →
        (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
          shortNodalInjection P s k v = 0) ∧
        (∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
          longNodalInjection P s k v = 0) := Iff.rfl

/-- Every master-feasible schedule satisfies `IsSeparationHandled P s`. -/
theorem IsMasterFeasible.isSeparationHandled [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K} {A : ActiveCutSet E K}
    {s : CSCOPFSchedule Gen Dem K} (hm : IsMasterFeasible P A s) :
    IsSeparationHandled P s := by
  rw [isMasterFeasible_iff] at hm
  exact fun k _ ↦ ⟨(hm.2.2.2.2.2.1 k).2.1, (hm.2.2.2.2.2.2.2.1 k).2.1⟩

/-- Under `IsSeparationHandled P s`, short-term net nodal injection vanishes on all unreachable
buses in every contingency `k` (whether separating or connected). -/
theorem IsSeparationHandled.shortNodalInjection_eq_zero_of_not_reachable [Fintype Gen] [Fintype Dem]
    [DecidableEq V] {P : CSCOPFParams V E Gen Dem K} {s : CSCOPFSchedule Gen Dem K}
    (hsep : IsSeparationHandled P s) (k : K) {v : V}
    (hv : ¬ P.grid.IsPostRefReachable (P.outageBranch k) v) :
    shortNodalInjection P s k v = 0 := by
  have hnotconn : ¬ P.grid.IsPostRefConnected (P.outageBranch k) := fun hc ↦ hv (hc v)
  exact (hsep k hnotconn).1 v hv

/-- Under `IsSeparationHandled P s`, long-term net nodal injection vanishes on all unreachable
buses in every contingency `k`. -/
theorem IsSeparationHandled.longNodalInjection_eq_zero_of_not_reachable [Fintype Gen] [Fintype Dem]
    [DecidableEq V] {P : CSCOPFParams V E Gen Dem K} {s : CSCOPFSchedule Gen Dem K}
    (hsep : IsSeparationHandled P s) (k : K) {v : V}
    (hv : ¬ P.grid.IsPostRefReachable (P.outageBranch k) v) :
    longNodalInjection P s k v = 0 := by
  have hnotconn : ¬ P.grid.IsPostRefConnected (P.outageBranch k) := fun hc ↦ hv (hc v)
  exact (hsep k hnotconn).2 v hv

/-- Contingency-screening short-term post-contingency branch flows: evaluates Method I
(`P.grid.method1Flows`) on non-separating contingencies and radial-island Sherman–Morrison rows
(`P.grid.islandedPTDFRow`) on separating contingencies. -/
@[expose] noncomputable def screenedShortFlows [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) : E → ℝ :=
  let P_inj := shortNodalInjection P s k
  let P_red : {v : V // v ≠ P.grid.refBus} → ℝ := fun u ↦ P_inj u.1
  @ite _ (P.grid.IsPostRefConnected (P.outageBranch k)) (Classical.propDecidable _)
    (P.grid.method1Flows (P.outageBranch k) P_red)
    (fun m ↦ P.grid.islandedPTDFRow (P.outageBranch k) m ⬝ᵥ P_inj)

theorem screenedShortFlows_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    screenedShortFlows P s k =
      @ite _ (P.grid.IsPostRefConnected (P.outageBranch k)) (Classical.propDecidable _)
        (P.grid.method1Flows (P.outageBranch k) fun u ↦ shortNodalInjection P s k u.1)
        (fun m ↦ P.grid.islandedPTDFRow (P.outageBranch k) m ⬝ᵥ
          shortNodalInjection P s k) := rfl

@[simp, grind =] theorem screenedShortFlows_apply [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) (m : E) :
    screenedShortFlows P s k m =
      (@ite _ (P.grid.IsPostRefConnected (P.outageBranch k)) (Classical.propDecidable _)
        (P.grid.method1Flows (P.outageBranch k) fun u ↦ shortNodalInjection P s k u.1)
        (fun e ↦ P.grid.islandedPTDFRow (P.outageBranch k) e ⬝ᵥ
          shortNodalInjection P s k)) m := rfl

private lemma contPTDFMatrix_mulVec_eq_contReducedPTDFMatrix_mulVec [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : PowerGrid V E) (l : E) (P_inj : V → ℝ) :
    G.contPTDFMatrix l *ᵥ P_inj = G.contReducedPTDFMatrix l *ᵥ fun u ↦ P_inj u.1 := by
  ext m
  rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ G.refBus),
    G.contPTDFMatrix_col_refBus l m, zero_mul, zero_add]
  have hsub : ∀ u : {v : V // v ≠ G.refBus},
      G.contPTDFMatrix l m u.1 = G.contReducedPTDFMatrix l m u := fun u ↦
    congrFun (congrFun (G.contPTDFMatrix_submatrix_eq_contReducedPTDFMatrix l) m) u
  have hsum : ∑ x ∈ Finset.univ.erase G.refBus, G.contPTDFMatrix l m x * P_inj x =
      ∑ u : {v : V // v ≠ G.refBus}, G.contPTDFMatrix l m u.1 * P_inj u.1 :=
    Finset.sum_subtype (Finset.univ.erase G.refBus) (p := (· ≠ G.refBus))
      (fun x ↦ by simp) (fun x ↦ G.contPTDFMatrix l m x * P_inj x)
  rw [hsum, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [hsub u]

/-- **Screening Flow Exactness**: under reference-bus connectivity, short-term system power
balance, and pre-iteration separation handling, `screenedShortFlows P s k` coincides identically
with `shortBranchFlows P s k` across all branches `E`. -/
theorem screenedShortFlows_eq_shortBranchFlows [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    {s : CSCOPFSchedule Gen Dem K} {k : K} (hconn : P.grid.IsRefConnected)
    (hbal : IsPowerBalanced P.demand (s.genBase + s.genDeltaShort k) (s.shedBase + s.shedShort k))
    (hsep : IsSeparationHandled P s) :
    screenedShortFlows P s k = shortBranchFlows P s k := by
  rw [screenedShortFlows_def, shortBranchFlows_def]
  split_ifs with hpost
  · rw [P.grid.method1Flows_eq_method2Flows hpost,
      P.grid.method2Flows_eq_contReducedPTDFMatrix_mulVec,
      postBranchFlows_of_isPostRefConnected hpost,
      contPTDFMatrix_mulVec_eq_contReducedPTDFMatrix_mulVec]
  · have hsum0 : ∑ v : V, shortNodalInjection P s k v = 0 :=
      (sum_nodalInjection_eq_zero_iff_isPowerBalanced _ _ _ _ _).mpr hbal
    have hcut : ∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v →
        shortNodalInjection P s k v = 0 :=
      fun _ hv ↦ hsep.shortNodalInjection_eq_zero_of_not_reachable k hv
    rw [postBranchFlows_of_not_isPostRefConnected hpost]
    ext m
    exact (PowerGrid.islandedPTDFRow_dotProduct_eq_flows_of_islanded
      hconn hpost hsum0 hcut m).2

/-- Maximum short-term post-contingency branch thermal overload (clamped at `0` when no branch is
overloaded) for contingency `k` evaluated via `screenedShortFlows`. -/
@[expose] noncomputable def shortTermMaxOverload [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) : ℝ :=
  Finset.univ.fold max 0 fun m : E ↦
    max (|screenedShortFlows P s k m| - P.branchLimitShort k m) 0

theorem shortTermMaxOverload_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    shortTermMaxOverload P s k =
      Finset.univ.fold max 0 fun m : E ↦
        max (|screenedShortFlows P s k m| - P.branchLimitShort k m) 0 := rfl

@[simp, grind =] theorem shortTermMaxOverload_apply [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    shortTermMaxOverload P s k =
      Finset.univ.fold max 0 fun m : E ↦
        max (|screenedShortFlows P s k m| - P.branchLimitShort k m) 0 := rfl

private lemma finset_fold_max_le_iff {α : Type*} (s : Finset α) (f : α → ℝ)
    (b c : ℝ) : s.fold max b f ≤ c ↔ b ≤ c ∧ ∀ x ∈ s, f x ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.fold_insert ha, max_le_iff, ih]
      constructor
      · rintro ⟨ha_le, hb_le, hs_le⟩
        refine ⟨hb_le, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact ha_le
        · exact hs_le x hxs
      · rintro ⟨hb_le, hall⟩
        exact ⟨hall a (Finset.mem_insert_self a s), hb_le,
          fun x hx ↦ hall x (Finset.mem_insert_of_mem hx)⟩

/-- `shortTermMaxOverload P s k` is always nonnegative. -/
theorem shortTermMaxOverload_nonneg [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    0 ≤ shortTermMaxOverload P s k := by
  by_contra hlt
  push Not at hlt
  have hle := ((finset_fold_max_le_iff Finset.univ
    (fun m : E ↦ max (|screenedShortFlows P s k m| - P.branchLimitShort k m) 0)
    0 (shortTermMaxOverload P s k)).mp le_rfl).1
  linarith

/-- `shortTermMaxOverload P s k = 0` holds if and only if no branch violates its short-term
thermal limit under `screenedShortFlows P s k`. -/
theorem shortTermMaxOverload_eq_zero_iff [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (k : K) :
    shortTermMaxOverload P s k = 0 ↔
      ∀ m : E, -P.branchLimitShort k m ≤ screenedShortFlows P s k m ∧
        screenedShortFlows P s k m ≤ P.branchLimitShort k m := by
  have hle0 : shortTermMaxOverload P s k = 0 ↔ shortTermMaxOverload P s k ≤ 0 :=
    ⟨le_of_eq, fun h ↦ le_antisymm h (shortTermMaxOverload_nonneg P s k)⟩
  rw [hle0, shortTermMaxOverload_def, finset_fold_max_le_iff]
  simp only [le_rfl, Finset.mem_univ, max_le_iff, sub_nonpos, abs_le, and_true, true_and,
    forall_true_left]

/-- Monotone contingency ranking predicate stating that `order : List K` sorts contingencies in
non-increasing order of `shortTermMaxOverload P s` (from highest overload to lowest). -/
@[expose] def isSortedByShortOverload [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (order : List K) : Prop :=
  order.Pairwise fun k₁ k₂ ↦ shortTermMaxOverload P s k₂ ≤ shortTermMaxOverload P s k₁

theorem isSortedByShortOverload_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (order : List K) :
    isSortedByShortOverload P s order =
      order.Pairwise (fun k₁ k₂ ↦ shortTermMaxOverload P s k₂ ≤ shortTermMaxOverload P s k₁) := rfl

@[simp, grind =] theorem isSortedByShortOverload_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (order : List K) :
    isSortedByShortOverload P s order ↔
      order.Pairwise fun k₁ k₂ ↦ shortTermMaxOverload P s k₂ ≤ shortTermMaxOverload P s k₁ :=
  Iff.rfl

private noncomputable def insertByScore (score : K → ℝ) (k : K) : List K → List K
  | [] => [k]
  | h :: t =>
      @ite _ (score h ≤ score k) (Classical.propDecidable _)
        (k :: h :: t) (h :: insertByScore score k t)

private lemma perm_insertByScore (score : K → ℝ) (k : K) (l : List K) :
    (insertByScore score k l).Perm (k :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons h t ih =>
      unfold insertByScore
      split_ifs
      · exact List.Perm.refl _
      · exact (ih.cons h).trans (List.Perm.swap k h t)

private lemma pairwise_insertByScore (score : K → ℝ) (k : K) {l : List K}
    (hl : l.Pairwise fun a b ↦ score b ≤ score a) :
    (insertByScore score k l).Pairwise fun a b ↦ score b ≤ score a := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons h t ih =>
      unfold insertByScore
      split_ifs with hle
      · rw [List.pairwise_cons] at hl ⊢
        exact ⟨fun b hb ↦ by
          rcases List.mem_cons.mp hb with rfl | hbt
          · exact hle
          · exact (hl.1 b hbt).trans hle, List.pairwise_cons.mpr hl⟩
      · push Not at hle
        rw [List.pairwise_cons] at hl ⊢
        refine ⟨fun b hb ↦ ?_, ih hl.2⟩
        rcases List.mem_cons.mp ((perm_insertByScore score k t).mem_iff.mp hb) with rfl | hbt
        · exact hle.le
        · exact hl.1 b hbt

private noncomputable def sortByScore (score : K → ℝ) : List K → List K
  | [] => []
  | h :: t => insertByScore score h (sortByScore score t)

private lemma perm_sortByScore (score : K → ℝ) (l : List K) : (sortByScore score l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons h t ih => exact (perm_insertByScore score h _).trans (ih.cons h)

private lemma pairwise_sortByScore (score : K → ℝ) (l : List K) :
    (sortByScore score l).Pairwise fun a b ↦ score b ≤ score a := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons h t ih => exact pairwise_insertByScore score h ih

/-- Existence of a complete contingency ranking `order : List K` containing every contingency
`k : K` and sorted in non-increasing order of `shortTermMaxOverload P s`. -/
theorem exists_sorted_contingency_list [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Finite K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) :
    ∃ order : List K, (∀ k : K, k ∈ order) ∧ isSortedByShortOverload P s order := by
  let _ := Fintype.ofFinite K
  refine ⟨sortByScore (shortTermMaxOverload P s) Finset.univ.toList, fun k ↦ ?_,
    pairwise_sortByScore (shortTermMaxOverload P s) Finset.univ.toList⟩
  exact (perm_sortByScore _ _).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ k))

end Screening

/-! ### 4. Method III Cut Exactness and Iterative Cutting-Plane Step -/

section CuttingPlaneStep

variable {V E Gen Dem K : Type*}

/-- Linear post-contingency PTDF cut row on all buses `V` for contingency `k` and monitored
branch `m`: uses `P.grid.method3PTDFRow (P.outageBranch k) m` (zero-padded at `P.grid.refBus`)
on non-separating contingencies, and `P.grid.islandedPTDFRow (P.outageBranch k) m` on separating
contingencies. -/
@[expose] noncomputable def method3CutRow [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (P : CSCOPFParams V E Gen Dem K) (k : K) (m : E) : V → ℝ :=
  @ite _ (P.grid.IsPostRefConnected (P.outageBranch k)) (Classical.propDecidable _)
    (fun v ↦ if hv : v ≠ P.grid.refBus then
      P.grid.method3PTDFRow (P.outageBranch k) m ⟨v, hv⟩ else 0)
    (P.grid.islandedPTDFRow (P.outageBranch k) m)

theorem method3CutRow_def [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (P : CSCOPFParams V E Gen Dem K) (k : K) (m : E) :
    method3CutRow P k m =
      @ite _ (P.grid.IsPostRefConnected (P.outageBranch k)) (Classical.propDecidable _)
        (fun v ↦ if hv : v ≠ P.grid.refBus then
          P.grid.method3PTDFRow (P.outageBranch k) m ⟨v, hv⟩ else 0)
        (P.grid.islandedPTDFRow (P.outageBranch k) m) := rfl

@[simp, grind =] theorem method3CutRow_apply [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (P : CSCOPFParams V E Gen Dem K) (k : K) (m : E) (v : V) :
    method3CutRow P k m v =
      (@ite _ (P.grid.IsPostRefConnected (P.outageBranch k)) (Classical.propDecidable _)
        (fun w ↦ if hw : w ≠ P.grid.refBus then
          P.grid.method3PTDFRow (P.outageBranch k) m ⟨w, hw⟩ else 0)
        (P.grid.islandedPTDFRow (P.outageBranch k) m)) v := rfl

/-- When `P.grid.IsPostRefConnected (P.outageBranch k)`, `method3CutRow P k m` equals
`P.grid.method3FullPTDFRow (P.outageBranch k) m`. -/
theorem method3CutRow_eq_method3FullPTDFRow_of_isPostRefConnected [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K} {k : K}
    (hpost : P.grid.IsPostRefConnected (P.outageBranch k)) (m : E) :
    method3CutRow P k m = P.grid.method3FullPTDFRow (P.outageBranch k) m := by
  ext v
  simp only [method3CutRow_apply, hpost, ↓reduceIte]
  split_ifs with hp
  · exact (P.grid.method3FullPTDFRow_coe (P.outageBranch k) m ⟨v, hp⟩).symm
  · push Not at hp; subst hp; exact (P.grid.method3FullPTDFRow_refBus (P.outageBranch k) m).symm

/-- When `¬ P.grid.IsPostRefConnected (P.outageBranch k)`, `method3CutRow P k m` equals
`P.grid.islandedPTDFRow (P.outageBranch k) m`. -/
theorem method3CutRow_eq_islandedPTDFRow_of_not_isPostRefConnected [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K} {k : K}
    (hsep : ¬ P.grid.IsPostRefConnected (P.outageBranch k)) (m : E) :
    method3CutRow P k m = P.grid.islandedPTDFRow (P.outageBranch k) m := by
  simp only [method3CutRow_def, hsep, ↓reduceIte]

/-- **Method III Cut Exactness**: for every balanced nodal injection `P_inj` vanishing on buses
disconnected from `P.grid.refBus` after outaging `P.outageBranch k`, pairing `method3CutRow P k m`
with `P_inj` yields the exact post-contingency branch flow `postBranchFlows P.grid
(P.outageBranch k) P_inj m`. -/
theorem method3CutRow_dotProduct_eq_postBranchFlows [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] {P : CSCOPFParams V E Gen Dem K} (hconn : P.grid.IsRefConnected) (k : K)
    {P_inj : V → ℝ} (hbal : ∑ v : V, P_inj v = 0)
    (hcut : ∀ v : V, ¬ P.grid.IsPostRefReachable (P.outageBranch k) v → P_inj v = 0) (m : E) :
    method3CutRow P k m ⬝ᵥ P_inj = postBranchFlows P.grid (P.outageBranch k) P_inj m := by
  by_cases hpost : P.grid.IsPostRefConnected (P.outageBranch k)
  · rw [method3CutRow_eq_method3FullPTDFRow_of_isPostRefConnected hpost m,
      P.grid.method3FullPTDFRow_eq_contPTDFMatrix_row hpost m,
      postBranchFlows_of_isPostRefConnected hpost]; rfl
  · rw [method3CutRow_eq_islandedPTDFRow_of_not_isPostRefConnected hpost m,
      postBranchFlows_of_not_isPostRefConnected hpost]
    exact (PowerGrid.islandedPTDFRow_dotProduct_eq_flows_of_islanded
      hconn hpost hbal hcut m).2

/-- Pre-contingency branch `l` violates its thermal limit under schedule `s`. -/
@[expose]
def isBaseBranchViolated [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K)
    (l : E) : Prop :=
  ¬ (-P.branchLimitBase l ≤ baseBranchFlows P s l ∧ baseBranchFlows P s l ≤ P.branchLimitBase l)
theorem isBaseBranchViolated_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (l : E) :
    isBaseBranchViolated P s l =
      ¬ (-P.branchLimitBase l ≤ baseBranchFlows P s l ∧
        baseBranchFlows P s l ≤ P.branchLimitBase l) := rfl
@[simp, grind =] theorem isBaseBranchViolated_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (l : E) :
    isBaseBranchViolated P s l ↔
      ¬ (-P.branchLimitBase l ≤ baseBranchFlows P s l ∧
        baseBranchFlows P s l ≤ P.branchLimitBase l) := Iff.rfl

/-- Short-term post-contingency pair `(k, m)` violates its thermal limit under schedule `s`. -/
@[expose] def isShortCutViolated [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K)
    (km : K × E) : Prop :=
  ¬ (-P.branchLimitShort km.1 km.2 ≤ shortBranchFlows P s km.1 km.2 ∧
      shortBranchFlows P s km.1 km.2 ≤ P.branchLimitShort km.1 km.2)
theorem isShortCutViolated_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (km : K × E) :
    isShortCutViolated P s km =
      ¬ (-P.branchLimitShort km.1 km.2 ≤ shortBranchFlows P s km.1 km.2 ∧
        shortBranchFlows P s km.1 km.2 ≤ P.branchLimitShort km.1 km.2) := rfl
@[simp, grind =] theorem isShortCutViolated_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (km : K × E) :
    isShortCutViolated P s km ↔
      ¬ (-P.branchLimitShort km.1 km.2 ≤ shortBranchFlows P s km.1 km.2 ∧
        shortBranchFlows P s km.1 km.2 ≤ P.branchLimitShort km.1 km.2) := Iff.rfl

/-- Long-term post-contingency pair `(k, m)` violates its thermal limit under schedule `s`. -/
@[expose] def isLongCutViolated [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem] [DecidableEq V]
    [DecidableEq E] (P : CSCOPFParams V E Gen Dem K) (s : CSCOPFSchedule Gen Dem K)
    (km : K × E) : Prop :=
  ¬ (-P.branchLimitLong km.1 km.2 ≤ longBranchFlows P s km.1 km.2 ∧
      longBranchFlows P s km.1 km.2 ≤ P.branchLimitLong km.1 km.2)
theorem isLongCutViolated_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (km : K × E) :
    isLongCutViolated P s km =
      ¬ (-P.branchLimitLong km.1 km.2 ≤ longBranchFlows P s km.1 km.2 ∧
        longBranchFlows P s km.1 km.2 ≤ P.branchLimitLong km.1 km.2) := rfl
@[simp, grind =] theorem isLongCutViolated_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (s : CSCOPFSchedule Gen Dem K) (km : K × E) :
    isLongCutViolated P s km ↔
      ¬ (-P.branchLimitLong km.1 km.2 ≤ longBranchFlows P s km.1 km.2 ∧
        longBranchFlows P s km.1 km.2 ≤ P.branchLimitLong km.1 km.2) := Iff.rfl

/-- A master-feasible schedule `s` satisfies full `IsCSCOPFFeasible P s` if and only if no
pre-contingency, short-term, or long-term branch thermal limit is violated. -/
theorem isCSCOPFFeasible_iff_not_violated_of_isMasterFeasible [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    {A : ActiveCutSet E K} {s : CSCOPFSchedule Gen Dem K} (hm : IsMasterFeasible P A s) :
    IsCSCOPFFeasible P s ↔
      (∀ l : E, ¬ isBaseBranchViolated P s l) ∧
      (∀ km : K × E, ¬ isShortCutViolated P s km) ∧
      (∀ km : K × E, ¬ isLongCutViolated P s km) := by
  rw [isMasterFeasible_iff] at hm
  obtain ⟨h1, h2, h3, h4, _, hs_st, _, hl_st, _⟩ := hm
  rw [isCSCOPFFeasible_iff, isBaseStateFeasible_iff]
  simp only [isBaseBranchViolated_iff, isShortCutViolated_iff, isLongCutViolated_iff, not_not]
  refine ⟨fun ⟨hb, hs, hl⟩ ↦ ⟨hb.2.2.2.2, fun km ↦ (hs km.1).2.2.2.2.2.2 km.2,
      fun km ↦ (hl km.1).2.2.2.2.2.2 km.2⟩,
    fun ⟨hb, hs, hl⟩ ↦ ⟨⟨h1, h2, h3, h4, hb⟩, fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · have hk := hs_st k
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2, fun m ↦ hs (k, m)⟩
  · have hk := hl_st k
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2, fun m ↦ hl (k, m)⟩

/-- One step of the iterative cutting-plane algorithm from active cut set `A` at master-feasible
schedule `s` to updated cut set `A'`:
- if `s` has no violated pre- or post-contingency branch thermal limits (`IsCSCOPFFeasible P s`),
  then `A' = A` (termination);
- otherwise (`¬ IsCSCOPFFeasible P s`), `A ⊂ A'` by inserting violated branch thermal limit(s). -/
@[expose] def IsValidCuttingPlaneStep [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (A : ActiveCutSet E K) (s : CSCOPFSchedule Gen Dem K) (A' : ActiveCutSet E K) : Prop :=
  IsMasterFeasible P A s ∧
    @ite _ (IsCSCOPFFeasible P s) (Classical.propDecidable _)
      (A' = A)
      (A ⊂ A' ∧
        (∀ l ∈ A'.baseBranches, l ∉ A.baseBranches → isBaseBranchViolated P s l) ∧
        (∀ km ∈ A'.shortCuts, km ∉ A.shortCuts → isShortCutViolated P s km) ∧
        (∀ km ∈ A'.longCuts, km ∉ A.longCuts → isLongCutViolated P s km))

theorem IsValidCuttingPlaneStep_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (A : ActiveCutSet E K) (s : CSCOPFSchedule Gen Dem K) (A' : ActiveCutSet E K) :
    IsValidCuttingPlaneStep P A s A' =
      (IsMasterFeasible P A s ∧
        @ite _ (IsCSCOPFFeasible P s) (Classical.propDecidable _)
          (A' = A)
          (A ⊂ A' ∧
            (∀ l ∈ A'.baseBranches, l ∉ A.baseBranches → isBaseBranchViolated P s l) ∧
            (∀ km ∈ A'.shortCuts, km ∉ A.shortCuts → isShortCutViolated P s km) ∧
            (∀ km ∈ A'.longCuts, km ∉ A.longCuts → isLongCutViolated P s km))) := rfl

@[grind =] theorem isValidCuttingPlaneStep_iff [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (A : ActiveCutSet E K) (s : CSCOPFSchedule Gen Dem K) (A' : ActiveCutSet E K) :
    IsValidCuttingPlaneStep P A s A' ↔
      IsMasterFeasible P A s ∧
        @ite _ (IsCSCOPFFeasible P s) (Classical.propDecidable _)
          (A' = A)
          (A ⊂ A' ∧
            (∀ l ∈ A'.baseBranches, l ∉ A.baseBranches → isBaseBranchViolated P s l) ∧
            (∀ km ∈ A'.shortCuts, km ∉ A.shortCuts → isShortCutViolated P s km) ∧
            (∀ km ∈ A'.longCuts, km ∉ A.longCuts → isLongCutViolated P s km)) := Iff.rfl

/-- When `s` is already C-SCOPF-feasible, any valid cutting-plane step terminates with `A' = A`. -/
theorem IsValidCuttingPlaneStep.eq_of_feasible [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K} {A A' : ActiveCutSet E K}
    {s : CSCOPFSchedule Gen Dem K} (hstep : IsValidCuttingPlaneStep P A s A')
    (hfeas : IsCSCOPFFeasible P s) : A' = A := by
  simp only [isValidCuttingPlaneStep_iff, hfeas, ↓reduceIte] at hstep
  exact hstep.2

/-- When `s` is not yet C-SCOPF-feasible, any valid cutting-plane step strictly enlarges the
active cut set (`A ⊂ A'`) and strictly increases its cardinality (`A.card < A'.card`). -/
theorem IsValidCuttingPlaneStep.ssubset_and_card_lt_of_not_feasible [Fintype V] [Fintype E]
    [Fintype Gen] [Fintype Dem] [DecidableEq V] [DecidableEq E]
    {P : CSCOPFParams V E Gen Dem K} {A A' : ActiveCutSet E K} {s : CSCOPFSchedule Gen Dem K}
    (hstep : IsValidCuttingPlaneStep P A s A') (hnfeas : ¬ IsCSCOPFFeasible P s) :
    A ⊂ A' ∧ A.card < A'.card := by
  simp only [isValidCuttingPlaneStep_iff, hnfeas, ↓reduceIte] at hstep
  exact ⟨hstep.2.1, ActiveCutSet.card_lt_of_ssubset hstep.2.1⟩

/-- Canonical batch cut-generation update inserting all violated pre-contingency, short-term,
and long-term branch thermal cuts into `A`. -/
@[expose]
noncomputable def cuttingPlaneNextCutSet [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (A : ActiveCutSet E K) (s : CSCOPFSchedule Gen Dem K) : ActiveCutSet E K := by
  classical
  exact ⟨A.baseBranches ∪ Finset.univ.filter (isBaseBranchViolated P s),
    A.shortCuts ∪ Finset.univ.filter (isShortCutViolated P s),
    A.longCuts ∪ Finset.univ.filter (isLongCutViolated P s)⟩

theorem cuttingPlaneNextCutSet_def [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] (P : CSCOPFParams V E Gen Dem K)
    (A : ActiveCutSet E K) (s : CSCOPFSchedule Gen Dem K) :
    cuttingPlaneNextCutSet P A s = by
      classical
      exact ⟨A.baseBranches ∪ Finset.univ.filter (isBaseBranchViolated P s),
        A.shortCuts ∪ Finset.univ.filter (isShortCutViolated P s),
        A.longCuts ∪ Finset.univ.filter (isLongCutViolated P s)⟩ := rfl

/-- For every master-feasible schedule `s`, `cuttingPlaneNextCutSet P A s` defines a valid
cutting-plane transition. -/
theorem isValidCuttingPlaneStep_cuttingPlaneNextCutSet [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [Fintype K] [DecidableEq V] [DecidableEq E]
    {P : CSCOPFParams V E Gen Dem K} {A : ActiveCutSet E K} {s : CSCOPFSchedule Gen Dem K}
    (hm : IsMasterFeasible P A s) :
    IsValidCuttingPlaneStep P A s (cuttingPlaneNextCutSet P A s) := by
  classical
  rw [isValidCuttingPlaneStep_iff]
  refine ⟨hm, ?_⟩
  by_cases hfeas : IsCSCOPFFeasible P s
  · simp only [hfeas, ↓reduceIte]
    have hnv := (isCSCOPFFeasible_iff_not_violated_of_isMasterFeasible hm).mp hfeas
    ext x <;> simp only [cuttingPlaneNextCutSet_def, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, hnv.1, hnv.2.1, hnv.2.2, or_false]
  · simp only [hfeas, ↓reduceIte]
    have hle : A ≤ cuttingPlaneNextCutSet P A s :=
      ⟨Finset.subset_union_left, Finset.subset_union_left, Finset.subset_union_left⟩
    have hne : A ≠ cuttingPlaneNextCutSet P A s := by
      intro heq
      apply hfeas
      rw [isCSCOPFFeasible_iff_not_violated_of_isMasterFeasible hm]
      refine ⟨fun l hvl ↦ ?_, fun km hvs ↦ ?_, fun km hvl ↦ ?_⟩
      · have hmem : l ∈ (cuttingPlaneNextCutSet P A s).baseBranches := by
          simp only [cuttingPlaneNextCutSet_def, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, hvl, or_true]
        rw [← heq] at hmem
        exact hvl (((isMasterFeasible_iff P A s).mp hm).2.2.2.2.1 l hmem)
      · have hmem : km ∈ (cuttingPlaneNextCutSet P A s).shortCuts := by
          simp only [cuttingPlaneNextCutSet_def, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, hvs, or_true]
        rw [← heq] at hmem
        exact hvs (((isMasterFeasible_iff P A s).mp hm).2.2.2.2.2.2.1 km hmem)
      · have hmem : km ∈ (cuttingPlaneNextCutSet P A s).longCuts := by
          simp only [cuttingPlaneNextCutSet_def, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, hvl, or_true]
        rw [← heq] at hmem
        exact hvl (((isMasterFeasible_iff P A s).mp hm).2.2.2.2.2.2.2.2 km hmem)
    refine ⟨lt_iff_le_and_ne.mpr ⟨hle, hne⟩, fun l hl hl_not ↦ ?_, fun km hkm hkm_not ↦ ?_,
      fun km hkm hkm_not ↦ ?_⟩
    · simp only [cuttingPlaneNextCutSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hl
      exact hl.resolve_left hl_not
    · simp only [cuttingPlaneNextCutSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hkm
      exact hkm.resolve_left hkm_not
    · simp only [cuttingPlaneNextCutSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at hkm
      exact hkm.resolve_left hkm_not

end CuttingPlaneStep

/-! ### 5. Exact Objective Equality and Finite Convergence (Contribution 1a) -/

section Convergence

variable {V E Gen Dem K : Type*}

/-- **Exact Objective Equality at Termination (Contribution 1a)**: if an optimal solution `s` of
the relaxed master problem `IsMasterFeasible P A` satisfies full C-SCOPF feasibility
`IsCSCOPFFeasible P s`, then `eocObjective P s = optValCSCOPF P` and
`masterOptVal P A = optValCSCOPF P`. -/
theorem masterOptVal_eq_optValCSCOPF_of_feasible [Fintype V] [Fintype E] [Fintype Gen]
    [Fintype Dem] [Fintype K] [DecidableEq V] [DecidableEq E]
    {P : CSCOPFParams V E Gen Dem K} {A : ActiveCutSet E K}
    {s : CSCOPFSchedule Gen Dem K}
    (hmin : IsMinOn (eocObjective P) {s' | IsMasterFeasible P A s'} s)
    (hfeas : IsCSCOPFFeasible P s) :
    eocObjective P s = optValCSCOPF P ∧ masterOptVal P A = optValCSCOPF P := by
  have hrel := PaperLib.Optimization.sInf_eq_of_relaxation_exact
    (fun (s' : CSCOPFSchedule Gen Dem K) (hs' : s' ∈ {s' | IsCSCOPFFeasible P s'}) ↦
      IsCSCOPFFeasible.isMasterFeasible hs' A) hmin hfeas
  rw [← optValCSCOPF_def, ← masterOptVal_def] at hrel
  exact ⟨hrel.2.symm, hrel.1.symm⟩

/-- **Finite Termination and Exact Convergence of the Cutting-Plane Algorithm**: every valid
sequence of cutting-plane iterations `(A, s)` starting from `A 0 = A₀` terminates in at most
`(2 * Fintype.card K + 1) * Fintype.card E - A₀.card` iterations with a full C-SCOPF-feasible
schedule `s t` whose objective equals `optValCSCOPF P` (and `masterOptVal P (A t) = optValCSCOPF
P`, with `A (t + 1) = A t`). -/
theorem cuttingPlane_finite_termination [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    {A₀ : ActiveCutSet E K} {A : ℕ → ActiveCutSet E K} {s : ℕ → CSCOPFSchedule Gen Dem K}
    (h0 : A 0 = A₀)
    (hmin : ∀ t : ℕ, IsMinOn (eocObjective P) {s' | IsMasterFeasible P (A t) s'} (s t))
    (hstep : ∀ t : ℕ, IsValidCuttingPlaneStep P (A t) (s t) (A (t + 1))) :
    ∃ t ≤ (2 * Fintype.card K + 1) * Fintype.card E - A₀.card,
      IsCSCOPFFeasible P (s t) ∧
      eocObjective P (s t) = optValCSCOPF P ∧
      masterOptVal P (A t) = optValCSCOPF P ∧
      A (t + 1) = A t := by
  set M := (2 * Fintype.card K + 1) * Fintype.card E
  by_contra hno
  push Not at hno
  have hnot_feas : ∀ t ≤ M - A₀.card, ¬ IsCSCOPFFeasible P (s t) := by
    intro t ht hf
    have heq := masterOptVal_eq_optValCSCOPF_of_feasible (hmin t) hf
    have hfix := (hstep t).eq_of_feasible hf
    exact hno t ht hf heq.1 heq.2 hfix
  have hgrow : ∀ t ≤ M - A₀.card + 1, A₀.card + t ≤ (A t).card := by
    intro t
    induction t with
    | zero =>
        intro _
        rw [h0, Nat.add_zero]
    | succ t ih =>
        intro ht
        have ht_le : t ≤ M - A₀.card := by omega
        have hlt := ((hstep t).ssubset_and_card_lt_of_not_feasible (hnot_feas t ht_le)).2
        have ih_t := ih (by omega)
        omega
  have hbound : (A (M - A₀.card + 1)).card ≤ M := (A (M - A₀.card + 1)).card_le
  have hbase_le : A₀.card ≤ M := A₀.card_le
  have hcontra := hgrow (M - A₀.card + 1) le_rfl
  omega

/-- Existence of an infinite valid cutting-plane execution trajectory `(A, s)` from any initial
active cut set `A₀` whenever `P` is well-formed and `{s | IsCSCOPFFeasible P s}` is nonempty. -/
theorem exists_cuttingPlane_trajectory [Fintype V] [Fintype E] [Fintype Gen] [Fintype Dem]
    [Fintype K] [DecidableEq V] [DecidableEq E] {P : CSCOPFParams V E Gen Dem K}
    (hfeas : {s | IsCSCOPFFeasible P s}.Nonempty) (A₀ : ActiveCutSet E K) :
    ∃ (A : ℕ → ActiveCutSet E K) (s : ℕ → CSCOPFSchedule Gen Dem K),
      A 0 = A₀ ∧
      (∀ t : ℕ, IsMinOn (eocObjective P) {s' | IsMasterFeasible P (A t) s'} (s t)) ∧
      (∀ t : ℕ, IsValidCuttingPlaneStep P (A t) (s t) (A (t + 1))) := by
  obtain ⟨s₀, hs₀⟩ := hfeas
  have hmaster_ne : ∀ A : ActiveCutSet E K, {s | IsMasterFeasible P A s}.Nonempty :=
    fun A ↦ ⟨s₀, hs₀.isMasterFeasible A⟩
  choose s_of hs_feas hs_min _ using fun A ↦ exists_isMinOn_master (hmaster_ne A)
  let A : ℕ → ActiveCutSet E K := Nat.rec A₀ fun _ A_t ↦ cuttingPlaneNextCutSet P A_t (s_of A_t)
  refine ⟨A, fun t ↦ s_of (A t), rfl, fun t ↦ hs_min (A t), fun t ↦ ?_⟩
  exact isValidCuttingPlaneStep_cuttingPlaneNextCutSet (hs_feas (A t))

end Convergence

/-! ### 6. End-to-End Execution Witness on `fourBusRadialSeparationParams` -/

/-- **End-to-End Cutting-Plane Execution Witness under Radial System Separation**: on
`fourBusRadialSeparationParams` (`fourBusLoopRadialGrid` with radial-separating contingency `0`
outaging spur `3 : 2 → 3`), verifies:
1. `IsWellFormedParams` and radial system separation
   `¬ P.grid.IsPostRefConnected (P.outageBranch 0)`;
2. pre-iteration corrective island load-shedding activation (`IsSeparationHandled P s_opt` with
   `s_opt.shedShort 0 0 = 1`, `s_opt.shedLong 0 0 = 1`, and `shortNodalInjection P s_opt 0 3 = 0`);
3. exactness of `screenedShortFlows` (`screenedShortFlows P s_opt 0 = shortBranchFlows P s_opt 0`),
   zero residual short-term overload (`shortTermMaxOverload P s_opt 0 = 0`), and Method III /
   radial-island cut exactness (`method3CutRow P 0 m ⬝ᵥ shortNodalInjection P s_opt 0 =
   shortBranchFlows P s_opt 0 m` for every branch `m : Fin 4`);
4. global master optimality from `A₀ = ∅`, valid cutting-plane fixed-point termination
   (`IsValidCuttingPlaneStep P ∅ s_opt ∅`), and exact objective value equality
   `eocObjective P s_opt = 71 / 10`, `masterOptVal P ∅ = 71 / 10`, and `optValCSCOPF P = 71 / 10`.
-/
theorem fourBusRadialCuttingPlane_witness :
    let P := fourBusRadialSeparationParams
    let s_opt : CSCOPFSchedule (Fin 1) (Fin 1) (Fin 1) :=
      ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ -1, fun _ _ ↦ 1, fun _ _ ↦ -1, fun _ _ ↦ 1⟩
    IsWellFormedParams P ∧
      ¬ P.grid.IsPostRefConnected (P.outageBranch 0) ∧
      IsSeparationHandled P s_opt ∧
      s_opt.shedShort 0 0 = 1 ∧
      s_opt.shedLong 0 0 = 1 ∧
      shortNodalInjection P s_opt 0 3 = 0 ∧
      screenedShortFlows P s_opt 0 = shortBranchFlows P s_opt 0 ∧
      shortTermMaxOverload P s_opt 0 = 0 ∧
      (∀ m : Fin 4,
        method3CutRow P 0 m ⬝ᵥ shortNodalInjection P s_opt 0 = shortBranchFlows P s_opt 0 m) ∧
      IsMinOn (eocObjective P) {s | IsMasterFeasible P ∅ s} s_opt ∧
      IsCSCOPFFeasible P s_opt ∧
      IsValidCuttingPlaneStep P ∅ s_opt ∅ ∧
      eocObjective P s_opt = 71 / 10 ∧
      masterOptVal P ∅ = 71 / 10 ∧
      optValCSCOPF P = 71 / 10 := by
  intro P s_opt
  obtain ⟨hwf, hsep, hfeas, _⟩ := fourBusRadialSeparation_cscopf_feasible
  have hm0 : IsMasterFeasible P ∅ s_opt := hfeas.isMasterFeasible ∅
  have hsep_handled : IsSeparationHandled P s_opt := hm0.isSeparationHandled
  have hshort_inj3 : shortNodalInjection P s_opt 0 3 = 0 := by
    simp [P, s_opt, fourBusRadialSeparationParams_def, Matrix.mulVec, dotProduct]
  have hscreen : screenedShortFlows P s_opt 0 = shortBranchFlows P s_opt 0 :=
    screenedShortFlows_eq_shortBranchFlows hwf.1
      (((isMasterFeasible_iff P ∅ s_opt).mp hm0).2.2.2.2.2.1 0).1 hsep_handled
  have hoverload : shortTermMaxOverload P s_opt 0 = 0 := by
    rw [shortTermMaxOverload_eq_zero_iff, hscreen]
    exact fun m ↦ (((isCSCOPFFeasible_iff P s_opt).mp hfeas).2.1 0).2.2.2.2.2.2 m
  have hcut_exact : ∀ m : Fin 4,
      method3CutRow P 0 m ⬝ᵥ shortNodalInjection P s_opt 0 = shortBranchFlows P s_opt 0 m := by
    intro m
    rw [shortBranchFlows_apply]
    exact method3CutRow_dotProduct_eq_postBranchFlows hwf.1 0
      ((sum_nodalInjection_eq_zero_iff_isPowerBalanced _ _ _ _ _).mpr
        (((isMasterFeasible_iff P ∅ s_opt).mp hm0).2.2.2.2.2.1 0).1)
      (fun v hv ↦ hsep_handled.shortNodalInjection_eq_zero_of_not_reachable 0 hv) m
  have hobj_opt : eocObjective P s_opt = 71 / 10 := by
    simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
      stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    norm_num [P, s_opt, fourBusRadialSeparationParams_def]
  have hmin0 : IsMinOn (eocObjective P) {s | IsMasterFeasible P ∅ s} s_opt := by
    intro s hs
    change eocObjective P s_opt ≤ eocObjective P s
    rw [hobj_opt]
    change IsMasterFeasible P ∅ s at hs
    rw [isMasterFeasible_iff] at hs
    obtain ⟨hbal0, _, hdb0, _, _, hs_st, _, hl_st, _⟩ := hs
    have hbal0' : s.genBase 0 = 1 - s.shedBase 0 := by
      rw [isPowerBalanced_iff] at hbal0
      simpa [P, fourBusRadialSeparationParams_def] using hbal0
    have hcut_s : shortNodalInjection P s 0 3 = 0 :=
      (hs_st 0).2.1 3 (by
        dsimp only [P, fourBusRadialSeparationParams_def]
        rw [fourBusLoopRadialGrid_isPostRefReachable_three_iff]; decide)
    have hshed_s : s.shedBase 0 + s.shedShort 0 0 = 1 := by
      simp only [shortNodalInjection_apply, nodalInjection_apply, Matrix.mulVec, dotProduct,
        ElectricalNetwork.assignmentMatrix_apply, Pi.sub_apply, Pi.add_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, P,
        fourBusRadialSeparationParams_def] at hcut_s
      norm_num at hcut_s; linarith
    have hbals : s.genBase 0 + s.genDeltaShort 0 0 = 0 := by
      have hb := (hs_st 0).1
      rw [isPowerBalanced_iff] at hb
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.add_apply,
        P, fourBusRadialSeparationParams_def] at hb
      linarith
    have hcut_l : longNodalInjection P s 0 3 = 0 :=
      (hl_st 0).2.1 3 (by
        dsimp only [P, fourBusRadialSeparationParams_def]
        rw [fourBusLoopRadialGrid_isPostRefReachable_three_iff]; decide)
    have hshed_l : s.shedBase 0 + s.shedLong 0 0 = 1 := by
      simp only [longNodalInjection_apply, nodalInjection_apply, Matrix.mulVec, dotProduct,
        ElectricalNetwork.assignmentMatrix_apply, Pi.sub_apply, Pi.add_apply,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, P,
        fourBusRadialSeparationParams_def] at hcut_l
      norm_num at hcut_l; linarith
    have hball : s.genBase 0 + s.genDeltaLong 0 0 = 0 := by
      have hb := (hl_st 0).1
      rw [isPowerBalanced_iff] at hb
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.add_apply,
        P, fourBusRadialSeparationParams_def] at hb
      linarith
    have hds_nonneg : 0 ≤ 1 - s.shedBase 0 := by
      have hdem0 : P.demand 0 = 1 := rfl
      linarith [(hdb0 0).2, hdem0]
    have habs_s : |s.genDeltaShort 0 0| = 1 - s.shedBase 0 := by
      have hds : s.genDeltaShort 0 0 = -(1 - s.shedBase 0) := by linarith
      rw [hds, abs_neg, abs_of_nonneg hds_nonneg]
    have habs_l : |s.genDeltaLong 0 0| = 1 - s.shedBase 0 := by
      have hdl : s.genDeltaLong 0 0 = -(1 - s.shedBase 0) := by linarith
      rw [hdl, abs_neg, abs_of_nonneg hds_nonneg]
    have hsb0_nonneg : 0 ≤ s.shedBase 0 := (hdb0 0).1
    simp only [eocObjective_apply, baseCost_apply, expectedRecourseCost_apply,
      stageCorrectiveCostShort_apply, stageCorrectiveCostLong_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, P, fourBusRadialSeparationParams_def]
    rw [hbal0', habs_s, habs_l, show s.shedShort 0 0 = 1 - s.shedBase 0 by linarith,
      show s.shedLong 0 0 = 1 - s.shedBase 0 by linarith]
    linarith
  have hstep0 : IsValidCuttingPlaneStep P ∅ s_opt ∅ := by
    rw [isValidCuttingPlaneStep_iff]
    refine ⟨hm0, ?_⟩
    split_ifs with hf
    · rfl
    · exact absurd hfeas hf
  have hopt_eq := masterOptVal_eq_optValCSCOPF_of_feasible hmin0 hfeas
  exact ⟨hwf, hsep, hsep_handled, rfl, rfl, hshort_inj3, hscreen, hoverload, hcut_exact,
    hmin0, hfeas, hstep0, hobj_opt, (hopt_eq.2.trans hopt_eq.1.symm).trans hobj_opt,
    hopt_eq.1.symm.trans hobj_opt⟩

end Papers.arxiv_2407_14124
