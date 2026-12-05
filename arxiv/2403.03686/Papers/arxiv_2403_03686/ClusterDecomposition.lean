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
public import Papers.arxiv_2403_03686.Linearization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scenario Cluster Generation and Option 1 Cluster Submodel

This module formalizes the two-step scenario cluster generation scheme and the Option 1 first-stage
Scenario Cluster Decomposition (CD) $c$-submodel of the linearized Cross-dock Door Design Problem
(`LIP`), proving global first-stage feasibility of normalized cluster solutions, intra-cluster RLT1
integrality, partition-refinement monotonicity, grand-cluster exactness, the weighted cluster lower
bound $\underline{z} \le z^*$, and a concrete two-door witness.

## Main declarations

- **Two-step cluster generation**: `scenarioNodeCard`, `step1Clusters`,
  `isScenarioDisjointCover_step1Clusters`, `card_eq_of_mem_step1Clusters`,
  `exists_twoStep_cluster_partition`.
- **Cluster active doors & weights**: `CrossDockProblem.clusterStripDoors`,
  `CrossDockProblem.clusterStackDoors`, `CrossDockProblem.eligStrip_subset_clusterStripDoors`,
  `CrossDockProblem.eligStack_subset_clusterStackDoors`, `CrossDockProblem.clusterStripDoors_mono`,
  `CrossDockProblem.clusterStackDoors_mono`, `CrossDockProblem.clusterWeight`,
  `CrossDockProblem.condScenarioWeight`, `CrossDockProblem.sum_clusterWeight_eq_one`,
  `CrossDockProblem.sum_condScenarioWeight_eq_one`,
  `CrossDockProblem.clusterWeight_mul_condScenarioWeight`,
  `CrossDockProblem.sum_clusterWeight_mul_condScenarioWeight`.
- **Option 1 CD $c$-submodel & lower bound**: `CrossDockProblem.clusterFirstStageCost`,
  `CrossDockProblem.cdOption1ClusterObj`, `CrossDockProblem.cdOption1ClusterObj_eq_clusterObj`,
  `CrossDockProblem.IsCDOption1ClusterRawFeasible`, `CrossDockProblem.IsCDOption1ClusterFeasible`,
  `CrossDockProblem.cdOption1ClusterFeasibleSet`, `CrossDockProblem.maskLIPDecisionToCluster`,
  `CrossDockProblem.IsCDOption1ClusterFeasible.isFirstStageFeasible`,
  `CrossDockProblem.IsCDOption1ClusterFeasible.isSecondStageFeasible`,
  `CrossDockProblem.IsCDOption1ClusterFeasible.v_eq_mul`,
  `CrossDockProblem.IsCDOption1ClusterFeasible.v_binary`, `CrossDockProblem.cdOption1ClusterOptVal`,
  `CrossDockProblem.exists_cdOption1Cluster_optimal`, `CrossDockProblem.cdOption1LB`,
  `CrossDockProblem.cdOption1LB_refinement_le`,
  `CrossDockProblem.cdOption1LB_trivialPartition_eq_lipOptVal`,
  `CrossDockProblem.cdOption1LB_trivialPartition_eq_cddpOptVal`,
  `CrossDockProblem.cdOption1LB_le_lipOptVal`, `CrossDockProblem.cdOption1LB_le_cddpOptVal`,
  `twoDoorExample_option1_witness`, `erratum_step2_remainder_strict_lt_when_dvd`.

## Source correspondence

Corresponds to Section 4.1 and Section 4.2.1 (`\label{sec:c-submodels}`,
`\eqref{c-model}`, `\eqref{lb-cost}`, `\eqref{lb-cost-1}`, `\eqref{lb}`) of `arXiv:2403.03686v1`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1): in Section 4.1 Step 2 (line 454), strict
remainder inequality $|\Omega_{c1}^\ell| < \kappa_{c1}$ holds for non-singleton $|\Omega^{c1}| > 1$
if and only if $\kappa_{c1} \nmid |\Omega^{c1}|$ (`exists_twoStep_cluster_partition`,
`erratum_step2_remainder_strict_lt_when_dvd`). Standing domain assumptions `HasNonnegInstallCosts`
and `0 ≤ IBar, JBar` are stated explicitly on the Option 1 lower-bound theorems.
-/

@[expose] public section

namespace Papers.arxiv_2403_03686

open Optimization

/-! ### 1. Two-step scenario cluster generation -/

section ClusterGeneration
variable {Ω : Type*}

/-- Pair `(Fintype.card (M ω), Fintype.card (N ω))` of origin and destination node counts in `ω`. -/
def scenarioNodeCard (M N : Ω → Type*) [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)] (ω : Ω) : ℕ × ℕ :=
  (Fintype.card (M ω), Fintype.card (N ω))

lemma scenarioNodeCard_def (M N : Ω → Type*) [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)] (ω : Ω) :
    scenarioNodeCard M N ω = (Fintype.card (M ω), Fintype.card (N ω)) := rfl

@[simp, grind =] lemma scenarioNodeCard_apply (M N : Ω → Type*)
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)] (ω : Ω) :
    scenarioNodeCard M N ω = (Fintype.card (M ω), Fintype.card (N ω)) := rfl

section Step1AndStep2
variable [Fintype Ω]

/-- Step-1 scenario cluster $\Omega^{c1} = \{\omega \in \Omega \mid (|\mathcal{M}^\omega|,
|\mathcal{N}^\omega|) = p\}$ grouping scenarios with matching node cardinalities. -/
noncomputable def step1Clusters (M N : Ω → Type*) [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    (p : ℕ × ℕ) : Finset Ω :=
  Optimization.fiberClusters (scenarioNodeCard M N) p

lemma step1Clusters_def (M N : Ω → Type*) [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)] (p : ℕ × ℕ) :
    step1Clusters M N p = Optimization.fiberClusters (scenarioNodeCard M N) p := rfl

@[simp, grind =] lemma mem_step1Clusters_iff (M N : Ω → Type*)
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)] {p : ℕ × ℕ} {ω : Ω} :
    ω ∈ step1Clusters M N p ↔ scenarioNodeCard M N ω = p := by
  rw [step1Clusters_def, Optimization.mem_fiberClusters_iff]

/-- Step-1 clusters form a valid pairwise-disjoint scenario cover of `Ω`. -/
theorem isScenarioDisjointCover_step1Clusters (M N : Ω → Type*)
    [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)] :
    Optimization.IsScenarioDisjointCover (step1Clusters M N) := by
  rw [funext (step1Clusters_def M N)]
  exact Optimization.isScenarioDisjointCover_fiberClusters (scenarioNodeCard M N)

/-- Every scenario `ω ∈ step1Clusters M N p` has `|M ω| = p.1` and `|N ω| = p.2`. -/
theorem card_eq_of_mem_step1Clusters {M N : Ω → Type*} [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    {p : ℕ × ℕ} {ω : Ω} (h : ω ∈ step1Clusters M N p) :
    Fintype.card (M ω) = p.1 ∧ Fintype.card (N ω) = p.2 := by
  rwa [mem_step1Clusters_iff, scenarioNodeCard_apply, Prod.ext_iff] at h

/-- **Two-Step Scenario Cluster Generation Theorem**: given maximum cluster-size schedule
`κ : ℕ × ℕ → ℕ` with `1 ≤ κ p`, `Ω` admits a finite partition `clusters : Fin m → Finset Ω`
refining `step1Clusters M N` via `step1Of : Fin m → ℕ × ℕ` into nonempty clusters of size at most
`κ (step1Of c)` on which `scenarioNodeCard M N = step1Of c`, such that within each nonempty Step-1
fiber `p` all subclusters except at most one remainder subcluster `ℓ` have size `κ p`, with
`(clusters ℓ).card < κ p ↔ ¬ κ p ∣ (step1Clusters M N p).card`. -/
theorem exists_twoStep_cluster_partition (M N : Ω → Type*) [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]
    (κ : ℕ × ℕ → ℕ) (hκ : ∀ p, 1 ≤ κ p) :
    ∃ (m : ℕ) (clusters : Fin m → Finset Ω) (step1Of : Fin m → ℕ × ℕ),
      Optimization.IsScenarioDisjointCover clusters ∧
      Optimization.IsScenarioRefinement clusters (step1Clusters M N) step1Of ∧
      (∀ c : Fin m, (clusters c).Nonempty ∧ (clusters c).card ≤ κ (step1Of c)) ∧
      (∀ c : Fin m, ∀ ω ∈ clusters c, scenarioNodeCard M N ω = step1Of c) ∧
      (∀ p : ℕ × ℕ, (step1Clusters M N p).Nonempty →
        ∃ ℓ : Fin m, step1Of ℓ = p ∧
          (∀ c : Fin m, step1Of c = p → c ≠ ℓ → (clusters c).card = κ p) ∧
          ((clusters ℓ).card < κ p ↔ ¬ κ p ∣ (step1Clusters M N p).card)) := by
  classical
  let invSet : Finset (ℕ × ℕ) := Finset.univ.image (scenarioNodeCard M N)
  have hChunk := fun a : invSet ↦
    Optimization.exists_bounded_card_chunk_partition (step1Clusters M N a.1) (hκ a.1)
  let kOf : invSet → ℕ := fun a ↦ (hChunk a).choose
  let blkOf : ∀ a : invSet, Fin (kOf a) → Finset Ω := fun a ↦ (hChunk a).choose_spec.choose
  have hSpec := fun a : invSet ↦ (hChunk a).choose_spec.choose_spec
  let idxType := Σ a : invSet, Fin (kOf a)
  let m : ℕ := Fintype.card idxType
  let e : idxType ≃ Fin m := Fintype.equivFin idxType
  let clusters : Fin m → Finset Ω := fun c ↦ blkOf (e.symm c).1 (e.symm c).2
  let step1Of : Fin m → ℕ × ℕ := fun c ↦ (e.symm c).1.1
  have hRef : Optimization.IsScenarioRefinement clusters (step1Clusters M N) step1Of :=
    fun c ω hω ↦ ((hSpec (e.symm c).1).2.2.1 ω).mpr ⟨(e.symm c).2, hω⟩
  refine ⟨m, clusters, step1Of, ⟨?_, ?_⟩, hRef, fun c ↦ (hSpec (e.symm c).1).2.1 (e.symm c).2,
    fun c ω hω ↦ (mem_step1Clusters_iff M N).mp (hRef c hω), ?_⟩
  · intro c₁ c₂ hne
    rcases hp₁ : e.symm c₁ with ⟨a₁, i₁⟩; rcases hp₂ : e.symm c₂ with ⟨a₂, i₂⟩
    dsimp only [clusters]; rw [hp₁, hp₂]
    by_cases ha : a₁ = a₂
    · subst ha
      exact (hSpec a₁).1 fun hEq ↦ by subst hEq; exact hne (e.symm.injective (hp₁.trans hp₂.symm))
    · refine Finset.disjoint_left.mpr fun ω hω₁ hω₂ ↦ ha (Subtype.ext ?_)
      exact (isScenarioDisjointCover_step1Clusters M N).eq_of_mem
        (((hSpec a₁).2.2.1 ω).mpr ⟨i₁, hω₁⟩) (((hSpec a₂).2.2.1 ω).mpr ⟨i₂, hω₂⟩)
  · intro ω
    let a : invSet := ⟨scenarioNodeCard M N ω, Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩
    obtain ⟨i, hi⟩ := ((hSpec a).2.2.1 ω).mp ((mem_step1Clusters_iff M N).mpr rfl)
    exact ⟨e ⟨a, i⟩, by dsimp only [clusters]; rwa [Equiv.symm_apply_apply]⟩
  · intro p ⟨ω₀, hω₀⟩
    have hp : p ∈ invSet :=
      (mem_step1Clusters_iff M N).mp hω₀ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ ω₀)
    let a : invSet := ⟨p, hp⟩
    obtain ⟨i₀, _⟩ := ((hSpec a).2.2.1 ω₀).mp hω₀
    have hkPos : 0 < kOf a := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
    let iLast : Fin (kOf a) := ⟨kOf a - 1, Nat.sub_lt hkPos Nat.one_pos⟩
    let ℓ : Fin m := e ⟨a, iLast⟩
    refine ⟨ℓ, by dsimp only [step1Of, ℓ]; rw [Equiv.symm_apply_apply], ?_, ?_⟩
    · intro c hc hne
      rcases hpc : e.symm c with ⟨a', i'⟩
      have haEq : a' = a := Subtype.ext
        ((by dsimp only [step1Of]; rw [hpc] : step1Of c = a'.1).symm.trans hc)
      subst haEq
      have hiNe : i' ≠ iLast := fun hEq ↦ hne (by
        dsimp only [ℓ]; rw [← hEq, ← hpc, Equiv.apply_symm_apply])
      have hiLt : i'.val + 1 < kOf a := by
        have hValNe : i'.val ≠ kOf a - 1 := fun hv ↦ hiNe (Fin.ext hv)
        have hBound := i'.isLt; omega
      dsimp only [clusters]; rw [hpc]; exact (hSpec a).2.2.2.1 i' hiLt
    · dsimp only [clusters, ℓ]; rw [Equiv.symm_apply_apply]; exact (hSpec a).2.2.2.2 hkPos

end Step1AndStep2
end ClusterGeneration

/-! ### 2. Cluster active door sets and probability disintegration -/

namespace CrossDockProblem

section ClusterDoorsAndWeights
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

section StripDoors
variable [Fintype I] [∀ ω, Fintype (N ω)]

/-- Cluster-active strip door set $\mathcal{I}^c = \{i \in \mathcal{I} \mid \exists \omega \in S,
\exists m \in \mathcal{M}^\omega, i \in \mathcal{I}_m^\omega\}$. -/
noncomputable def clusterStripDoors (S : Finset Ω) : Finset I :=
  @Finset.filter I (fun i ↦ ∃ ω ∈ S, ∃ m : M ω, i ∈ P.eligStrip ω m)
    (Classical.decPred _) Finset.univ

lemma clusterStripDoors_def (S : Finset Ω) :
    P.clusterStripDoors S = @Finset.filter I (fun i ↦ ∃ ω ∈ S, ∃ m : M ω, i ∈ P.eligStrip ω m)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_clusterStripDoors_iff {S : Finset Ω} {i : I} :
    i ∈ P.clusterStripDoors S ↔ ∃ ω ∈ S, ∃ m : M ω, i ∈ P.eligStrip ω m :=
  (@Finset.mem_filter I _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

/-- Inclusion `P.eligStrip ω m ⊆ P.clusterStripDoors S` for `ω ∈ S`. -/
theorem eligStrip_subset_clusterStripDoors {S : Finset Ω} {ω : Ω} (hω : ω ∈ S) (m : M ω) :
    P.eligStrip ω m ⊆ P.clusterStripDoors S :=
  fun _ hi ↦ P.mem_clusterStripDoors_iff.mpr ⟨ω, hω, m, hi⟩

/-- Monotonicity of `P.clusterStripDoors` with respect to scenario subset inclusion. -/
theorem clusterStripDoors_mono {S₁ S₂ : Finset Ω} (hSub : S₁ ⊆ S₂) :
    P.clusterStripDoors S₁ ⊆ P.clusterStripDoors S₂ :=
  fun _ hi ↦ let ⟨ω, hω, m, hm⟩ := P.mem_clusterStripDoors_iff.mp hi
    P.mem_clusterStripDoors_iff.mpr ⟨ω, hSub hω, m, hm⟩

/-- The active strip door set of the empty scenario cluster is empty. -/
@[simp, grind =] theorem clusterStripDoors_empty : P.clusterStripDoors ∅ = ∅ := by ext i; simp

end StripDoors

section StackDoors
variable [Fintype J] [∀ ω, Fintype (M ω)]

/-- Cluster-active stack door set $\mathcal{J}^c = \{j \in \mathcal{J} \mid \exists \omega \in S,
\exists n \in \mathcal{N}^\omega, j \in \mathcal{J}_n^\omega\}$. -/
noncomputable def clusterStackDoors (S : Finset Ω) : Finset J :=
  @Finset.filter J (fun j ↦ ∃ ω ∈ S, ∃ n : N ω, j ∈ P.eligStack ω n)
    (Classical.decPred _) Finset.univ

lemma clusterStackDoors_def (S : Finset Ω) :
    P.clusterStackDoors S = @Finset.filter J (fun j ↦ ∃ ω ∈ S, ∃ n : N ω, j ∈ P.eligStack ω n)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] lemma mem_clusterStackDoors_iff {S : Finset Ω} {j : J} :
    j ∈ P.clusterStackDoors S ↔ ∃ ω ∈ S, ∃ n : N ω, j ∈ P.eligStack ω n :=
  (@Finset.mem_filter J _ (Classical.decPred _) Finset.univ j).trans
    (and_iff_right (Finset.mem_univ j))

/-- Inclusion `P.eligStack ω n ⊆ P.clusterStackDoors S` for `ω ∈ S`. -/
theorem eligStack_subset_clusterStackDoors {S : Finset Ω} {ω : Ω} (hω : ω ∈ S) (n : N ω) :
    P.eligStack ω n ⊆ P.clusterStackDoors S :=
  fun _ hj ↦ P.mem_clusterStackDoors_iff.mpr ⟨ω, hω, n, hj⟩

/-- Monotonicity of `P.clusterStackDoors` with respect to scenario subset inclusion. -/
theorem clusterStackDoors_mono {S₁ S₂ : Finset Ω} (hSub : S₁ ⊆ S₂) :
    P.clusterStackDoors S₁ ⊆ P.clusterStackDoors S₂ :=
  fun _ hj ↦ let ⟨ω, hω, n, hn⟩ := P.mem_clusterStackDoors_iff.mp hj
    P.mem_clusterStackDoors_iff.mpr ⟨ω, hSub hω, n, hn⟩

/-- The active stack door set of the empty scenario cluster is empty. -/
@[simp, grind =] theorem clusterStackDoors_empty : P.clusterStackDoors ∅ = ∅ := by ext j; simp

end StackDoors

/-- Scenario cluster likelihood weight $w^c = \sum_{\omega \in \Omega^c} w^\omega$. -/
def clusterWeight {C : Type*} (clusters : C → Finset Ω) (c : C) : ℝ :=
  Optimization.clusterWeight P.w clusters c

lemma clusterWeight_def {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.clusterWeight clusters c = Optimization.clusterWeight P.w clusters c := rfl

@[simp, grind =] lemma clusterWeight_apply {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.clusterWeight clusters c = ∑ ω ∈ clusters c, P.w ω :=
  Optimization.clusterWeight_apply P.w clusters c

/-- Conditional scenario likelihood weight $w'^\omega = w^\omega / w^c$ within cluster `c`. -/
noncomputable def condScenarioWeight {C : Type*} (clusters : C → Finset Ω) (c : C) (ω : Ω) : ℝ :=
  Optimization.condScenarioWeight P.w clusters c ω

lemma condScenarioWeight_def {C : Type*} (clusters : C → Finset Ω) (c : C) (ω : Ω) :
    P.condScenarioWeight clusters c ω = Optimization.condScenarioWeight P.w clusters c ω := rfl

@[simp, grind =] lemma condScenarioWeight_apply {C : Type*} (clusters : C → Finset Ω) (c : C)
    (ω : Ω) : P.condScenarioWeight clusters c ω = P.w ω / P.clusterWeight clusters c :=
  Optimization.condScenarioWeight_apply P.w clusters c ω

/-- Conditional scenario weights sum to $1$ over any positive-weight cluster `c`. -/
theorem sum_condScenarioWeight_eq_one {C : Type*} {clusters : C → Finset Ω} {c : C}
    (hc : 0 < P.clusterWeight clusters c) :
    ∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω = 1 := by
  simp_rw [condScenarioWeight_def]; rw [clusterWeight_def] at hc
  exact Optimization.sum_condScenarioWeight_eq_one hc

section FiniteWeights
variable [Fintype Ω]

/-- Equivalence between `P.HasScenarioWeights` and `Optimization.IsProbWeights P.w`. -/
theorem hasScenarioWeights_iff_isProbWeights :
    P.HasScenarioWeights ↔ Optimization.IsProbWeights P.w := by
  rw [hasScenarioWeights_iff, Optimization.isProbWeights_iff]

/-- Cluster weights sum to $1$ across any finite scenario disjoint cover. -/
theorem sum_clusterWeight_eq_one {C : Type*} [Fintype C] {clusters : C → Finset Ω}
    (hw : P.HasScenarioWeights) (hPart : Optimization.IsScenarioDisjointCover clusters) :
    ∑ c : C, P.clusterWeight clusters c = 1 := by
  simp_rw [clusterWeight_def]
  exact Optimization.sum_clusterWeight_eq_one
    (P.hasScenarioWeights_iff_isProbWeights.mp hw) hPart

/-- Unconditional probability disintegration $w^c w'^\omega = w^\omega$ for `ω ∈ clusters c`. -/
theorem clusterWeight_mul_condScenarioWeight {C : Type*} {clusters : C → Finset Ω} {c : C}
    (hw : P.HasScenarioWeights) {ω : Ω} (hω : ω ∈ clusters c) :
    P.clusterWeight clusters c * P.condScenarioWeight clusters c ω = P.w ω := by
  rw [clusterWeight_def, condScenarioWeight_def]
  exact Optimization.clusterWeight_mul_condScenarioWeight
    (fun ω' _ ↦ (P.hasScenarioWeights_iff_isProbWeights.mp hw).nonneg ω') hω

/-- Two-level expectation tower identity across any scenario disjoint cover under valid weights. -/
theorem sum_clusterWeight_mul_condScenarioWeight {C : Type*} [Fintype C]
    {clusters : C → Finset Ω} (hw : P.HasScenarioWeights)
    (hPart : Optimization.IsScenarioDisjointCover clusters) (g : Ω → ℝ) :
    ∑ c : C, P.clusterWeight clusters c *
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * g ω) =
      ∑ ω : Ω, P.w ω * g ω := by
  simp_rw [clusterWeight_def, condScenarioWeight_def]
  exact Optimization.sum_clusterWeight_mul_condScenarioWeight
    (P.hasScenarioWeights_iff_isProbWeights.mp hw).nonneg hPart g

end FiniteWeights
end ClusterDoorsAndWeights

/-! ### 3. Option 1 first-stage CD $c$-submodel and lower bound -/

section Option1Masking
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Canonical cluster masking map zeroing $\alpha$ outside `P.clusterStripDoors S`, $\beta$ outside
`P.clusterStackDoors S`, and second-stage and RLT1 variables outside `S`. -/
noncomputable def maskLIPDecisionToCluster (S : Finset Ω)
    (d : LIPDecision I J Ω KStrip KStack M N) : LIPDecision I J Ω KStrip KStack M N where
  base :=
    { firstStage :=
        { α := fun i k ↦ @ite ℝ (i ∈ P.clusterStripDoors S) (Classical.propDecidable _)
            (d.base.firstStage.α i k) 0
          β := fun j k ↦ @ite ℝ (j ∈ P.clusterStackDoors S) (Classical.propDecidable _)
            (d.base.firstStage.β j k) 0 }
      secondStage := fun ω ↦ @ite _ (ω ∈ S) (Classical.propDecidable _) (d.base.secondStage ω)
        { α0 := 0, β0 := 0, x := fun _ _ ↦ 0, y := fun _ _ ↦ 0 } }
  v := fun ω m i n j ↦ @ite ℝ (ω ∈ S) (Classical.propDecidable _) (d.v ω m i n j) 0

lemma maskLIPDecisionToCluster_def (S : Finset Ω) (d : LIPDecision I J Ω KStrip KStack M N) :
    P.maskLIPDecisionToCluster S d =
      { base :=
          { firstStage :=
              { α := fun i k ↦ @ite ℝ (i ∈ P.clusterStripDoors S) (Classical.propDecidable _)
                  (d.base.firstStage.α i k) 0
                β := fun j k ↦ @ite ℝ (j ∈ P.clusterStackDoors S) (Classical.propDecidable _)
                  (d.base.firstStage.β j k) 0 }
            secondStage := fun ω ↦ @ite _ (ω ∈ S) (Classical.propDecidable _) (d.base.secondStage ω)
              { α0 := 0, β0 := 0, x := fun _ _ ↦ 0, y := fun _ _ ↦ 0 } }
        v := fun ω m i n j ↦ @ite ℝ (ω ∈ S) (Classical.propDecidable _) (d.v ω m i n j) 0 } := rfl

@[simp, grind =] lemma maskLIPDecisionToCluster_α (S : Finset Ω)
    (d : LIPDecision I J Ω KStrip KStack M N) (i : I) (k : KStrip i) :
    (P.maskLIPDecisionToCluster S d).base.firstStage.α i k =
      @ite ℝ (i ∈ P.clusterStripDoors S) (Classical.propDecidable _)
        (d.base.firstStage.α i k) 0 := rfl

@[simp, grind =] lemma maskLIPDecisionToCluster_β (S : Finset Ω)
    (d : LIPDecision I J Ω KStrip KStack M N) (j : J) (k : KStack j) :
    (P.maskLIPDecisionToCluster S d).base.firstStage.β j k =
      @ite ℝ (j ∈ P.clusterStackDoors S) (Classical.propDecidable _)
        (d.base.firstStage.β j k) 0 := rfl

@[simp, grind =] lemma maskLIPDecisionToCluster_secondStage (S : Finset Ω)
    (d : LIPDecision I J Ω KStrip KStack M N) (ω : Ω) :
    (P.maskLIPDecisionToCluster S d).base.secondStage ω =
      @ite _ (ω ∈ S) (Classical.propDecidable _) (d.base.secondStage ω)
        { α0 := 0, β0 := 0, x := fun _ _ ↦ 0, y := fun _ _ ↦ 0 } := rfl

@[simp, grind =] lemma maskLIPDecisionToCluster_v (S : Finset Ω)
    (d : LIPDecision I J Ω KStrip KStack M N) (ω : Ω) (m : M ω) (i : Option I) (n : N ω)
    (j : Option J) : (P.maskLIPDecisionToCluster S d).v ω m i n j =
      @ite ℝ (ω ∈ S) (Classical.propDecidable _) (d.v ω m i n j) 0 := rfl

end Option1Masking

section Option1Submodel
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Cluster-restricted first-stage door installation cost over active doors of `S`. -/
noncomputable def clusterFirstStageCost (S : Finset Ω)
    (fs : FirstStageDesign I J KStrip KStack) : ℝ :=
  (∑ i ∈ P.clusterStripDoors S, ∑ k, P.FStrip i k * fs.α i k) +
    (∑ j ∈ P.clusterStackDoors S, ∑ k, P.FStack j k * fs.β j k)

lemma clusterFirstStageCost_def (S : Finset Ω) (fs : FirstStageDesign I J KStrip KStack) :
    P.clusterFirstStageCost S fs = (∑ i ∈ P.clusterStripDoors S, ∑ k, P.FStrip i k * fs.α i k) +
      (∑ j ∈ P.clusterStackDoors S, ∑ k, P.FStack j k * fs.β j k) := rfl

@[simp, grind =] lemma clusterFirstStageCost_apply (S : Finset Ω)
    (fs : FirstStageDesign I J KStrip KStack) :
    P.clusterFirstStageCost S fs = (∑ i ∈ P.clusterStripDoors S, ∑ k, P.FStrip i k * fs.α i k) +
      (∑ j ∈ P.clusterStackDoors S, ∑ k, P.FStack j k * fs.β j k) := rfl

/-- Objective function of the Option 1 first-stage CD $c$-submodel, combining cluster-active door
installation cost, intra-cluster expected outsourcing penalty, and intra-cluster handling cost. -/
noncomputable def cdOption1ClusterObj {C : Type*} (clusters : C → Finset Ω) (c : C)
    (d : LIPDecision I J Ω KStrip KStack M N) : ℝ :=
  P.clusterFirstStageCost (clusters c) d.base.firstStage +
    (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
      P.scenarioOutsourceCost (d.base.secondStage ω)) +
    (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * P.scenarioLinearCost ω (d.v ω))

lemma cdOption1ClusterObj_def {C : Type*} (clusters : C → Finset Ω) (c : C)
    (d : LIPDecision I J Ω KStrip KStack M N) :
    P.cdOption1ClusterObj clusters c d = P.clusterFirstStageCost (clusters c) d.base.firstStage +
      (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
        P.scenarioOutsourceCost (d.base.secondStage ω)) +
      (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * P.scenarioLinearCost ω (d.v ω)) := rfl

@[simp, grind =] lemma cdOption1ClusterObj_apply {C : Type*} (clusters : C → Finset Ω) (c : C)
    (d : LIPDecision I J Ω KStrip KStack M N) :
    P.cdOption1ClusterObj clusters c d = P.clusterFirstStageCost (clusters c) d.base.firstStage +
      (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
        P.scenarioOutsourceCost (d.base.secondStage ω)) +
      (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * P.scenarioLinearCost ω (d.v ω)) := rfl

/-- Bridge expressing `P.cdOption1ClusterObj` via `Optimization.clusterObj` with cluster-active
first-stage cost `P.clusterFirstStageCost (clusters c)` and `P.scenarioLIPRecourseCost`. -/
theorem cdOption1ClusterObj_eq_clusterObj {C : Type*} (clusters : C → Finset Ω) (c : C)
    (d : LIPDecision I J Ω KStrip KStack M N) :
    P.cdOption1ClusterObj clusters c d =
      Optimization.clusterObj P.w clusters c (P.clusterFirstStageCost (clusters c))
        (fun ω p ↦ P.scenarioLIPRecourseCost ω p.1 p.2)
        d.base.firstStage (fun ω ↦ (d.base.secondStage ω, d.v ω)) := by
  simp only [cdOption1ClusterObj_apply, Optimization.clusterObj_apply, condScenarioWeight_def,
    scenarioLIPRecourseCost_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Raw constraint system of the Option 1 first-stage CD $c$-submodel on `S`. -/
def IsCDOption1ClusterRawFeasible (S : Finset Ω) (d : LIPDecision I J Ω KStrip KStack M N) : Prop :=
  (∀ i ∈ P.clusterStripDoors S, ∑ k, d.base.firstStage.α i k ≤ 1) ∧
  (∑ i ∈ P.clusterStripDoors S, ∑ k, d.base.firstStage.α i k ≤ P.IBar) ∧
  (∀ i ∈ P.clusterStripDoors S, ∀ k, IsBinary (d.base.firstStage.α i k)) ∧
  (∀ j ∈ P.clusterStackDoors S, ∑ k, d.base.firstStage.β j k ≤ 1) ∧
  (∑ j ∈ P.clusterStackDoors S, ∑ k, d.base.firstStage.β j k ≤ P.JBar) ∧
  (∀ j ∈ P.clusterStackDoors S, ∀ k, IsBinary (d.base.firstStage.β j k)) ∧ ∀ ω ∈ S,
    (∀ i ∈ P.clusterStripDoors S, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
        (Classical.decPred _) Finset.univ, P.inVolume ω m * (d.base.secondStage ω).x m (some i) ≤
        (1 - P.DStrip ω i) * ∑ k, P.S i k * d.base.firstStage.α i k) ∧
    (∀ m, (d.base.secondStage ω).x m none ≤ (d.base.secondStage ω).α0 ∧
      ∑ i ∈ P.eligStripAug ω m, (d.base.secondStage ω).x m i = 1) ∧
    ((∀ m, ∀ i ∈ P.eligStripAug ω m, IsBinary ((d.base.secondStage ω).x m i)) ∧
      ∀ m, ∀ i ∉ P.eligStripAug ω m, (d.base.secondStage ω).x m i = 0) ∧
    (∀ j ∈ P.clusterStackDoors S, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
        (Classical.decPred _) Finset.univ, P.outVolume ω n * (d.base.secondStage ω).y n (some j) ≤
        (1 - P.DStack ω j) * ∑ k, P.R j k * d.base.firstStage.β j k) ∧
    (∀ n, (d.base.secondStage ω).y n none ≤ (d.base.secondStage ω).β0 ∧
      ∑ j ∈ P.eligStackAug ω n, (d.base.secondStage ω).y n j = 1) ∧
    ((∀ n, ∀ j ∈ P.eligStackAug ω n, IsBinary ((d.base.secondStage ω).y n j)) ∧
      ∀ n, ∀ j ∉ P.eligStackAug ω n, (d.base.secondStage ω).y n j = 0) ∧
    (IsBinary (d.base.secondStage ω).α0 ∧ IsBinary (d.base.secondStage ω).β0) ∧
    P.IsScenarioRLTFeasible ω (d.base.secondStage ω) (d.v ω)

lemma isCDOption1ClusterRawFeasible_def (S : Finset Ω) (d : LIPDecision I J Ω KStrip KStack M N) :
    P.IsCDOption1ClusterRawFeasible S d =
      ((∀ i ∈ P.clusterStripDoors S, ∑ k, d.base.firstStage.α i k ≤ 1) ∧
      (∑ i ∈ P.clusterStripDoors S, ∑ k, d.base.firstStage.α i k ≤ P.IBar) ∧
      (∀ i ∈ P.clusterStripDoors S, ∀ k, IsBinary (d.base.firstStage.α i k)) ∧
      (∀ j ∈ P.clusterStackDoors S, ∑ k, d.base.firstStage.β j k ≤ 1) ∧
      (∑ j ∈ P.clusterStackDoors S, ∑ k, d.base.firstStage.β j k ≤ P.JBar) ∧
      (∀ j ∈ P.clusterStackDoors S, ∀ k, IsBinary (d.base.firstStage.β j k)) ∧ ∀ ω ∈ S,
        (∀ i ∈ P.clusterStripDoors S, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
            (Classical.decPred _) Finset.univ, P.inVolume ω m * (d.base.secondStage ω).x m (some i)
            ≤ (1 - P.DStrip ω i) * ∑ k, P.S i k * d.base.firstStage.α i k) ∧
        (∀ m, (d.base.secondStage ω).x m none ≤ (d.base.secondStage ω).α0 ∧
          ∑ i ∈ P.eligStripAug ω m, (d.base.secondStage ω).x m i = 1) ∧
        ((∀ m, ∀ i ∈ P.eligStripAug ω m, IsBinary ((d.base.secondStage ω).x m i)) ∧
          ∀ m, ∀ i ∉ P.eligStripAug ω m, (d.base.secondStage ω).x m i = 0) ∧
        (∀ j ∈ P.clusterStackDoors S, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
            (Classical.decPred _) Finset.univ, P.outVolume ω n * (d.base.secondStage ω).y n (some j)
            ≤ (1 - P.DStack ω j) * ∑ k, P.R j k * d.base.firstStage.β j k) ∧
        (∀ n, (d.base.secondStage ω).y n none ≤ (d.base.secondStage ω).β0 ∧
          ∑ j ∈ P.eligStackAug ω n, (d.base.secondStage ω).y n j = 1) ∧
        ((∀ n, ∀ j ∈ P.eligStackAug ω n, IsBinary ((d.base.secondStage ω).y n j)) ∧
          ∀ n, ∀ j ∉ P.eligStackAug ω n, (d.base.secondStage ω).y n j = 0) ∧
        (IsBinary (d.base.secondStage ω).α0 ∧ IsBinary (d.base.secondStage ω).β0) ∧
        P.IsScenarioRLTFeasible ω (d.base.secondStage ω) (d.v ω)) := rfl

@[simp, grind =] lemma isCDOption1ClusterRawFeasible_iff {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} : P.IsCDOption1ClusterRawFeasible S d ↔
      (∀ i ∈ P.clusterStripDoors S, ∑ k, d.base.firstStage.α i k ≤ 1) ∧
      (∑ i ∈ P.clusterStripDoors S, ∑ k, d.base.firstStage.α i k ≤ P.IBar) ∧
      (∀ i ∈ P.clusterStripDoors S, ∀ k, IsBinary (d.base.firstStage.α i k)) ∧
      (∀ j ∈ P.clusterStackDoors S, ∑ k, d.base.firstStage.β j k ≤ 1) ∧
      (∑ j ∈ P.clusterStackDoors S, ∑ k, d.base.firstStage.β j k ≤ P.JBar) ∧
      (∀ j ∈ P.clusterStackDoors S, ∀ k, IsBinary (d.base.firstStage.β j k)) ∧ ∀ ω ∈ S,
        (∀ i ∈ P.clusterStripDoors S, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
            (Classical.decPred _) Finset.univ, P.inVolume ω m * (d.base.secondStage ω).x m (some i)
            ≤ (1 - P.DStrip ω i) * ∑ k, P.S i k * d.base.firstStage.α i k) ∧
        (∀ m, (d.base.secondStage ω).x m none ≤ (d.base.secondStage ω).α0 ∧
          ∑ i ∈ P.eligStripAug ω m, (d.base.secondStage ω).x m i = 1) ∧
        ((∀ m, ∀ i ∈ P.eligStripAug ω m, IsBinary ((d.base.secondStage ω).x m i)) ∧
          ∀ m, ∀ i ∉ P.eligStripAug ω m, (d.base.secondStage ω).x m i = 0) ∧
        (∀ j ∈ P.clusterStackDoors S, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
            (Classical.decPred _) Finset.univ, P.outVolume ω n * (d.base.secondStage ω).y n (some j)
            ≤ (1 - P.DStack ω j) * ∑ k, P.R j k * d.base.firstStage.β j k) ∧
        (∀ n, (d.base.secondStage ω).y n none ≤ (d.base.secondStage ω).β0 ∧
          ∑ j ∈ P.eligStackAug ω n, (d.base.secondStage ω).y n j = 1) ∧
        ((∀ n, ∀ j ∈ P.eligStackAug ω n, IsBinary ((d.base.secondStage ω).y n j)) ∧
          ∀ n, ∀ j ∉ P.eligStackAug ω n, (d.base.secondStage ω).y n j = 0) ∧
        (IsBinary (d.base.secondStage ω).α0 ∧ IsBinary (d.base.secondStage ω).β0) ∧
        P.IsScenarioRLTFeasible ω (d.base.secondStage ω) (d.v ω) := Iff.rfl

/-- Normalized feasibility of `d` for the Option 1 first-stage CD $c$-submodel on `S`. -/
def IsCDOption1ClusterFeasible (S : Finset Ω) (d : LIPDecision I J Ω KStrip KStack M N) : Prop :=
  P.IsCDOption1ClusterRawFeasible S d ∧
  (∀ i ∉ P.clusterStripDoors S, ∀ k, d.base.firstStage.α i k = 0) ∧
  (∀ j ∉ P.clusterStackDoors S, ∀ k, d.base.firstStage.β j k = 0) ∧
  ∀ ω ∉ S, (d.base.secondStage ω).α0 = 0 ∧ (d.base.secondStage ω).β0 = 0 ∧
    (∀ m i, (d.base.secondStage ω).x m i = 0) ∧ (∀ n j, (d.base.secondStage ω).y n j = 0) ∧
    ∀ m i n j, d.v ω m i n j = 0

lemma isCDOption1ClusterFeasible_def (S : Finset Ω) (d : LIPDecision I J Ω KStrip KStack M N) :
    P.IsCDOption1ClusterFeasible S d = (P.IsCDOption1ClusterRawFeasible S d ∧
      (∀ i ∉ P.clusterStripDoors S, ∀ k, d.base.firstStage.α i k = 0) ∧
      (∀ j ∉ P.clusterStackDoors S, ∀ k, d.base.firstStage.β j k = 0) ∧
      ∀ ω ∉ S, (d.base.secondStage ω).α0 = 0 ∧ (d.base.secondStage ω).β0 = 0 ∧
        (∀ m i, (d.base.secondStage ω).x m i = 0) ∧ (∀ n j, (d.base.secondStage ω).y n j = 0) ∧
        ∀ m i n j, d.v ω m i n j = 0) := rfl

@[simp, grind =] lemma isCDOption1ClusterFeasible_iff {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} : P.IsCDOption1ClusterFeasible S d ↔
      P.IsCDOption1ClusterRawFeasible S d ∧
      (∀ i ∉ P.clusterStripDoors S, ∀ k, d.base.firstStage.α i k = 0) ∧
      (∀ j ∉ P.clusterStackDoors S, ∀ k, d.base.firstStage.β j k = 0) ∧
      ∀ ω ∉ S, (d.base.secondStage ω).α0 = 0 ∧ (d.base.secondStage ω).β0 = 0 ∧
        (∀ m i, (d.base.secondStage ω).x m i = 0) ∧ (∀ n j, (d.base.secondStage ω).y n j = 0) ∧
        ∀ m i n j, d.v ω m i n j = 0 := Iff.rfl

/-- Normalized feasible set of the Option 1 first-stage CD $c$-submodel on scenario subset `S`. -/
def cdOption1ClusterFeasibleSet (S : Finset Ω) : Set (LIPDecision I J Ω KStrip KStack M N) :=
  {d | P.IsCDOption1ClusterFeasible S d}

lemma cdOption1ClusterFeasibleSet_def (S : Finset Ω) :
    P.cdOption1ClusterFeasibleSet S = {d | P.IsCDOption1ClusterFeasible S d} := rfl

@[simp, grind =] lemma mem_cdOption1ClusterFeasibleSet_iff {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} :
    d ∈ P.cdOption1ClusterFeasibleSet S ↔ P.IsCDOption1ClusterFeasible S d := Iff.rfl

section SubmodelProperties
variable {P}

/-- `P.maskLIPDecisionToCluster (clusters c)` preserves `P.cdOption1ClusterObj clusters c`. -/
theorem cdOption1ClusterObj_maskLIPDecisionToCluster {C : Type*}
    (clusters : C → Finset Ω) (c : C) (d : LIPDecision I J Ω KStrip KStack M N) :
    P.cdOption1ClusterObj clusters c (P.maskLIPDecisionToCluster (clusters c) d) =
      P.cdOption1ClusterObj clusters c d := by
  simp only [cdOption1ClusterObj_apply, clusterFirstStageCost_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hi])
      (Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hj]))
    (Finset.sum_congr rfl fun ω hω ↦ by simp [hω]))
    (Finset.sum_congr rfl fun ω hω ↦ ?_)
  have hvEq : (P.maskLIPDecisionToCluster (clusters c) d).v ω = d.v ω := by ext; simp [hω]
  rw [hvEq]

/-- Every normalized Option 1 cluster-feasible decision satisfies the raw submodel constraints. -/
theorem IsCDOption1ClusterFeasible.rawFeasible {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterFeasible S d) :
    P.IsCDOption1ClusterRawFeasible S d := h.1

/-- `P.maskLIPDecisionToCluster S` maps raw Option 1 cluster feasibility into normalized Option 1
cluster feasibility. -/
theorem IsCDOption1ClusterRawFeasible.mask_isCDOption1ClusterFeasible {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterRawFeasible S d) :
    P.IsCDOption1ClusterFeasible S (P.maskLIPDecisionToCluster S d) := by
  rcases h with ⟨hSClq, hSCov, hSBin, hKClq, hKCov, hKBin, hScen⟩
  refine ⟨⟨fun i hi ↦ by simpa [hi] using hSClq i hi,
    (Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hi]).trans_le hSCov,
    fun i hi k ↦ by simpa [hi] using hSBin i hi k, fun j hj ↦ by simpa [hj] using hKClq j hj,
    (Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hj]).trans_le hKCov,
    fun j hj k ↦ by simpa [hj] using hKBin j hj k, fun ω hω ↦ ?_⟩,
    fun i hi k ↦ by simp [hi], fun j hj k ↦ by simp [hj], fun ω hω ↦ by simp [hω]⟩
  rcases hScen ω hω with ⟨hCapS, hxAsg, hxDom, hCapK, hyAsg, hyDom, hBin0, hRLT⟩
  have hvEq : (P.maskLIPDecisionToCluster S d).v ω = d.v ω := by ext; simp [hω]
  simp only [maskLIPDecisionToCluster_secondStage, hω, ↓reduceIte, hvEq]
  exact ⟨fun i hi ↦ by simpa [hi] using hCapS i hi, hxAsg, hxDom,
    fun j hj ↦ by simpa [hj] using hCapK j hj, hyAsg, hyDom, hBin0, hRLT⟩

/-- Every normalized Option 1 cluster-feasible decision `d` satisfies global first-stage
feasibility `P.IsFirstStageFeasible d.base.firstStage`. -/
theorem IsCDOption1ClusterFeasible.isFirstStageFeasible {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterFeasible S d) :
    P.IsFirstStageFeasible d.base.firstStage := by
  rcases h with ⟨⟨hSClq, hSCov, hSBin, hKClq, hKCov, hKBin, _⟩, hαOut, hβOut, _⟩
  rw [isFirstStageFeasible_iff]
  refine ⟨fun i ↦ ?_, (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      Finset.sum_eq_zero fun k _ ↦ hαOut i hi k).symm.trans_le hSCov, fun i k ↦ ?_,
    fun j ↦ ?_, (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
      Finset.sum_eq_zero fun k _ ↦ hβOut j hj k).symm.trans_le hKCov, fun j k ↦ ?_⟩
  · by_cases hi : i ∈ P.clusterStripDoors S <;> [exact hSClq i hi; simp [hαOut i hi]]
  · by_cases hi : i ∈ P.clusterStripDoors S <;>
      [exact hSBin i hi k; (rw [hαOut i hi k]; exact isBinary_zero)]
  · by_cases hj : j ∈ P.clusterStackDoors S <;> [exact hKClq j hj; simp [hβOut j hj]]
  · by_cases hj : j ∈ P.clusterStackDoors S <;>
      [exact hKBin j hj k; (rw [hβOut j hj k]; exact isBinary_zero)]

/-- For every scenario `ω ∈ S`, a normalized Option 1 cluster-feasible decision `d` satisfies
global second-stage feasibility `P.IsSecondStageFeasible d.base.firstStage ω (d.base.secondStage ω)`
across all candidate doors `I` and `J`. -/
theorem IsCDOption1ClusterFeasible.isSecondStageFeasible {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterFeasible S d)
    {ω : Ω} (hω : ω ∈ S) :
    P.IsSecondStageFeasible d.base.firstStage ω (d.base.secondStage ω) := by
  rcases h with ⟨⟨_, _, _, _, _, _, hScen⟩, hαOut, hβOut, _⟩
  rcases hScen ω hω with ⟨hCapS, hxAsg, hxDom, hCapK, hyAsg, hyDom, hBin0, _⟩
  rw [isSecondStageFeasible_iff]
  refine ⟨fun i ↦ ?_, hxAsg, hxDom, fun j ↦ ?_, hyAsg, hyDom, hBin0⟩
  · by_cases hi : i ∈ P.clusterStripDoors S
    · exact hCapS i hi
    · have hLhs : (∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
          (Classical.decPred _) Finset.univ,
          P.inVolume ω m * (d.base.secondStage ω).x m (some i)) = 0 :=
        Finset.sum_eq_zero fun m hm ↦ (hi (P.eligStrip_subset_clusterStripDoors hω m
          ((@Finset.mem_filter (M ω) _ (Classical.decPred _) Finset.univ m).mp hm).2)).elim
      rw [hLhs]; simp [hαOut i hi]
  · by_cases hj : j ∈ P.clusterStackDoors S
    · exact hCapK j hj
    · have hLhs : (∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
          (Classical.decPred _) Finset.univ,
          P.outVolume ω n * (d.base.secondStage ω).y n (some j)) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ (hj (P.eligStack_subset_clusterStackDoors hω n
          ((@Finset.mem_filter (N ω) _ (Classical.decPred _) Finset.univ n).mp hn).2)).elim
      rw [hLhs]; simp [hβOut j hj]

/-- Exact RLT1 bilinear identity $v_{minj}^\omega = x_{mi}^\omega y_{nj}^\omega$ for any normalized
Option 1 cluster-feasible decision `d`. -/
theorem IsCDOption1ClusterFeasible.v_eq_mul {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterFeasible S d)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    d.v ω m i n j = (d.base.secondStage ω).x m i * (d.base.secondStage ω).y n j := by
  by_cases hω : ω ∈ S
  · exact ((h.1.2.2.2.2.2.2 ω hω).2.2.2.2.2.2.2).v_eq_mul (h.isSecondStageFeasible hω) m i n j
  · rcases h.2.2.2 ω hω with ⟨_, _, hx0, hy0, hv0⟩
    rw [hv0 m i n j, hx0 m i, hy0 n j, zero_mul]

/-- Automatic binary integrality $v_{minj}^\omega \in \{0, 1\}$ for every coordinate of a
normalized Option 1 cluster-feasible decision `d`. -/
theorem IsCDOption1ClusterFeasible.v_binary {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterFeasible S d)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) : IsBinary (d.v ω m i n j) := by
  by_cases hω : ω ∈ S
  · exact ((h.1.2.2.2.2.2.2 ω hω).2.2.2.2.2.2.2).v_binary (h.isSecondStageFeasible hω) m i n j
  · rw [(h.2.2.2 ω hω).2.2.2.2 m i n j]; exact isBinary_zero

private theorem isCDOption1ClusterRawFeasible_of_firstStage_and_scenarios {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (hFs : P.IsFirstStageFeasible d.base.firstStage)
    (hSs : ∀ ω ∈ S, P.IsSecondStageFeasible d.base.firstStage ω (d.base.secondStage ω))
    (hRLT : ∀ ω ∈ S, P.IsScenarioRLTFeasible ω (d.base.secondStage ω) (d.v ω)) :
    P.IsCDOption1ClusterRawFeasible S d := by
  refine ⟨fun i _ ↦ hFs.strip_clique i,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
      Finset.sum_nonneg fun k _ ↦ (hFs.strip_binary i k).nonneg).trans hFs.strip_cover,
    fun i _ k ↦ hFs.strip_binary i k, fun j _ ↦ hFs.stack_clique j,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
      Finset.sum_nonneg fun k _ ↦ (hFs.stack_binary j k).nonneg).trans hFs.stack_cover,
    fun j _ k ↦ hFs.stack_binary j k, fun ω hω ↦ ?_⟩
  have hSω := hSs ω hω
  exact ⟨fun i _ ↦ hSω.strip_cap i, fun m ↦ ⟨hSω.x_outsource_le m, hSω.x_sum_elig m⟩,
    ⟨fun m _ hi ↦ hSω.x_binary_elig m hi, fun m _ hi ↦ hSω.x_zero_not_elig m hi⟩,
    fun j _ ↦ hSω.stack_cap j, fun n ↦ ⟨hSω.y_outsource_le n, hSω.y_sum_elig n⟩,
    ⟨fun n _ hj ↦ hSω.y_binary_elig n hj, fun n _ hj ↦ hSω.y_zero_not_elig n hj⟩,
    ⟨hSω.α0_binary, hSω.β0_binary⟩, hRLT ω hω⟩

/-- Masking any globally `LIP`-feasible decision `d` to `S` yields a normalized Option 1
cluster-feasible decision. -/
theorem IsLIPFeasible.mask_isCDOption1ClusterFeasible
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsLIPFeasible d) (S : Finset Ω) :
    P.IsCDOption1ClusterFeasible S (P.maskLIPDecisionToCluster S d) :=
  (isCDOption1ClusterRawFeasible_of_firstStage_and_scenarios h.cddp_feasible.firstStage_feasible
    (fun ω _ ↦ h.cddp_feasible.secondStage_feasible ω)
    (fun ω _ ↦ h.rlt_feasible ω)).mask_isCDOption1ClusterFeasible

/-- Restricting a normalized Option 1 cluster-feasible decision from `S₂` to any subcluster
`S₁ ⊆ S₂` via `P.maskLIPDecisionToCluster S₁` preserves normalized Option 1 feasibility. -/
theorem IsCDOption1ClusterFeasible.mask_subset {S₁ S₂ : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterFeasible S₂ d)
    (hSub : S₁ ⊆ S₂) : P.IsCDOption1ClusterFeasible S₁ (P.maskLIPDecisionToCluster S₁ d) :=
  (isCDOption1ClusterRawFeasible_of_firstStage_and_scenarios h.isFirstStageFeasible
    (fun _ hω ↦ h.isSecondStageFeasible (hSub hω))
    (fun ω hω ↦ (h.1.2.2.2.2.2.2 ω (hSub hω)).2.2.2.2.2.2.2)).mask_isCDOption1ClusterFeasible

end SubmodelProperties

section ClusterOptValAndAttainment

/-- Optimal value $\underline{z}^c$ of the Option 1 first-stage CD $c$-submodel on cluster `c`. -/
noncomputable def cdOption1ClusterOptVal {C : Type*} (clusters : C → Finset Ω) (c : C) : ℝ :=
  sInf (P.cdOption1ClusterObj clusters c '' P.cdOption1ClusterFeasibleSet (clusters c))

lemma cdOption1ClusterOptVal_def {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.cdOption1ClusterOptVal clusters c =
      sInf (P.cdOption1ClusterObj clusters c '' P.cdOption1ClusterFeasibleSet (clusters c)) := rfl

@[simp, grind =] lemma cdOption1ClusterOptVal_apply {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.cdOption1ClusterOptVal clusters c =
      sInf (P.cdOption1ClusterObj clusters c '' P.cdOption1ClusterFeasibleSet (clusters c)) := rfl

/-- `P.cdOption1ClusterOptVal clusters c` equals the infimum over the unnormalized raw feasible set
`{d | P.IsCDOption1ClusterRawFeasible (clusters c) d}`. -/
theorem cdOption1ClusterOptVal_eq_raw_sInf {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.cdOption1ClusterOptVal clusters c =
      sInf (P.cdOption1ClusterObj clusters c ''
        {d | P.IsCDOption1ClusterRawFeasible (clusters c) d}) := by
  rw [cdOption1ClusterOptVal_apply]
  refine congrArg sInf (Set.ext fun _ ↦ ⟨fun ⟨d, hd, hEq⟩ ↦ ⟨d, hd.rawFeasible, hEq⟩, ?_⟩)
  rintro ⟨d, hd, rfl⟩
  exact ⟨P.maskLIPDecisionToCluster (clusters c) d, hd.mask_isCDOption1ClusterFeasible,
    P.cdOption1ClusterObj_maskLIPDecisionToCluster clusters c d⟩

/-- Nonemptiness of `P.cdOption1ClusterFeasibleSet S` whenever $0 \le \overline{I}$ and
$0 \le \overline{J}$, witnessed by masking `toLIPDecision allOutsourcingDecision` to `S`. -/
theorem cdOption1ClusterFeasibleSet_nonempty (S : Finset Ω)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) : (P.cdOption1ClusterFeasibleSet S).Nonempty :=
  ⟨P.maskLIPDecisionToCluster S (toLIPDecision allOutsourcingDecision),
    (P.isLIPFeasible_toLIPDecision_allOutsourcingDecision
      hIBar hJBar).mask_isCDOption1ClusterFeasible S⟩

/-- Finiteness of `P.cdOption1ClusterFeasibleSet S`: every coordinate is binary on `S` and `0`
outside `S`. -/
theorem cdOption1ClusterFeasibleSet_finite (S : Finset Ω) :
    (P.cdOption1ClusterFeasibleSet S).Finite := by
  classical
  let B := ({0, 1} : Set ℝ)
  have : Finite B := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
  let F := ((i : I) → KStrip i → B) × ((j : J) → KStack j → B) ×
    ((ω : {ω // ω ∈ S}) → B × B × (M ω.1 → Option I → B) × (N ω.1 → Option J → B))
  let toDec : F → LIPDecision I J Ω KStrip KStack M N := fun u ↦ toLIPDecision
    { firstStage := { α := fun i k ↦ (u.1 i k).1, β := fun j k ↦ (u.2.1 j k).1 }
      secondStage := fun ω ↦ if hω : ω ∈ S then
          { α0 := (u.2.2 ⟨ω, hω⟩).1.1, β0 := (u.2.2 ⟨ω, hω⟩).2.1.1,
            x := fun m i ↦ ((u.2.2 ⟨ω, hω⟩).2.2.1 m i).1,
            y := fun n j ↦ ((u.2.2 ⟨ω, hω⟩).2.2.2 n j).1 }
        else { α0 := 0, β0 := 0, x := fun _ _ ↦ 0, y := fun _ _ ↦ 0 } }
  refine (Set.finite_range toDec).subset fun d hd ↦ ?_
  rw [mem_cdOption1ClusterFeasibleSet_iff] at hd
  have memB : ∀ {r : ℝ}, IsBinary r → r ∈ B := fun hr ↦ by rcases hr with rfl | rfl <;> simp [B]
  have hFs := hd.isFirstStageFeasible
  refine ⟨(fun i k ↦ ⟨d.base.firstStage.α i k, memB (hFs.strip_binary i k)⟩,
    fun j k ↦ ⟨d.base.firstStage.β j k, memB (hFs.stack_binary j k)⟩,
    fun ω ↦ have hSs := hd.isSecondStageFeasible ω.2
      (⟨(d.base.secondStage ω.1).α0, memB hSs.α0_binary⟩,
        ⟨(d.base.secondStage ω.1).β0, memB hSs.β0_binary⟩,
        fun m i ↦ ⟨(d.base.secondStage ω.1).x m i, memB (hSs.x_binary m i)⟩,
        fun n j ↦ ⟨(d.base.secondStage ω.1).y n j, memB (hSs.y_binary n j)⟩)), ?_⟩
  dsimp only [toDec]
  refine (congrArg toLIPDecision ?_).trans
    (by ext ω m i n j <;> first | rfl | exact (hd.v_eq_mul ω m i n j).symm)
  ext1; · rfl
  funext ω; dsimp only; split_ifs with hω; · rfl
  rcases hd.2.2.2 ω hω with ⟨h1, h2, h3, h4, _⟩; ext <;> simp [h1, h2, h3, h4]

/-- Boundedness below of the Option 1 $c$-submodel feasible objective image. -/
theorem bddBelow_cdOption1Cluster_image {C : Type*} (clusters : C → Finset Ω) (c : C) :
    BddBelow (P.cdOption1ClusterObj clusters c '' P.cdOption1ClusterFeasibleSet (clusters c)) :=
  ((P.cdOption1ClusterFeasibleSet_finite (clusters c)).image
    (P.cdOption1ClusterObj clusters c)).bddBelow

/-- Normalized Option 1 cluster-feasible decisions achieve objective at least $\underline{z}^c$. -/
theorem cdOption1ClusterOptVal_le_obj {C : Type*} {clusters : C → Finset Ω} {c : C}
    {d : LIPDecision I J Ω KStrip KStack M N}
    (hd : P.IsCDOption1ClusterFeasible (clusters c) d) :
    P.cdOption1ClusterOptVal clusters c ≤ P.cdOption1ClusterObj clusters c d :=
  csInf_le (P.bddBelow_cdOption1Cluster_image clusters c) ⟨d, hd, rfl⟩

/-- Attainment of $\underline{z}^c$ whenever $0 \le \overline{I}$ and $0 \le \overline{J}$. -/
theorem exists_cdOption1Cluster_optimal {C : Type*} (clusters : C → Finset Ω) (c : C)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    ∃ d : LIPDecision I J Ω KStrip KStack M N, P.IsCDOption1ClusterFeasible (clusters c) d ∧
      IsMinOn (P.cdOption1ClusterObj clusters c) (P.cdOption1ClusterFeasibleSet (clusters c)) d ∧
      P.cdOption1ClusterObj clusters c d = P.cdOption1ClusterOptVal clusters c := by
  classical
  have hFin := P.cdOption1ClusterFeasibleSet_finite (clusters c)
  rcases P.cdOption1ClusterFeasibleSet_nonempty (clusters c) hIBar hJBar with ⟨d₀, hd₀⟩
  obtain ⟨d, hdS, hdMinS⟩ := Finset.exists_min_image hFin.toFinset
    (P.cdOption1ClusterObj clusters c) ⟨d₀, hFin.mem_toFinset.mpr hd₀⟩
  have hdMem : d ∈ P.cdOption1ClusterFeasibleSet (clusters c) := hFin.mem_toFinset.mp hdS
  have hdMin : IsMinOn (P.cdOption1ClusterObj clusters c)
      (P.cdOption1ClusterFeasibleSet (clusters c)) d :=
    fun y hy ↦ hdMinS y (hFin.mem_toFinset.mpr hy)
  exact ⟨d, hdMem, hdMin, (PaperLib.Optimization.sInf_eq_value_of_isMinOn hdMin hdMem).symm⟩
end ClusterOptValAndAttainment

section Option1LowerBoundAndRefinement

/-- Weighted Option 1 Scenario Cluster Decomposition lower bound
$\underline{z} = \sum_{c \in \mathcal{C}} w^c \underline{z}^c$. -/
noncomputable def cdOption1LB {C : Type*} [Fintype C] (clusters : C → Finset Ω) : ℝ :=
  ∑ c : C, P.clusterWeight clusters c * P.cdOption1ClusterOptVal clusters c

lemma cdOption1LB_def {C : Type*} [Fintype C] (clusters : C → Finset Ω) :
    P.cdOption1LB clusters =
      ∑ c : C, P.clusterWeight clusters c * P.cdOption1ClusterOptVal clusters c := rfl

@[simp, grind =] lemma cdOption1LB_apply {C : Type*} [Fintype C] (clusters : C → Finset Ω) :
    P.cdOption1LB clusters =
      ∑ c : C, P.clusterWeight clusters c * P.cdOption1ClusterOptVal clusters c := rfl

variable [Fintype Ω]

/-- **Partition Refinement Monotonicity for Option 1**: if fine partition `clusters₁` refines
coarse partition `clusters₂` via `refMap : C₁ → C₂`, then
`P.cdOption1LB clusters₁ ≤ P.cdOption1LB clusters₂`. -/
theorem cdOption1LB_refinement_le {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω} {refMap : C₁ → C₂}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart₁ : Optimization.IsScenarioDisjointCover clusters₁)
    (hPart₂ : Optimization.IsScenarioDisjointCover clusters₂)
    (hRef : Optimization.IsScenarioRefinement clusters₁ clusters₂ refMap)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.cdOption1LB clusters₁ ≤ P.cdOption1LB clusters₂ := by
  have hwNonneg := (P.hasScenarioWeights_iff_isProbWeights.mp hw).nonneg
  rcases hasNonnegInstallCosts_iff.mp hCost with ⟨hFStrip, hFStack⟩
  rw [cdOption1LB_apply, cdOption1LB_apply,
    ← (Optimization.isScenarioDisjointCover_fiberClusters refMap).sum_clusters_eq_sum_univ
      (fun c₁ ↦ P.clusterWeight clusters₁ c₁ * P.cdOption1ClusterOptVal clusters₁ c₁)]
  refine Finset.sum_le_sum fun c₂ _ ↦ ?_
  obtain ⟨d₂, hd₂, _, hd₂Val⟩ := P.exists_cdOption1Cluster_optimal clusters₂ c₂ hIBar hJBar
  rw [← hd₂Val]; have hFs₂ := hd₂.isFirstStageFeasible
  have hFineTerm : ∀ c₁ ∈ Optimization.fiberClusters refMap c₂,
      P.clusterWeight clusters₁ c₁ * P.cdOption1ClusterOptVal clusters₁ c₁ ≤
        P.clusterWeight clusters₁ c₁ * P.cdOption1ClusterObj clusters₁ c₁ d₂ := fun c₁ hc₁ ↦
    mul_le_mul_of_nonneg_left
      ((P.cdOption1ClusterOptVal_le_obj (hd₂.mask_subset
        (((Optimization.mem_fiberClusters_iff refMap c₂ c₁).mp hc₁) ▸ hRef c₁))).trans_eq
        (P.cdOption1ClusterObj_maskLIPDecisionToCluster clusters₁ c₁ d₂))
      (by rw [clusterWeight_def]; exact Optimization.clusterWeight_nonneg c₁ fun ω _ ↦ hwNonneg ω)
  have hFsRef : ∑ c₁ ∈ Optimization.fiberClusters refMap c₂,
      P.clusterWeight clusters₁ c₁ * P.clusterFirstStageCost (clusters₁ c₁) d₂.base.firstStage ≤
      P.clusterWeight clusters₂ c₂ * P.clusterFirstStageCost (clusters₂ c₂) d₂.base.firstStage := by
    simp only [clusterFirstStageCost_apply, mul_add, Finset.sum_add_distrib, clusterWeight_def]
    exact add_le_add
      (Optimization.sum_clusterWeight_mul_subsum_refinement_le
        (fun c₁ ↦ P.clusterStripDoors (clusters₁ c₁)) (fun c ↦ P.clusterStripDoors (clusters₂ c))
        (fun i ↦ ∑ k, P.FStrip i k * d₂.base.firstStage.α i k) hwNonneg hPart₁ hPart₂ hRef
        (fun c₁ ↦ P.clusterStripDoors_mono (hRef c₁)) (fun i ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hFStrip i k) (hFs₂.strip_binary i k).nonneg) c₂)
      (Optimization.sum_clusterWeight_mul_subsum_refinement_le
        (fun c₁ ↦ P.clusterStackDoors (clusters₁ c₁)) (fun c ↦ P.clusterStackDoors (clusters₂ c))
        (fun j ↦ ∑ k, P.FStack j k * d₂.base.firstStage.β j k) hwNonneg hPart₁ hPart₂ hRef
        (fun c₁ ↦ P.clusterStackDoors_mono (hRef c₁)) (fun j ↦ Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hFStack j k) (hFs₂.stack_binary j k).nonneg) c₂)
  let recFn : Ω → ℝ := fun ω ↦ P.scenarioLIPRecourseCost ω (d₂.base.secondStage ω) (d₂.v ω)
  have hRecRef : ∑ c₁ ∈ Optimization.fiberClusters refMap c₂, P.clusterWeight clusters₁ c₁ *
        (∑ ω ∈ clusters₁ c₁, P.condScenarioWeight clusters₁ c₁ ω * recFn ω) =
      P.clusterWeight clusters₂ c₂ *
        (∑ ω ∈ clusters₂ c₂, P.condScenarioWeight clusters₂ c₂ ω * recFn ω) := by
    simp_rw [clusterWeight_def, condScenarioWeight_def,
      Optimization.clusterWeight_mul_sum_condScenarioWeight (fun ω _ ↦ hwNonneg ω) recFn]
    exact hRef.sum_fiberClusters_clusters hPart₁ hPart₂ c₂ (fun ω ↦ P.w ω * recFn ω)
  refine (Finset.sum_le_sum hFineTerm).trans ?_
  simp_rw [P.cdOption1ClusterObj_eq_clusterObj, Optimization.clusterObj_apply,
    ← condScenarioWeight_def, mul_add, Finset.sum_add_distrib]
  rw [hRecRef]; linarith

/-- **Grand-Cluster Exactness for Model `LIP`**: on `Optimization.trivialPartition Ω`
(`C = Fin 1`, `0 ↦ Finset.univ`), the Option 1 lower bound recovers `P.lipOptVal` exactly. -/
theorem cdOption1LB_trivialPartition_eq_lipOptVal (hw : P.HasScenarioWeights)
    (hCost : P.HasNonnegInstallCosts) (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.cdOption1LB (Optimization.trivialPartition Ω) = P.lipOptVal := by
  have hW1 : P.clusterWeight (Optimization.trivialPartition Ω) 0 = 1 := by
    rw [clusterWeight_apply, Optimization.trivialPartition_apply]
    exact (hasScenarioWeights_iff.mp hw).2
  have hCond : ∀ ω : Ω, P.condScenarioWeight (Optimization.trivialPartition Ω) 0 ω = P.w ω :=
    fun ω ↦ by rw [condScenarioWeight_apply, hW1, div_one]
  rw [cdOption1LB_apply, Fin.sum_univ_one, hW1, one_mul]
  refine le_antisymm ?_ ?_
  · obtain ⟨d, hd, _, hdVal⟩ := P.exists_lip_optimal hIBar hJBar
    rcases hasNonnegInstallCosts_iff.mp hCost with ⟨hFStrip, hFStack⟩
    have hFs := hd.cddp_feasible.firstStage_feasible
    have hFsLe : P.clusterFirstStageCost Finset.univ d.base.firstStage ≤
        P.firstStageCost d.base.firstStage := add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hFStrip i k) (hFs.strip_binary i k).nonneg)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hFStack j k) (hFs.stack_binary j k).nonneg)
    refine ((P.cdOption1ClusterOptVal_le_obj (hd.mask_isCDOption1ClusterFeasible _)).trans_eq
      (P.cdOption1ClusterObj_maskLIPDecisionToCluster _ 0 d)).trans ?_
    rw [← hdVal, cdOption1ClusterObj_apply, lipObj_apply, Optimization.trivialPartition_apply]
    simp_rw [hCond]; linarith
  · obtain ⟨d, hd, _, hdVal⟩ :=
      P.exists_cdOption1Cluster_optimal (Optimization.trivialPartition Ω) 0 hIBar hJBar
    have hLIP : P.IsLIPFeasible d :=
      ⟨⟨hd.isFirstStageFeasible, fun ω ↦ hd.isSecondStageFeasible (Finset.mem_univ ω)⟩,
        fun ω ↦ (hd.1.2.2.2.2.2.2 ω (Finset.mem_univ ω)).2.2.2.2.2.2.2⟩
    have hFsEq : P.clusterFirstStageCost (Optimization.trivialPartition Ω 0) d.base.firstStage =
        P.firstStageCost d.base.firstStage := congrArg₂ (· + ·)
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        Finset.sum_eq_zero fun k _ ↦ by rw [hd.2.1 i hi k, mul_zero])
      (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
        Finset.sum_eq_zero fun k _ ↦ by rw [hd.2.2.1 j hj k, mul_zero])
    have hObjEq : P.cdOption1ClusterObj (Optimization.trivialPartition Ω) 0 d = P.lipObj d := by
      rw [cdOption1ClusterObj_apply, lipObj_apply, hFsEq, Optimization.trivialPartition_apply]
      simp_rw [hCond]
    exact (P.lipOptVal_le_lipObj hLIP).trans_eq (hObjEq.symm.trans hdVal)

/-- **Grand-Cluster Exactness for `CDDP-TS`**: on `Optimization.trivialPartition Ω`, the Option 1
lower bound equals `P.cddpOptVal`. -/
theorem cdOption1LB_trivialPartition_eq_cddpOptVal (hw : P.HasScenarioWeights)
    (hCost : P.HasNonnegInstallCosts) (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.cdOption1LB (Optimization.trivialPartition Ω) = P.cddpOptVal := by
  rw [P.cdOption1LB_trivialPartition_eq_lipOptVal hw hCost hIBar hJBar, P.lipOptVal_eq_cddpOptVal]

/-- **Option 1 Lower Bound Theorem for Model `LIP`**: under valid scenario weights, nonnegative
installation costs, a scenario partition `clusters`, and $0 \le \overline{I}$,
$0 \le \overline{J}$, the weighted Option 1 bound satisfies $\underline{z} \le z^*$. -/
theorem cdOption1LB_le_lipOptVal {C : Type*} [Fintype C] {clusters : C → Finset Ω}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart : Optimization.IsScenarioDisjointCover clusters)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) : P.cdOption1LB clusters ≤ P.lipOptVal := by
  rw [← P.cdOption1LB_trivialPartition_eq_lipOptVal hw hCost hIBar hJBar]
  exact P.cdOption1LB_refinement_le (refMap := fun _ ↦ 0) hw hCost hPart
    (Optimization.isScenarioDisjointCover_trivialPartition Ω)
    (fun _ _ _ ↦ Finset.mem_univ _) hIBar hJBar

/-- **Option 1 Lower Bound Theorem for `CDDP-TS`**: under valid scenario weights, nonnegative
installation costs, a scenario partition `clusters`, and $0 \le \overline{I}$,
$0 \le \overline{J}$, the weighted Option 1 bound underestimates `P.cddpOptVal`. -/
theorem cdOption1LB_le_cddpOptVal {C : Type*} [Fintype C] {clusters : C → Finset Ω}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart : Optimization.IsScenarioDisjointCover clusters)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) : P.cdOption1LB clusters ≤ P.cddpOptVal := by
  rw [← P.lipOptVal_eq_cddpOptVal]; exact P.cdOption1LB_le_lipOptVal hw hCost hPart hIBar hJBar

end Option1LowerBoundAndRefinement
end Option1Submodel
end CrossDockProblem

/-! ### 4. Concrete two-door, two-scenario witness for Option 1 -/

section ConcreteWitness

/-- Concrete verification of Option 1 cluster decomposition on `twoDoorExampleProblem`. -/
theorem twoDoorExample_option1_witness :
    twoDoorExampleProblem.cdOption1LB (Optimization.singletonPartition (Fin 2)) ≤
        twoDoorExampleProblem.cdOption1LB (Optimization.trivialPartition (Fin 2)) ∧
      twoDoorExampleProblem.cdOption1LB (Optimization.trivialPartition (Fin 2)) =
        twoDoorExampleProblem.cddpOptVal ∧
      twoDoorExampleProblem.cdOption1LB (Optimization.singletonPartition (Fin 2)) ≤
        twoDoorExampleProblem.cddpObj twoDoorExampleDecision := by
  rcases twoDoorExample_witness with ⟨_, hCost, hWt, hFeas, _, _, hOptLe⟩
  have hFs := hFeas.firstStage_feasible
  have hIBar : (0 : ℝ) ≤ twoDoorExampleProblem.IBar :=
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      (hFs.strip_binary i k).nonneg).trans hFs.strip_cover
  have hJBar : (0 : ℝ) ≤ twoDoorExampleProblem.JBar :=
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      (hFs.stack_binary j k).nonneg).trans hFs.stack_cover
  have hMono := twoDoorExampleProblem.cdOption1LB_refinement_le (refMap := fun _ ↦ 0) hWt hCost
    (Optimization.isScenarioDisjointCover_singletonPartition _)
    (Optimization.isScenarioDisjointCover_trivialPartition _)
    (fun _ _ _ ↦ Finset.mem_univ _) hIBar hJBar
  have hGrand :=
    twoDoorExampleProblem.cdOption1LB_trivialPartition_eq_cddpOptVal hWt hCost hIBar hJBar
  exact ⟨hMono, hGrand, hMono.trans (hGrand.le.trans hOptLe)⟩

/-- Counterexample for the unqualified strict inequality $|\Omega_{c1}^\ell| < \kappa_{c1}$ in
Section 4.1 Step 2 (`CDDP-TS.tex`, line 454): on two scenarios (`Fin 2`) with uniform $(2, 2)$
node counts (`twoDoorExampleProblem`), the Step-1 cluster is non-singleton of size `2`, yet for
$\kappa = 2$ no partition into nonempty subclusters has $|\Omega_{c1}^\ell| < 2$ alongside
$|\Omega_{c1}^c| = 2$ for $c \neq \ell$. -/
theorem erratum_step2_remainder_strict_lt_when_dvd :
    (step1Clusters (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) (2, 2)).card = 2 ∧
      ¬ ∃ (m : ℕ) (clusters : Fin m → Finset (Fin 2)) (ℓ : Fin m),
        Optimization.IsScenarioDisjointCover clusters ∧
        (∀ c : Fin m, (clusters c).Nonempty) ∧
        (∀ c : Fin m, c ≠ ℓ → (clusters c).card = 2) ∧
        (clusters ℓ).card < 2 := by
  refine ⟨?_, ?_⟩
  · have hEq : step1Clusters (fun _ : Fin 2 ↦ Fin 2) (fun _ : Fin 2 ↦ Fin 2) (2, 2) =
        Finset.univ := Finset.eq_univ_of_forall fun ω ↦ (mem_step1Clusters_iff _ _).mpr rfl
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨m, clusters, ℓ, hPart, hNe, hOther, hLt⟩
    have hSum : ∑ c : Fin m, (clusters c).card = 2 := by
      simpa [Fintype.card_fin] using hPart.sum_card_clusters_eq_card
    have hSplit := Finset.add_sum_erase Finset.univ (fun c ↦ (clusters c).card) (Finset.mem_univ ℓ)
    have hErase : ∑ c ∈ Finset.univ.erase ℓ, (clusters c).card =
        (Finset.univ.erase ℓ).card * 2 := by
      rw [Finset.sum_congr rfl fun c hc ↦ hOther c (Finset.mem_erase.mp hc).1,
        Finset.sum_const, smul_eq_mul]
    have hPos : 1 ≤ (clusters ℓ).card := (hNe ℓ).card_pos
    omega

end ConcreteWitness

end Papers.arxiv_2403_03686
