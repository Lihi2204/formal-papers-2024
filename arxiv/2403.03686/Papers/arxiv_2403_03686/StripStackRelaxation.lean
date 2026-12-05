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

public import Papers.arxiv_2403_03686.ClusterDecomposition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strip- and Stack-Door Scenario Cluster Relaxations (Option 2)

This module formalizes the Option 2 Scenario Cluster Decomposition (CD) relaxation of the
linearized Cross-dock Door Design Problem (`LIP`), independently decomposing each cluster $c \in
\mathcal{C}$ into a strip-door $c$-submodel (`\eqref{strip-c-model}`) and a stack-door $c$-submodel
(`\eqref{stack-c-model}`) via Guignard symmetric half-splitting of handling costs $\frac{1}{2}
G_{minj}^\omega$. We establish strip-stack duality (`CrossDockProblem.dual`), closed-form
binary-vertex attainment, per-cluster dominance $\underline{z}_{strip}^c + \underline{z}_{stack}^c
\le \underline{z}^c$, the weighted Option 2 lower bound $\underline{\underline{z}} \le z^*$,
partition-refinement monotonicity, the best-of-two bound $\underline{z}' = \max\{\underline{z},
\underline{\underline{z}}\} \le z^*$, and concrete witnesses including
$\underline{\underline{z}}(\text{grand}) > \underline{z}(\text{singleton})$.

## Main declarations

- **Carriers, duality & projections**: `StripClusterDecision`, `StackClusterDecision`,
  `toStripClusterDecision`, `toStackClusterDecision`, `CrossDockProblem.dual`.
- **Objectives & feasibility**: `CrossDockProblem.stripClusterObj`,
  `CrossDockProblem.stackClusterObj`,
  `CrossDockProblem.stripClusterObj_add_stackClusterObj_toClusterDecision`,
  `CrossDockProblem.IsStripClusterRawFeasible`, `CrossDockProblem.IsStripClusterFeasible`,
  `CrossDockProblem.stripClusterFeasibleSet`, `CrossDockProblem.IsStackClusterRawFeasible`,
  `CrossDockProblem.IsStackClusterFeasible`, `CrossDockProblem.stackClusterFeasibleSet`,
  `CrossDockProblem.IsCDOption1ClusterFeasible.toStripCluster_feasible`,
  `CrossDockProblem.IsCDOption1ClusterFeasible.toStackCluster_feasible`.
- **Tightening, attainment & bounds**: `CrossDockProblem.eligCostMatrix`,
  `CrossDockProblem.eligPairMatrix`, `CrossDockProblem.tightenStripDecision`,
  `CrossDockProblem.tightenStackDecision`, `CrossDockProblem.stripClusterFeasibleSet_nonempty`,
  `CrossDockProblem.stackClusterFeasibleSet_nonempty`, `CrossDockProblem.stripClusterOptVal`,
  `CrossDockProblem.stackClusterOptVal`, `CrossDockProblem.bddBelow_stripCluster_image`,
  `CrossDockProblem.bddBelow_stackCluster_image`, `CrossDockProblem.exists_stripCluster_optimal`,
  `CrossDockProblem.exists_stackCluster_optimal`,
  `CrossDockProblem.stripClusterOptVal_add_stackClusterOptVal_le_cdOption1ClusterOptVal`,
  `CrossDockProblem.cdOption2LB`, `CrossDockProblem.cdOption2LB_le_cdOption1LB`,
  `CrossDockProblem.cdOption2LB_le_lipOptVal`, `CrossDockProblem.cdOption2LB_le_cddpOptVal`,
  `CrossDockProblem.cdOption2LB_refinement_le`, `CrossDockProblem.cdBestLowerBound`,
  `CrossDockProblem.cdBestLowerBound_le_lipOptVal`,
  `CrossDockProblem.cdBestLowerBound_le_cddpOptVal`,
  `CrossDockProblem.relativeOptimalityGap_cdBestLowerBound_le`, `twoDoorExample_option2_witness`,
  `crossPartitionWitnessProblem`, `exists_crossPartition_option2_gt_option1`.

## Source correspondence

Corresponds to Section 4.2.2 (`\label{sec:c-strip-stack}`, `\eqref{strip-c-model}`,
`\eqref{stack-c-model}`, `\eqref{lb-week}`), Section 5 (`\label{sec:SCS4B}`, Step 5), and
Section 6.3 of `arXiv:2403.03686v1`.

## Formalization Notes

See `README.md#formalization-notes`: standing domain assumptions `HasNonnegInstallCosts` and
`0 ≤ IBar, JBar` are stated explicitly on the Option 2 global lower-bound theorems.
-/

@[expose] public section

namespace Papers.arxiv_2403_03686

open Optimization

/-! ### 1. Strip and stack $c$-submodel carriers, duality, objectives, and feasibility -/

/-- Decision variables $(\alpha^c, \alpha_0, x, v)$ for the Option 2 CD strip $c$-submodel. -/
@[ext]
structure StripClusterDecision (I J Ω : Type*) (KStrip : I → Type*) (M N : Ω → Type*) where
  /-- Cluster strip-door capacity-level installation indicator $\alpha_{ki}^c$. -/
  α : ∀ i : I, KStrip i → ℝ
  /-- Scenario inbound outsourcing activation indicator $\alpha_0^\omega$. -/
  α0 : Ω → ℝ
  /-- Scenario origin-to-strip-door assignment indicator $x_{mi}^\omega$ (`none` is door $0$). -/
  x : ∀ ω : Ω, M ω → Option I → ℝ
  /-- Continuous row-coupled RLT1 linearization variables $v_{minj}^\omega$. -/
  v : ∀ ω : Ω, M ω → Option I → N ω → Option J → ℝ

/-- Decision variables $(\beta^c, \beta_0, y, v')$ for the Option 2 CD stack $c$-submodel. -/
@[ext]
structure StackClusterDecision (I J Ω : Type*) (KStack : J → Type*) (M N : Ω → Type*) where
  /-- Cluster stack-door capacity-level installation indicator $\beta_{kj}^c$. -/
  β : ∀ j : J, KStack j → ℝ
  /-- Scenario outbound outsourcing activation indicator $\beta_0^\omega$. -/
  β0 : Ω → ℝ
  /-- Scenario destination-to-stack-door assignment indicator $y_{nj}^\omega$ (`none` is $0$). -/
  y : ∀ ω : Ω, N ω → Option J → ℝ
  /-- Continuous column-coupled RLT1 linearization variables ${v'}_{minj}^\omega$. -/
  v' : ∀ ω : Ω, M ω → Option I → N ω → Option J → ℝ

private def StackClusterDecision.toStripDual {I J Ω : Type*} {KStack : J → Type*}
    {M N : Ω → Type*} (dk : StackClusterDecision I J Ω KStack M N) :
    StripClusterDecision J I Ω KStack N M :=
  { α := dk.β, α0 := dk.β0, x := dk.y, v := fun ω n j m i ↦ dk.v' ω m i n j }

private def StripClusterDecision.ofStackDual {I J Ω : Type*} {KStack : J → Type*}
    {M N : Ω → Type*} (ds : StripClusterDecision J I Ω KStack N M) :
    StackClusterDecision I J Ω KStack M N :=
  { β := ds.α, β0 := ds.α0, y := ds.x, v' := fun ω m i n j ↦ ds.v ω n j m i }

section Projections
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}

/-- Projection of an Option 1 / `LIP` decision `d` onto the CD strip $c$-submodel carrier. -/
def toStripClusterDecision (d : LIPDecision I J Ω KStrip KStack M N) :
    StripClusterDecision I J Ω KStrip M N :=
  { α := d.base.firstStage.α, α0 := fun ω ↦ (d.base.secondStage ω).α0
    x := fun ω ↦ (d.base.secondStage ω).x, v := d.v }

lemma toStripClusterDecision_def (d : LIPDecision I J Ω KStrip KStack M N) :
    toStripClusterDecision d =
      { α := d.base.firstStage.α, α0 := fun ω ↦ (d.base.secondStage ω).α0
        x := fun ω ↦ (d.base.secondStage ω).x, v := d.v } := rfl
@[simp, grind =] lemma toStripClusterDecision_α (d : LIPDecision I J Ω KStrip KStack M N)
    (i : I) (k : KStrip i) : (toStripClusterDecision d).α i k = d.base.firstStage.α i k := rfl
@[simp, grind =] lemma toStripClusterDecision_α0 (d : LIPDecision I J Ω KStrip KStack M N)
    (ω : Ω) : (toStripClusterDecision d).α0 ω = (d.base.secondStage ω).α0 := rfl
@[simp, grind =] lemma toStripClusterDecision_x (d : LIPDecision I J Ω KStrip KStack M N)
    (ω : Ω) (m : M ω) (i : Option I) :
    (toStripClusterDecision d).x ω m i = (d.base.secondStage ω).x m i := rfl
@[simp, grind =] lemma toStripClusterDecision_v (d : LIPDecision I J Ω KStrip KStack M N)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    (toStripClusterDecision d).v ω m i n j = d.v ω m i n j := rfl

/-- Projection of an Option 1 / `LIP` decision `d` onto the CD stack $c$-submodel carrier. -/
def toStackClusterDecision (d : LIPDecision I J Ω KStrip KStack M N) :
    StackClusterDecision I J Ω KStack M N :=
  { β := d.base.firstStage.β, β0 := fun ω ↦ (d.base.secondStage ω).β0
    y := fun ω ↦ (d.base.secondStage ω).y, v' := d.v }

lemma toStackClusterDecision_def (d : LIPDecision I J Ω KStrip KStack M N) :
    toStackClusterDecision d =
      { β := d.base.firstStage.β, β0 := fun ω ↦ (d.base.secondStage ω).β0
        y := fun ω ↦ (d.base.secondStage ω).y, v' := d.v } := rfl
@[simp, grind =] lemma toStackClusterDecision_β (d : LIPDecision I J Ω KStrip KStack M N)
    (j : J) (k : KStack j) : (toStackClusterDecision d).β j k = d.base.firstStage.β j k := rfl
@[simp, grind =] lemma toStackClusterDecision_β0 (d : LIPDecision I J Ω KStrip KStack M N)
    (ω : Ω) : (toStackClusterDecision d).β0 ω = (d.base.secondStage ω).β0 := rfl
@[simp, grind =] lemma toStackClusterDecision_y (d : LIPDecision I J Ω KStrip KStack M N)
    (ω : Ω) (n : N ω) (j : Option J) :
    (toStackClusterDecision d).y ω n j = (d.base.secondStage ω).y n j := rfl
@[simp, grind =] lemma toStackClusterDecision_v' (d : LIPDecision I J Ω KStrip KStack M N)
    (ω : Ω) (m : M ω) (i : Option I) (n : N ω) (j : Option J) :
    (toStackClusterDecision d).v' ω m i n j = d.v ω m i n j := rfl

end Projections

namespace CrossDockProblem

/-- Strip-stack dual problem swapping strip doors `(I, KStrip, S, IBar, FStrip, DStrip)` with
stack doors `(J, KStack, R, JBar, FStack, DStack)` and origins `M` with destinations `N`. -/
def dual {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
    (P : CrossDockProblem I J Ω KStrip KStack M N) : CrossDockProblem J I Ω KStack KStrip N M where
  E j i := P.E i j
  S := P.R
  R := P.S
  IBar := P.JBar
  JBar := P.IBar
  FStrip := P.FStack
  FStack := P.FStrip
  F0 := P.F0
  w := P.w
  H ω n m := P.H ω m n
  DStrip := P.DStack
  DStack := P.DStrip
  G ω n j m i := P.G ω m i n j

lemma dual_def {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
    (P : CrossDockProblem I J Ω KStrip KStack M N) : P.dual =
      { E := fun j i ↦ P.E i j, S := P.R, R := P.S, IBar := P.JBar, JBar := P.IBar
        FStrip := P.FStack, FStack := P.FStrip, F0 := P.F0, w := P.w, H := fun ω n m ↦ P.H ω m n
        DStrip := P.DStack, DStack := P.DStrip, G := fun ω n j m i ↦ P.G ω m i n j } := rfl

private noncomputable def maskStrip {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*}
    {M N : Ω → Type*} (P : CrossDockProblem I J Ω KStrip KStack M N) [Fintype I]
    [∀ ω, Fintype (N ω)] (S : Finset Ω) (ds : StripClusterDecision I J Ω KStrip M N) :
    StripClusterDecision I J Ω KStrip M N where
  α i k := @ite ℝ (i ∈ P.clusterStripDoors S) (Classical.propDecidable _) (ds.α i k) 0
  α0 ω := @ite ℝ (ω ∈ S) (Classical.propDecidable _) (ds.α0 ω) 0
  x ω m i := @ite ℝ (ω ∈ S) (Classical.propDecidable _) (ds.x ω m i) 0
  v ω m i n j := @ite ℝ (ω ∈ S) (Classical.propDecidable _) (ds.v ω m i n j) 0

section StripSubmodel
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Objective function of the Option 2 CD strip $c$-submodel. -/
noncomputable def stripClusterObj {C : Type*} (clusters : C → Finset Ω) (c : C)
    (ds : StripClusterDecision I J Ω KStrip M N) : ℝ :=
  (∑ i ∈ P.clusterStripDoors (clusters c), ∑ k : KStrip i, P.FStrip i k * ds.α i k) +
    (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * (P.F0 * ds.α0 ω)) +
    (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
      ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        (1 / 2 : ℝ) * P.G ω m i n j * ds.v ω m i n j)

lemma stripClusterObj_def {C : Type*} (clusters : C → Finset Ω) (c : C)
    (ds : StripClusterDecision I J Ω KStrip M N) : P.stripClusterObj clusters c ds =
      (∑ i ∈ P.clusterStripDoors (clusters c), ∑ k : KStrip i, P.FStrip i k * ds.α i k) +
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * (P.F0 * ds.α0 ω)) +
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
          ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
            (1 / 2 : ℝ) * P.G ω m i n j * ds.v ω m i n j) := rfl
@[simp, grind =] lemma stripClusterObj_apply {C : Type*} (clusters : C → Finset Ω) (c : C)
    (ds : StripClusterDecision I J Ω KStrip M N) : P.stripClusterObj clusters c ds =
      (∑ i ∈ P.clusterStripDoors (clusters c), ∑ k : KStrip i, P.FStrip i k * ds.α i k) +
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * (P.F0 * ds.α0 ω)) +
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
          ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
            (1 / 2 : ℝ) * P.G ω m i n j * ds.v ω m i n j) := rfl

/-- Raw constraint system of the Option 2 CD strip $c$-submodel on scenario subset `S`. -/
def IsStripClusterRawFeasible (S : Finset Ω) (ds : StripClusterDecision I J Ω KStrip M N) : Prop :=
  (∀ i ∈ P.clusterStripDoors S, ∑ k, ds.α i k ≤ 1) ∧
  (∑ i ∈ P.clusterStripDoors S, ∑ k, ds.α i k ≤ P.IBar) ∧
  (∀ i ∈ P.clusterStripDoors S, ∀ k, IsBinary (ds.α i k)) ∧ ∀ ω ∈ S,
    (∀ i ∈ P.clusterStripDoors S, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
        (Classical.decPred _) Finset.univ, P.inVolume ω m * ds.x ω m (some i) ≤
        (1 - P.DStrip ω i) * ∑ k, P.S i k * ds.α i k) ∧
    (∀ m, ds.x ω m none ≤ ds.α0 ω ∧ ∑ i ∈ P.eligStripAug ω m, ds.x ω m i = 1) ∧
    ((∀ m, ∀ i ∈ P.eligStripAug ω m, IsBinary (ds.x ω m i)) ∧
      ∀ m, ∀ i ∉ P.eligStripAug ω m, ds.x ω m i = 0) ∧ IsBinary (ds.α0 ω) ∧
    (∀ m n, ∀ i ∈ P.eligStripAug ω m, ∑ j ∈ P.eligStackAug ω n, ds.v ω m i n j = ds.x ω m i) ∧
    (∀ m, ∀ i ∈ P.eligStripAug ω m, ∀ n, ∀ j ∈ P.eligStackAug ω n,
      0 ≤ ds.v ω m i n j ∧ ds.v ω m i n j ≤ 1) ∧
    ∀ m i n j, ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → ds.v ω m i n j = 0

lemma isStripClusterRawFeasible_def (S : Finset Ω) (ds : StripClusterDecision I J Ω KStrip M N) :
    P.IsStripClusterRawFeasible S ds = ((∀ i ∈ P.clusterStripDoors S, ∑ k, ds.α i k ≤ 1) ∧
      (∑ i ∈ P.clusterStripDoors S, ∑ k, ds.α i k ≤ P.IBar) ∧
      (∀ i ∈ P.clusterStripDoors S, ∀ k, IsBinary (ds.α i k)) ∧ ∀ ω ∈ S,
        (∀ i ∈ P.clusterStripDoors S, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
            (Classical.decPred _) Finset.univ, P.inVolume ω m * ds.x ω m (some i) ≤
            (1 - P.DStrip ω i) * ∑ k, P.S i k * ds.α i k) ∧
        (∀ m, ds.x ω m none ≤ ds.α0 ω ∧ ∑ i ∈ P.eligStripAug ω m, ds.x ω m i = 1) ∧
        ((∀ m, ∀ i ∈ P.eligStripAug ω m, IsBinary (ds.x ω m i)) ∧
          ∀ m, ∀ i ∉ P.eligStripAug ω m, ds.x ω m i = 0) ∧ IsBinary (ds.α0 ω) ∧
        (∀ m n, ∀ i ∈ P.eligStripAug ω m, ∑ j ∈ P.eligStackAug ω n, ds.v ω m i n j = ds.x ω m i) ∧
        (∀ m, ∀ i ∈ P.eligStripAug ω m, ∀ n, ∀ j ∈ P.eligStackAug ω n,
          0 ≤ ds.v ω m i n j ∧ ds.v ω m i n j ≤ 1) ∧
        ∀ m i n j, ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → ds.v ω m i n j = 0) :=
  rfl
@[simp, grind =] lemma isStripClusterRawFeasible_iff {S : Finset Ω}
    {ds : StripClusterDecision I J Ω KStrip M N} : P.IsStripClusterRawFeasible S ds ↔
      (∀ i ∈ P.clusterStripDoors S, ∑ k, ds.α i k ≤ 1) ∧
      (∑ i ∈ P.clusterStripDoors S, ∑ k, ds.α i k ≤ P.IBar) ∧
      (∀ i ∈ P.clusterStripDoors S, ∀ k, IsBinary (ds.α i k)) ∧ ∀ ω ∈ S,
        (∀ i ∈ P.clusterStripDoors S, ∑ m ∈ @Finset.filter (M ω) (fun m ↦ i ∈ P.eligStrip ω m)
            (Classical.decPred _) Finset.univ, P.inVolume ω m * ds.x ω m (some i) ≤
            (1 - P.DStrip ω i) * ∑ k, P.S i k * ds.α i k) ∧
        (∀ m, ds.x ω m none ≤ ds.α0 ω ∧ ∑ i ∈ P.eligStripAug ω m, ds.x ω m i = 1) ∧
        ((∀ m, ∀ i ∈ P.eligStripAug ω m, IsBinary (ds.x ω m i)) ∧
          ∀ m, ∀ i ∉ P.eligStripAug ω m, ds.x ω m i = 0) ∧ IsBinary (ds.α0 ω) ∧
        (∀ m n, ∀ i ∈ P.eligStripAug ω m, ∑ j ∈ P.eligStackAug ω n, ds.v ω m i n j = ds.x ω m i) ∧
        (∀ m, ∀ i ∈ P.eligStripAug ω m, ∀ n, ∀ j ∈ P.eligStackAug ω n,
          0 ≤ ds.v ω m i n j ∧ ds.v ω m i n j ≤ 1) ∧
        ∀ m i n j, ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → ds.v ω m i n j = 0 :=
  Iff.rfl

/-- Normalized feasibility of `ds` for the Option 2 CD strip $c$-submodel on `S`. -/
def IsStripClusterFeasible (S : Finset Ω) (ds : StripClusterDecision I J Ω KStrip M N) : Prop :=
  P.IsStripClusterRawFeasible S ds ∧ (∀ i ∉ P.clusterStripDoors S, ∀ k, ds.α i k = 0) ∧
  ∀ ω ∉ S, ds.α0 ω = 0 ∧ (∀ m i, ds.x ω m i = 0) ∧ ∀ m i n j, ds.v ω m i n j = 0

lemma isStripClusterFeasible_def (S : Finset Ω) (ds : StripClusterDecision I J Ω KStrip M N) :
    P.IsStripClusterFeasible S ds = (P.IsStripClusterRawFeasible S ds ∧
      (∀ i ∉ P.clusterStripDoors S, ∀ k, ds.α i k = 0) ∧
      ∀ ω ∉ S, ds.α0 ω = 0 ∧ (∀ m i, ds.x ω m i = 0) ∧ ∀ m i n j, ds.v ω m i n j = 0) := rfl
@[simp, grind =] lemma isStripClusterFeasible_iff {S : Finset Ω}
    {ds : StripClusterDecision I J Ω KStrip M N} : P.IsStripClusterFeasible S ds ↔
      P.IsStripClusterRawFeasible S ds ∧ (∀ i ∉ P.clusterStripDoors S, ∀ k, ds.α i k = 0) ∧
      ∀ ω ∉ S, ds.α0 ω = 0 ∧ (∀ m i, ds.x ω m i = 0) ∧ ∀ m i n j, ds.v ω m i n j = 0 := Iff.rfl

/-- Normalized feasible set of the Option 2 CD strip $c$-submodel on scenario subset `S`. -/
def stripClusterFeasibleSet (S : Finset Ω) : Set (StripClusterDecision I J Ω KStrip M N) :=
  {ds | P.IsStripClusterFeasible S ds}

lemma stripClusterFeasibleSet_def (S : Finset Ω) :
    P.stripClusterFeasibleSet S = {ds | P.IsStripClusterFeasible S ds} := rfl
@[simp, grind =] lemma mem_stripClusterFeasibleSet_iff {S : Finset Ω}
    {ds : StripClusterDecision I J Ω KStrip M N} :
    ds ∈ P.stripClusterFeasibleSet S ↔ P.IsStripClusterFeasible S ds := Iff.rfl

private lemma stripClusterObj_maskStrip {C : Type*} (clusters : C → Finset Ω) (c : C)
    (ds : StripClusterDecision I J Ω KStrip M N) :
    P.stripClusterObj clusters c (P.maskStrip (clusters c) ds) = P.stripClusterObj clusters c ds :=
  congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ hi ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [maskStrip, hi, ↓reduceIte])
    (Finset.sum_congr rfl fun _ hω ↦ by simp only [maskStrip, hω, ↓reduceIte]))
    (Finset.sum_congr rfl fun _ hω ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by simp only [maskStrip, hω, ↓reduceIte]))

private lemma IsStripClusterRawFeasible.maskStrip_feasible
    {P : CrossDockProblem I J Ω KStrip KStack M N} {S : Finset Ω}
    {ds : StripClusterDecision I J Ω KStrip M N} (h : P.IsStripClusterRawFeasible S ds) :
    P.IsStripClusterFeasible S (P.maskStrip S ds) := by
  rcases h with ⟨hClq, hCov, hBin, hScen⟩
  refine ⟨⟨fun i hi ↦ by simpa only [maskStrip, hi, ↓reduceIte] using hClq i hi,
    (Finset.sum_congr rfl fun _ hi ↦
      Finset.sum_congr rfl fun _ _ ↦ by simp only [maskStrip, hi, ↓reduceIte]).trans_le hCov,
    fun i hi k ↦ by simpa only [maskStrip, hi, ↓reduceIte] using hBin i hi k, fun ω hω ↦ ?_⟩,
    fun _ hi _ ↦ by simp only [maskStrip, hi, ↓reduceIte],
    fun _ hω ↦ by simp only [maskStrip, hω, ↓reduceIte, and_self, implies_true]⟩
  rcases hScen ω hω with ⟨hCap, hxAsg, hxDom, hBin0, hRLT⟩
  have hEq : (P.maskStrip S ds).α0 ω = ds.α0 ω ∧ (P.maskStrip S ds).x ω = ds.x ω ∧
      (P.maskStrip S ds).v ω = ds.v ω :=
    ⟨by simp only [maskStrip, hω, ↓reduceIte], by ext; simp only [maskStrip, hω, ↓reduceIte],
      by ext; simp only [maskStrip, hω, ↓reduceIte]⟩
  rw [hEq.1, hEq.2.1, hEq.2.2]
  exact ⟨fun i hi ↦ by simpa only [maskStrip, hi, ↓reduceIte] using hCap i hi,
    hxAsg, hxDom, hBin0, hRLT⟩

private lemma IsStripClusterFeasible.maskStrip_subset
    {P : CrossDockProblem I J Ω KStrip KStack M N} {S₁ S₂ : Finset Ω}
    {ds : StripClusterDecision I J Ω KStrip M N} (h : P.IsStripClusterFeasible S₂ ds)
    (hSub : S₁ ⊆ S₂) : P.IsStripClusterFeasible S₁ (P.maskStrip S₁ ds) := by
  have hDoorSub := P.clusterStripDoors_mono hSub
  rcases h.1 with ⟨hClq, hCov, hBin, hScen⟩
  refine IsStripClusterRawFeasible.maskStrip_feasible ⟨fun i hi ↦ hClq i (hDoorSub hi),
    (Finset.sum_le_sum_of_subset_of_nonneg hDoorSub fun i hi _ ↦
      Finset.sum_nonneg fun k _ ↦ (hBin i hi k).nonneg).trans hCov,
    fun i hi k ↦ hBin i (hDoorSub hi) k, fun ω hω ↦ ?_⟩
  rcases hScen ω (hSub hω) with ⟨hCap, hxAsg, hxDom, hBin0, hRLT⟩
  exact ⟨fun i hi ↦ hCap i (hDoorSub hi), hxAsg, hxDom, hBin0, hRLT⟩

end StripSubmodel

section StackSubmodel
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ j, Fintype (KStack j)] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Objective function of the Option 2 CD stack $c$-submodel. -/
noncomputable def stackClusterObj {C : Type*} (clusters : C → Finset Ω) (c : C)
    (dk : StackClusterDecision I J Ω KStack M N) : ℝ :=
  (∑ j ∈ P.clusterStackDoors (clusters c), ∑ k : KStack j, P.FStack j k * dk.β j k) +
    (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * (P.F0 * dk.β0 ω)) +
    (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
      ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        (1 / 2 : ℝ) * P.G ω m i n j * dk.v' ω m i n j)

lemma stackClusterObj_def {C : Type*} (clusters : C → Finset Ω) (c : C)
    (dk : StackClusterDecision I J Ω KStack M N) : P.stackClusterObj clusters c dk =
      (∑ j ∈ P.clusterStackDoors (clusters c), ∑ k : KStack j, P.FStack j k * dk.β j k) +
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * (P.F0 * dk.β0 ω)) +
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
          ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
            (1 / 2 : ℝ) * P.G ω m i n j * dk.v' ω m i n j) := rfl
@[simp, grind =] lemma stackClusterObj_apply {C : Type*} (clusters : C → Finset Ω) (c : C)
    (dk : StackClusterDecision I J Ω KStack M N) : P.stackClusterObj clusters c dk =
      (∑ j ∈ P.clusterStackDoors (clusters c), ∑ k : KStack j, P.FStack j k * dk.β j k) +
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω * (P.F0 * dk.β0 ω)) +
        (∑ ω ∈ clusters c, P.condScenarioWeight clusters c ω *
          ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
            (1 / 2 : ℝ) * P.G ω m i n j * dk.v' ω m i n j) := rfl

/-- Raw constraint system of the Option 2 CD stack $c$-submodel on scenario subset `S`. -/
def IsStackClusterRawFeasible (S : Finset Ω) (dk : StackClusterDecision I J Ω KStack M N) : Prop :=
  (∀ j ∈ P.clusterStackDoors S, ∑ k, dk.β j k ≤ 1) ∧
  (∑ j ∈ P.clusterStackDoors S, ∑ k, dk.β j k ≤ P.JBar) ∧
  (∀ j ∈ P.clusterStackDoors S, ∀ k, IsBinary (dk.β j k)) ∧ ∀ ω ∈ S,
    (∀ j ∈ P.clusterStackDoors S, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
        (Classical.decPred _) Finset.univ, P.outVolume ω n * dk.y ω n (some j) ≤
        (1 - P.DStack ω j) * ∑ k, P.R j k * dk.β j k) ∧
    (∀ n, dk.y ω n none ≤ dk.β0 ω ∧ ∑ j ∈ P.eligStackAug ω n, dk.y ω n j = 1) ∧
    ((∀ n, ∀ j ∈ P.eligStackAug ω n, IsBinary (dk.y ω n j)) ∧
      ∀ n, ∀ j ∉ P.eligStackAug ω n, dk.y ω n j = 0) ∧ IsBinary (dk.β0 ω) ∧
    (∀ m n, ∀ j ∈ P.eligStackAug ω n, ∑ i ∈ P.eligStripAug ω m, dk.v' ω m i n j = dk.y ω n j) ∧
    (∀ m, ∀ i ∈ P.eligStripAug ω m, ∀ n, ∀ j ∈ P.eligStackAug ω n,
      0 ≤ dk.v' ω m i n j ∧ dk.v' ω m i n j ≤ 1) ∧
    ∀ m i n j, ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → dk.v' ω m i n j = 0

lemma isStackClusterRawFeasible_def (S : Finset Ω) (dk : StackClusterDecision I J Ω KStack M N) :
    P.IsStackClusterRawFeasible S dk = ((∀ j ∈ P.clusterStackDoors S, ∑ k, dk.β j k ≤ 1) ∧
      (∑ j ∈ P.clusterStackDoors S, ∑ k, dk.β j k ≤ P.JBar) ∧
      (∀ j ∈ P.clusterStackDoors S, ∀ k, IsBinary (dk.β j k)) ∧ ∀ ω ∈ S,
        (∀ j ∈ P.clusterStackDoors S, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
            (Classical.decPred _) Finset.univ, P.outVolume ω n * dk.y ω n (some j) ≤
            (1 - P.DStack ω j) * ∑ k, P.R j k * dk.β j k) ∧
        (∀ n, dk.y ω n none ≤ dk.β0 ω ∧ ∑ j ∈ P.eligStackAug ω n, dk.y ω n j = 1) ∧
        ((∀ n, ∀ j ∈ P.eligStackAug ω n, IsBinary (dk.y ω n j)) ∧
          ∀ n, ∀ j ∉ P.eligStackAug ω n, dk.y ω n j = 0) ∧ IsBinary (dk.β0 ω) ∧
        (∀ m n, ∀ j ∈ P.eligStackAug ω n, ∑ i ∈ P.eligStripAug ω m, dk.v' ω m i n j = dk.y ω n j) ∧
        (∀ m, ∀ i ∈ P.eligStripAug ω m, ∀ n, ∀ j ∈ P.eligStackAug ω n,
          0 ≤ dk.v' ω m i n j ∧ dk.v' ω m i n j ≤ 1) ∧
        ∀ m i n j, ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → dk.v' ω m i n j = 0) :=
  rfl
@[simp, grind =] lemma isStackClusterRawFeasible_iff {S : Finset Ω}
    {dk : StackClusterDecision I J Ω KStack M N} : P.IsStackClusterRawFeasible S dk ↔
      (∀ j ∈ P.clusterStackDoors S, ∑ k, dk.β j k ≤ 1) ∧
      (∑ j ∈ P.clusterStackDoors S, ∑ k, dk.β j k ≤ P.JBar) ∧
      (∀ j ∈ P.clusterStackDoors S, ∀ k, IsBinary (dk.β j k)) ∧ ∀ ω ∈ S,
        (∀ j ∈ P.clusterStackDoors S, ∑ n ∈ @Finset.filter (N ω) (fun n ↦ j ∈ P.eligStack ω n)
            (Classical.decPred _) Finset.univ, P.outVolume ω n * dk.y ω n (some j) ≤
            (1 - P.DStack ω j) * ∑ k, P.R j k * dk.β j k) ∧
        (∀ n, dk.y ω n none ≤ dk.β0 ω ∧ ∑ j ∈ P.eligStackAug ω n, dk.y ω n j = 1) ∧
        ((∀ n, ∀ j ∈ P.eligStackAug ω n, IsBinary (dk.y ω n j)) ∧
          ∀ n, ∀ j ∉ P.eligStackAug ω n, dk.y ω n j = 0) ∧ IsBinary (dk.β0 ω) ∧
        (∀ m n, ∀ j ∈ P.eligStackAug ω n, ∑ i ∈ P.eligStripAug ω m, dk.v' ω m i n j = dk.y ω n j) ∧
        (∀ m, ∀ i ∈ P.eligStripAug ω m, ∀ n, ∀ j ∈ P.eligStackAug ω n,
          0 ≤ dk.v' ω m i n j ∧ dk.v' ω m i n j ≤ 1) ∧
        ∀ m i n j, ¬ (i ∈ P.eligStripAug ω m ∧ j ∈ P.eligStackAug ω n) → dk.v' ω m i n j = 0 :=
  Iff.rfl

/-- Normalized feasibility of `dk` for the Option 2 CD stack $c$-submodel on `S`. -/
def IsStackClusterFeasible (S : Finset Ω) (dk : StackClusterDecision I J Ω KStack M N) : Prop :=
  P.IsStackClusterRawFeasible S dk ∧ (∀ j ∉ P.clusterStackDoors S, ∀ k, dk.β j k = 0) ∧
  ∀ ω ∉ S, dk.β0 ω = 0 ∧ (∀ n j, dk.y ω n j = 0) ∧ ∀ m i n j, dk.v' ω m i n j = 0

lemma isStackClusterFeasible_def (S : Finset Ω) (dk : StackClusterDecision I J Ω KStack M N) :
    P.IsStackClusterFeasible S dk = (P.IsStackClusterRawFeasible S dk ∧
      (∀ j ∉ P.clusterStackDoors S, ∀ k, dk.β j k = 0) ∧
      ∀ ω ∉ S, dk.β0 ω = 0 ∧ (∀ n j, dk.y ω n j = 0) ∧ ∀ m i n j, dk.v' ω m i n j = 0) := rfl
@[simp, grind =] lemma isStackClusterFeasible_iff {S : Finset Ω}
    {dk : StackClusterDecision I J Ω KStack M N} : P.IsStackClusterFeasible S dk ↔
      P.IsStackClusterRawFeasible S dk ∧ (∀ j ∉ P.clusterStackDoors S, ∀ k, dk.β j k = 0) ∧
      ∀ ω ∉ S, dk.β0 ω = 0 ∧ (∀ n j, dk.y ω n j = 0) ∧ ∀ m i n j, dk.v' ω m i n j = 0 := Iff.rfl

/-- Normalized feasible set of the Option 2 CD stack $c$-submodel on scenario subset `S`. -/
def stackClusterFeasibleSet (S : Finset Ω) : Set (StackClusterDecision I J Ω KStack M N) :=
  {dk | P.IsStackClusterFeasible S dk}

lemma stackClusterFeasibleSet_def (S : Finset Ω) :
    P.stackClusterFeasibleSet S = {dk | P.IsStackClusterFeasible S dk} := rfl
@[simp, grind =] lemma mem_stackClusterFeasibleSet_iff {S : Finset Ω}
    {dk : StackClusterDecision I J Ω KStack M N} :
    dk ∈ P.stackClusterFeasibleSet S ↔ P.IsStackClusterFeasible S dk := Iff.rfl

private lemma dual_stripClusterObj {C : Type*} (clusters : C → Finset Ω) (c : C)
    (dk : StackClusterDecision I J Ω KStack M N) :
    P.dual.stripClusterObj clusters c dk.toStripDual = P.stackClusterObj clusters c dk := by
  rw [stripClusterObj_apply, stackClusterObj_apply]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun ω _ ↦ congrArg _ ?_)
  trans ∑ n : N ω, ∑ m : M ω, ∑ j ∈ P.eligStackAug ω n, ∑ i ∈ P.eligStripAug ω m,
      (1 / 2 : ℝ) * P.G ω m i n j * dk.v' ω m i n j
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    trans ∑ n : N ω, ∑ i ∈ P.eligStripAug ω m, ∑ j ∈ P.eligStackAug ω n,
        (1 / 2 : ℝ) * P.G ω m i n j * dk.v' ω m i n j
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm

private lemma dual_isStripClusterRawFeasible_iff {S : Finset Ω}
    {dk : StackClusterDecision I J Ω KStack M N} :
    P.dual.IsStripClusterRawFeasible S dk.toStripDual ↔ P.IsStackClusterRawFeasible S dk := by
  rw [isStripClusterRawFeasible_iff, isStackClusterRawFeasible_iff]
  exact and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun ω _ ↦
    and_congr_right' (and_congr_right' (and_congr_right' (and_congr_right' (and_congr forall_comm
      (and_congr ⟨fun h m i hi n j hj ↦ h n j hj m i hi, fun h n j hj m i hi ↦ h m i hi n j hj⟩
        ⟨fun h m i n j hn ↦ h n j m i (by rwa [and_comm]),
          fun h n j m i hn ↦ h m i n j (by rwa [and_comm])⟩))))))))

private lemma dual_isStripClusterFeasible_iff {S : Finset Ω}
    {dk : StackClusterDecision I J Ω KStack M N} :
    P.dual.IsStripClusterFeasible S dk.toStripDual ↔ P.IsStackClusterFeasible S dk := by
  rw [isStripClusterFeasible_iff, isStackClusterFeasible_iff, P.dual_isStripClusterRawFeasible_iff]
  exact and_congr_right' (and_congr_right' (forall₂_congr fun _ _ ↦ and_congr_right'
    (and_congr_right' ⟨fun h m i n j ↦ h n j m i, fun h n j m i ↦ h m i n j⟩)))

end StackSubmodel

section Option1ToOption2Projection
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]
  [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Exact Guignard half-split objective identity on any Option 1 / `LIP` decision `d`. -/
theorem stripClusterObj_add_stackClusterObj_toClusterDecision {C : Type*}
    (clusters : C → Finset Ω) (c : C) (d : LIPDecision I J Ω KStrip KStack M N) :
    P.stripClusterObj clusters c (toStripClusterDecision d) +
        P.stackClusterObj clusters c (toStackClusterDecision d) =
      P.cdOption1ClusterObj clusters c d := by
  simp only [stripClusterObj_apply, stackClusterObj_apply, cdOption1ClusterObj_apply,
    clusterFirstStageCost_apply, scenarioOutsourceCost_apply, scenarioLinearCost_apply,
    toStripClusterDecision_α, toStripClusterDecision_α0, toStripClusterDecision_v,
    toStackClusterDecision_β, toStackClusterDecision_β0, toStackClusterDecision_v',
    mul_add, Finset.sum_add_distrib]
  have hLin : ∀ ω : Ω, (∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        (1 / 2 : ℝ) * P.G ω m i n j * d.v ω m i n j) =
      (1 / 2 : ℝ) * ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        P.G ω m i n j * d.v ω m i n j := fun _ ↦ by simp only [mul_assoc, ← Finset.mul_sum]
  simp_rw [hLin, mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum]; ring

/-- Projecting a normalized Option 1 cluster-feasible decision `d` onto `toStripClusterDecision d`
yields a normalized strip-cluster feasible decision. -/
theorem IsCDOption1ClusterFeasible.toStripCluster_feasible
    {P : CrossDockProblem I J Ω KStrip KStack M N} {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterFeasible S d) :
    P.IsStripClusterFeasible S (toStripClusterDecision d) := by
  rw [isCDOption1ClusterFeasible_iff, isCDOption1ClusterRawFeasible_iff] at h
  rcases h with ⟨⟨hSClq, hSCov, hSBin, _, _, _, hScen⟩, hαOut, _, hOutScen⟩
  refine ⟨⟨hSClq, hSCov, hSBin, fun ω hω ↦ ?_⟩, hαOut, fun ω hω ↦ ?_⟩
  · rcases hScen ω hω with ⟨hCapS, hxAsg, hxDom, _, _, _, ⟨hBinα0, _⟩, hRLT⟩
    rw [isScenarioRLTFeasible_iff] at hRLT
    exact ⟨hCapS, hxAsg, hxDom, hBinα0, hRLT.1, hRLT.2.2.1, hRLT.2.2.2⟩
  · rcases hOutScen ω hω with ⟨hα0, _, hx0, _, hv0⟩; exact ⟨hα0, hx0, hv0⟩

/-- Projecting a normalized Option 1 cluster-feasible decision `d` onto `toStackClusterDecision d`
yields a normalized stack-cluster feasible decision. -/
theorem IsCDOption1ClusterFeasible.toStackCluster_feasible
    {P : CrossDockProblem I J Ω KStrip KStack M N} {S : Finset Ω}
    {d : LIPDecision I J Ω KStrip KStack M N} (h : P.IsCDOption1ClusterFeasible S d) :
    P.IsStackClusterFeasible S (toStackClusterDecision d) := by
  rw [isCDOption1ClusterFeasible_iff, isCDOption1ClusterRawFeasible_iff] at h
  rcases h with ⟨⟨_, _, _, hKClq, hKCov, hKBin, hScen⟩, _, hβOut, hOutScen⟩
  refine ⟨⟨hKClq, hKCov, hKBin, fun ω hω ↦ ?_⟩, hβOut, fun ω hω ↦ ?_⟩
  · rcases hScen ω hω with ⟨_, _, _, hCapK, hyAsg, hyDom, ⟨_, hBinβ0⟩, hRLT⟩
    rw [isScenarioRLTFeasible_iff] at hRLT
    exact ⟨hCapK, hyAsg, hyDom, hBinβ0, hRLT.2.1, hRLT.2.2.1, hRLT.2.2.2⟩
  · rcases hOutScen ω hω with ⟨_, hβ0, _, hy0, hv0⟩; exact ⟨hβ0, hy0, hv0⟩

end Option1ToOption2Projection

/-! ### 2. Guignard vertex tightening, boundedness below, and optimal attainment -/

section GuignardVertexTightening
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)

section EligibleMatrices
variable [Fintype I] [Fintype J] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Eligible-door handling cost matrix for origin-destination pair `(m, n)` in scenario `ω`. -/
noncomputable def eligCostMatrix (ω : Ω) (m : M ω) (n : N ω) :
    Matrix ↥(P.eligStripAug ω m) ↥(P.eligStackAug ω n) ℝ :=
  Matrix.of fun i j ↦ P.G ω m i.1 n j.1

lemma eligCostMatrix_def (ω : Ω) (m : M ω) (n : N ω) :
    P.eligCostMatrix ω m n = Matrix.of fun i j ↦ P.G ω m i.1 n j.1 := rfl
@[simp, grind =] lemma eligCostMatrix_apply (ω : Ω) (m : M ω) (n : N ω)
    (i : ↥(P.eligStripAug ω m)) (j : ↥(P.eligStackAug ω n)) :
    P.eligCostMatrix ω m n i j = P.G ω m i.1 n j.1 := rfl

/-- Eligible-door RLT1 variable submatrix for origin-destination pair `(m, n)` in scenario `ω`. -/
noncomputable def eligPairMatrix (ω : Ω) (m : M ω) (n : N ω)
    (vω : M ω → Option I → N ω → Option J → ℝ) :
    Matrix ↥(P.eligStripAug ω m) ↥(P.eligStackAug ω n) ℝ :=
  Matrix.of fun i j ↦ vω m i.1 n j.1

lemma eligPairMatrix_def (ω : Ω) (m : M ω) (n : N ω) (vω : M ω → Option I → N ω → Option J → ℝ) :
    P.eligPairMatrix ω m n vω = Matrix.of fun i j ↦ vω m i.1 n j.1 := rfl
@[simp, grind =] lemma eligPairMatrix_apply (ω : Ω) (m : M ω) (n : N ω)
    (vω : M ω → Option I → N ω → Option J → ℝ)
    (i : ↥(P.eligStripAug ω m)) (j : ↥(P.eligStackAug ω n)) :
    P.eligPairMatrix ω m n vω i j = vω m i.1 n j.1 := rfl

/-- Closed-form Guignard row-relaxation vertex tightening of a strip-cluster decision `ds` on `S`,
replacing `ds.v` on each eligible submatrix by `Optimization.rowMinMatrix`. -/
noncomputable def tightenStripDecision (S : Finset Ω)
    (ds : StripClusterDecision I J Ω KStrip M N) : StripClusterDecision I J Ω KStrip M N where
  α := ds.α
  α0 := ds.α0
  x := ds.x
  v ω m i n j :=
    have _ : Nonempty ↥(P.eligStackAug ω n) := ⟨⟨none, P.none_mem_eligStackAug ω n⟩⟩
    @ite ℝ (ω ∈ S) (Classical.propDecidable _)
      (@dite ℝ (i ∈ P.eligStripAug ω m) (Classical.propDecidable _)
        (fun hi ↦ @dite ℝ (j ∈ P.eligStackAug ω n) (Classical.propDecidable _)
          (fun hj ↦ Optimization.rowMinMatrix (P.eligCostMatrix ω m n)
            (fun i' ↦ ds.x ω m i'.1) ⟨i, hi⟩ ⟨j, hj⟩) (fun _ ↦ 0)) (fun _ ↦ 0)) 0

/-- Closed-form Guignard column-relaxation vertex tightening of a stack-cluster decision `dk` on
`S`, replacing `dk.v'` on each eligible submatrix by `Optimization.colMinMatrix`. -/
noncomputable def tightenStackDecision (S : Finset Ω)
    (dk : StackClusterDecision I J Ω KStack M N) : StackClusterDecision I J Ω KStack M N where
  β := dk.β
  β0 := dk.β0
  y := dk.y
  v' ω m i n j :=
    have _ : Nonempty ↥(P.eligStripAug ω m) := ⟨⟨none, P.none_mem_eligStripAug ω m⟩⟩
    @ite ℝ (ω ∈ S) (Classical.propDecidable _)
      (@dite ℝ (i ∈ P.eligStripAug ω m) (Classical.propDecidable _)
        (fun hi ↦ @dite ℝ (j ∈ P.eligStackAug ω n) (Classical.propDecidable _)
          (fun hj ↦ Optimization.colMinMatrix (P.eligCostMatrix ω m n)
            (fun j' ↦ dk.y ω n j'.1) ⟨i, hi⟩ ⟨j, hj⟩) (fun _ ↦ 0)) (fun _ ↦ 0)) 0

private lemma toStripDual_tightenStackDecision (S : Finset Ω)
    (dk : StackClusterDecision I J Ω KStack M N) :
    (P.tightenStackDecision S dk).toStripDual = P.dual.tightenStripDecision S dk.toStripDual := by
  ext ω n j m i
  · rfl
  · rfl
  · rfl
  · by_cases hω : ω ∈ S <;> by_cases hi : i ∈ P.eligStripAug ω m <;>
      by_cases hj : j ∈ P.eligStackAug ω n
    · have hj' : j ∈ P.dual.eligStripAug ω n := hj
      have hi' : i ∈ P.dual.eligStackAug ω m := hi
      simp only [tightenStackDecision, tightenStripDecision, StackClusterDecision.toStripDual,
        Optimization.colMinMatrix_def, hω, hi, hj, hj', hi', ↓reduceIte, ↓reduceDIte]
      rfl
    all_goals
      have hj' : j ∈ P.dual.eligStripAug ω n ↔ j ∈ P.eligStackAug ω n := Iff.rfl
      have hi' : i ∈ P.dual.eligStackAug ω m ↔ i ∈ P.eligStripAug ω m := Iff.rfl
      simp [tightenStackDecision, tightenStripDecision, StackClusterDecision.toStripDual,
        hω, hi, hj, hj', hi']

end EligibleMatrices

private lemma neg_abs_le_mul_of_unitInterval {c z : ℝ} (hz : 0 ≤ z ∧ z ≤ 1) : -|c| ≤ c * z := by
  rcases le_total 0 c with hc | hc
  · exact (neg_nonpos.mpr (abs_nonneg c)).trans (mul_nonneg hc hz.1)
  · rw [abs_of_nonpos hc, neg_neg]
    linarith [mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hz.2)]

section StripAttainment
variable [Fintype I] [Fintype J] [∀ i, Fintype (KStrip i)] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Nonemptiness of `P.stripClusterFeasibleSet S` whenever $0 \le \overline{I}$. -/
theorem stripClusterFeasibleSet_nonempty (S : Finset Ω) (hIBar : 0 ≤ P.IBar) :
    (P.stripClusterFeasibleSet S).Nonempty := by
  let ds₀ : StripClusterDecision I J Ω KStrip M N :=
    { α := fun _ _ ↦ 0, α0 := fun ω ↦ @ite ℝ (ω ∈ S) (Classical.propDecidable _) 1 0
      x := fun ω _ i ↦ @ite ℝ (ω ∈ S ∧ i = none) (Classical.propDecidable _) 1 0
      v := fun ω _ i _ j ↦ @ite ℝ (ω ∈ S ∧ i = none ∧ j = none) (Classical.propDecidable _) 1 0 }
  refine ⟨ds₀, ⟨⟨fun _ _ ↦ by simp [ds₀], by simpa [ds₀] using hIBar, fun _ _ _ ↦ by simp [ds₀],
    fun ω hω ↦ ?_⟩, fun _ _ _ ↦ rfl, fun _ hω ↦ by simp [ds₀, hω]⟩⟩
  refine ⟨fun _ _ ↦ by simp [ds₀], fun m ↦ ⟨by simp [ds₀, hω], by rw [P.sum_eligStripAug]; simp [
      ds₀, hω]⟩, ⟨fun _ i _ ↦ by by_cases h0 : i = none <;> simp [ds₀, hω, h0], fun m i hi ↦ ?_⟩,
    by simp [ds₀, hω], fun m n i _ ↦ ?_, fun _ i _ _ j _ ↦ by
      by_cases h0 : i = none ∧ j = none <;> simp [ds₀, hω, h0], fun m i n j hNot ↦ ?_⟩
  · have hne : i ≠ none := fun h0 ↦ hi (h0 ▸ P.none_mem_eligStripAug ω m); simp [ds₀, hne]
  · rw [P.sum_eligStackAug]; by_cases h0 : i = none <;> simp [ds₀, hω, h0]
  · have hne : ¬ (i = none ∧ j = none) := fun ⟨hi0, hj0⟩ ↦
      hNot ⟨hi0 ▸ P.none_mem_eligStripAug ω m, hj0 ▸ P.none_mem_eligStackAug ω n⟩
    simp [ds₀, hω, hne]

/-- Vertex tightening preserves normalized strip-cluster feasibility and produces a binary `v`
array while never increasing `P.stripClusterObj` under nonnegative cluster scenario weights. -/
theorem IsStripClusterFeasible.tightenStripDecision_spec
    {P : CrossDockProblem I J Ω KStrip KStack M N} {C : Type*} {clusters : C → Finset Ω} {c : C}
    {ds : StripClusterDecision I J Ω KStrip M N} (h : P.IsStripClusterFeasible (clusters c) ds) :
    P.IsStripClusterFeasible (clusters c) (P.tightenStripDecision (clusters c) ds) ∧
      (∀ ω m i n j, IsBinary ((P.tightenStripDecision (clusters c) ds).v ω m i n j)) ∧
      ((∀ ω ∈ clusters c, 0 ≤ P.w ω) →
        P.stripClusterObj clusters c (P.tightenStripDecision (clusters c) ds) ≤
          P.stripClusterObj clusters c ds) := by
  rcases h with ⟨⟨hClq, hCov, hBin, hScen⟩, hαOut, hOutScen⟩
  have hxBin : ∀ {ω : Ω}, ω ∈ clusters c → ∀ m : M ω,
      Optimization.IsBinaryVec (fun i' : ↥(P.eligStripAug ω m) ↦ ds.x ω m i'.1) :=
    fun hω m ↦ Optimization.isBinaryVec_iff.mpr fun i' ↦ (hScen _ hω).2.2.1.1 m i'.1 i'.2
  have hMat : ∀ {ω : Ω}, ω ∈ clusters c → ∀ (m : M ω) (n : N ω),
      have _ : Nonempty ↥(P.eligStackAug ω n) := ⟨⟨none, P.none_mem_eligStackAug ω n⟩⟩
      P.eligPairMatrix ω m n ((P.tightenStripDecision (clusters c) ds).v ω) =
        Optimization.rowMinMatrix (P.eligCostMatrix ω m n) (fun i' ↦ ds.x ω m i'.1) :=
    fun hω _ _ ↦ by ext i' j'; simp [tightenStripDecision, hω]
  refine ⟨⟨⟨hClq, hCov, hBin, fun ω hω ↦ ?_⟩, hαOut, fun ω hω ↦ ⟨(hOutScen ω hω).1,
    (hOutScen ω hω).2.1, fun _ _ _ _ ↦ by simp [tightenStripDecision, hω]⟩⟩,
    fun ω m i n j ↦ ?_, fun hw ↦ ?_⟩
  · rcases hScen ω hω with ⟨hCap, hxAsg, hxDom, hBin0, _⟩
    refine ⟨hCap, hxAsg, hxDom, hBin0, fun m n i hi ↦ ?_, fun m i hi n j hj ↦ ?_,
      fun m i n j hNot ↦ ?_⟩
    · have _ : Nonempty ↥(P.eligStackAug ω n) := ⟨⟨none, P.none_mem_eligStackAug ω n⟩⟩
      have hRow := congr_fun (Optimization.rowSum_rowMinMatrix (P.eligCostMatrix ω m n)
        (fun i' ↦ ds.x ω m i'.1)) ⟨i, hi⟩
      rw [PaperLib.UnitCommitment.rowSum_apply, ← hMat hω m n] at hRow
      simp only [eligPairMatrix_apply] at hRow
      rwa [Finset.sum_coe_sort (P.eligStackAug ω n)
        (fun x ↦ (P.tightenStripDecision (clusters c) ds).v ω m i n x)] at hRow
    · have _ : Nonempty ↥(P.eligStackAug ω n) := ⟨⟨none, P.none_mem_eligStackAug ω n⟩⟩
      simpa [tightenStripDecision, hω, hi, hj] using
        (PaperLib.UnitCommitment.isUnitBoxMatrix_iff _).mp
        (Optimization.isUnitBoxMatrix_rowMinMatrix (P.eligCostMatrix ω m n)
          (hxBin hω m).isUnitIntervalVec) ⟨i, hi⟩ ⟨j, hj⟩
    · by_cases hi : i ∈ P.eligStripAug ω m
      · have hj : j ∉ P.eligStackAug ω n := fun hj ↦ hNot ⟨hi, hj⟩
        simp [tightenStripDecision, hω, hi, hj]
      · simp [tightenStripDecision, hω, hi]
  · by_cases hω : ω ∈ clusters c <;> by_cases hi : i ∈ P.eligStripAug ω m <;>
      by_cases hj : j ∈ P.eligStackAug ω n
    · have _ : Nonempty ↥(P.eligStackAug ω n) := ⟨⟨none, P.none_mem_eligStackAug ω n⟩⟩
      simpa [tightenStripDecision, hω, hi, hj] using (isBinary_iff _).mpr
        ((PaperLib.UnitCommitment.isBinaryMatrix_iff _).mp (Optimization.isBinaryMatrix_rowMinMatrix
          (P.eligCostMatrix ω m n) (hxBin hω m)) ⟨i, hi⟩ ⟨j, hj⟩)
    all_goals simp [tightenStripDecision, hω, hi, hj]
  · have hSum : ∀ (ω : Ω) (vω : M ω → Option I → N ω → Option J → ℝ),
        (∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
            (1 / 2 : ℝ) * P.G ω m i n j * vω m i n j) =
          ∑ m : M ω, ∑ n : N ω, Optimization.bilinearSum ((1 / 2 : ℝ) • P.eligCostMatrix ω m n)
            (P.eligPairMatrix ω m n vω) := fun ω vω ↦ by
      refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Optimization.bilinearSum_apply, ← Finset.sum_coe_sort (P.eligStripAug ω m)]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [← Finset.sum_coe_sort (P.eligStackAug ω n)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]
    simp only [stripClusterObj_apply]
    have hSame : (P.tightenStripDecision (clusters c) ds).α = ds.α ∧
        (P.tightenStripDecision (clusters c) ds).α0 = ds.α0 := ⟨rfl, rfl⟩
    rw [hSame.1, hSame.2]
    refine add_le_add le_rfl (Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left ?_
      (by rw [condScenarioWeight_def]; exact Optimization.condScenarioWeight_nonneg hw (hw ω hω)))
    rw [hSum, hSum]
    refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun n _ ↦ ?_
    have _ : Nonempty ↥(P.eligStackAug ω n) := ⟨⟨none, P.none_mem_eligStackAug ω n⟩⟩
    rw [hMat hω m n]
    refine Optimization.bilinearSum_rowMinMatrix_le (by norm_num) (P.eligCostMatrix ω m n) ?_
    rw [Optimization.isRLTRowRelaxed_iff, PaperLib.UnitCommitment.isUnitBoxMatrix_iff]
    refine ⟨fun i' j' ↦ (hScen ω hω).2.2.2.2.2.1 m i'.1 i'.2 n j'.1 j'.2, ?_⟩
    ext i'; rw [PaperLib.UnitCommitment.rowSum_apply]; simp only [eligPairMatrix_apply]
    rw [Finset.sum_coe_sort (P.eligStackAug ω n) (fun x ↦ ds.v ω m i'.1 n x)]
    exact (hScen ω hω).2.2.2.2.1 m n i'.1 i'.2

/-- Optimal value $\underline{z}_{strip}^c$ of the Option 2 CD strip $c$-submodel on cluster `c`. -/
noncomputable def stripClusterOptVal {C : Type*} (clusters : C → Finset Ω) (c : C) : ℝ :=
  sInf (P.stripClusterObj clusters c '' P.stripClusterFeasibleSet (clusters c))

lemma stripClusterOptVal_def {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.stripClusterOptVal clusters c =
      sInf (P.stripClusterObj clusters c '' P.stripClusterFeasibleSet (clusters c)) := rfl
@[simp, grind =] lemma stripClusterOptVal_apply {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.stripClusterOptVal clusters c =
      sInf (P.stripClusterObj clusters c '' P.stripClusterFeasibleSet (clusters c)) := rfl

/-- `P.stripClusterOptVal clusters c` equals the infimum over `{ds | P.IsStripClusterRawFeasible
(clusters c) ds}`. -/
theorem stripClusterOptVal_eq_raw_sInf {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.stripClusterOptVal clusters c =
      sInf (P.stripClusterObj clusters c ''
        {ds | P.IsStripClusterRawFeasible (clusters c) ds}) := by
  rw [stripClusterOptVal_apply]
  refine congrArg sInf (Set.ext fun _ ↦ ⟨fun ⟨ds, hds, hEq⟩ ↦ ⟨ds, hds.1, hEq⟩, ?_⟩)
  rintro ⟨ds, hds, rfl⟩
  exact ⟨P.maskStrip (clusters c) ds, hds.maskStrip_feasible,
    P.stripClusterObj_maskStrip clusters c ds⟩

/-- Unconditional boundedness below of the Option 2 CD strip $c$-submodel objective image. -/
theorem bddBelow_stripCluster_image {C : Type*} (clusters : C → Finset Ω) (c : C) :
    BddBelow (P.stripClusterObj clusters c '' P.stripClusterFeasibleSet (clusters c)) := by
  refine ⟨(∑ i ∈ P.clusterStripDoors (clusters c), ∑ k : KStrip i, -|P.FStrip i k|) +
      (∑ ω ∈ clusters c, -|P.condScenarioWeight clusters c ω * P.F0|) +
      (∑ ω ∈ clusters c, ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
        -|P.condScenarioWeight clusters c ω * ((1 / 2 : ℝ) * P.G ω m i n j)|), ?_⟩
  rintro _ ⟨ds, ⟨⟨_, _, hBin, hScen⟩, _, _⟩, rfl⟩; rw [stripClusterObj_apply]
  refine add_le_add (add_le_add
    (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k _ ↦
      neg_abs_le_mul_of_unitInterval (hBin i hi k).mem_Icc)
    (Finset.sum_le_sum fun ω hω ↦ by
      have hEq : P.condScenarioWeight clusters c ω * (P.F0 * ds.α0 ω) =
          (P.condScenarioWeight clusters c ω * P.F0) * ds.α0 ω := by ring
      rw [hEq]; exact neg_abs_le_mul_of_unitInterval (hScen ω hω).2.2.2.1.mem_Icc))
    (Finset.sum_le_sum fun ω hω ↦ ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i hi ↦
    Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hEq : P.condScenarioWeight clusters c ω * ((1 / 2 : ℝ) * P.G ω m i n j * ds.v ω m i n j) =
      (P.condScenarioWeight clusters c ω * ((1 / 2 : ℝ) * P.G ω m i n j)) * ds.v ω m i n j := by
    ring
  rw [hEq]; exact neg_abs_le_mul_of_unitInterval ((hScen ω hω).2.2.2.2.2.1 m i hi n j hj)

/-- Normalized strip-cluster feasible decisions achieve objective at least
$\underline{z}_{strip}^c$. -/
theorem stripClusterOptVal_le_obj {C : Type*} {clusters : C → Finset Ω} {c : C}
    {ds : StripClusterDecision I J Ω KStrip M N}
    (hds : P.IsStripClusterFeasible (clusters c) ds) :
    P.stripClusterOptVal clusters c ≤ P.stripClusterObj clusters c ds :=
  csInf_le (P.bddBelow_stripCluster_image clusters c) ⟨ds, hds, rfl⟩

/-- Attainment of $\underline{z}_{strip}^c$ at a binary-`v` strip-cluster solution whenever
$0 \le \overline{I}$ and scenario weights on `clusters c` are nonnegative. -/
theorem exists_stripCluster_optimal {C : Type*} (clusters : C → Finset Ω) (c : C)
    (hIBar : 0 ≤ P.IBar) (hw : ∀ ω ∈ clusters c, 0 ≤ P.w ω) :
    ∃ ds : StripClusterDecision I J Ω KStrip M N,
      P.IsStripClusterFeasible (clusters c) ds ∧
      (∀ ω m i n j, IsBinary (ds.v ω m i n j)) ∧
      IsMinOn (P.stripClusterObj clusters c) (P.stripClusterFeasibleSet (clusters c)) ds ∧
      P.stripClusterObj clusters c ds = P.stripClusterOptVal clusters c := by
  classical
  let S := clusters c
  let B := ({0, 1} : Set ℝ)
  have : Finite B := ((Set.finite_singleton (1 : ℝ)).insert 0).to_subtype
  let toDec : (((i : I) → KStrip i → B) × ((ω : {ω // ω ∈ S}) → B × (M ω.1 → Option I → B) ×
      (M ω.1 → Option I → N ω.1 → Option J → B))) → StripClusterDecision I J Ω KStrip M N :=
    fun u ↦ { α := fun i k ↦ (u.1 i k).1
              α0 := fun ω ↦ if hω : ω ∈ S then (u.2 ⟨ω, hω⟩).1.1 else 0
              x := fun ω m i ↦ if hω : ω ∈ S then ((u.2 ⟨ω, hω⟩).2.1 m i).1 else 0
              v := fun ω m i n j ↦ if hω : ω ∈ S then ((u.2 ⟨ω, hω⟩).2.2 m i n j).1 else 0 }
  have hFin : {ds ∈ P.stripClusterFeasibleSet S | ∀ ω m i n j, IsBinary (ds.v ω m i n j)}.Finite :=
    (Set.finite_range toDec).subset fun ds ⟨hds, hvBin⟩ ↦ by
      have mB : ∀ {r : ℝ}, IsBinary r → r ∈ B := fun hr ↦ by rcases hr with rfl | rfl <;> simp [B]
      refine ⟨(fun i k ↦ ⟨ds.α i k, mB (if hi : i ∈ P.clusterStripDoors S then hds.1.2.2.1 i hi k
          else (hds.2.1 i hi k).symm ▸ isBinary_zero)⟩,
        fun ω ↦ (⟨ds.α0 ω.1, mB (hds.1.2.2.2 ω.1 ω.2).2.2.2.1⟩,
          fun m i ↦ ⟨ds.x ω.1 m i, mB (if hi : i ∈ P.eligStripAug ω.1 m then
            (hds.1.2.2.2 ω.1 ω.2).2.2.1.1 m i hi
            else ((hds.1.2.2.2 ω.1 ω.2).2.2.1.2 m i hi).symm ▸ isBinary_zero)⟩,
          fun m i n j ↦ ⟨ds.v ω.1 m i n j, mB (hvBin ω.1 m i n j)⟩)), ?_⟩
      ext ω m i n j <;> (try rfl) <;> (by_cases hω : ω ∈ S <;> simp [toDec, hω, (hds.2.2 ω)])
  rcases P.stripClusterFeasibleSet_nonempty S hIBar with ⟨ds₀, hds₀⟩
  have hSpec₀ := hds₀.tightenStripDecision_spec (clusters := clusters) (c := c)
  obtain ⟨ds, hdsS, hMinB⟩ := Finset.exists_min_image hFin.toFinset (P.stripClusterObj clusters c)
    ⟨P.tightenStripDecision S ds₀, hFin.mem_toFinset.mpr ⟨hSpec₀.1, hSpec₀.2.1⟩⟩
  rcases hFin.mem_toFinset.mp hdsS with ⟨hdsFeas, hdsBin⟩
  have hMin : IsMinOn (P.stripClusterObj clusters c) (P.stripClusterFeasibleSet S) ds :=
    fun ds' hds' ↦ let hS' := hds'.tightenStripDecision_spec (clusters := clusters) (c := c)
      (hMinB _ (hFin.mem_toFinset.mpr ⟨hS'.1, hS'.2.1⟩)).trans (hS'.2.2 hw)
  exact ⟨ds, hdsFeas, hdsBin, hMin,
    (PaperLib.Optimization.sInf_eq_value_of_isMinOn hMin hdsFeas).symm⟩

end StripAttainment

section StackAttainment
variable [Fintype I] [Fintype J] [∀ j, Fintype (KStack j)] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

/-- Nonemptiness of `P.stackClusterFeasibleSet S` whenever $0 \le \overline{J}$. -/
theorem stackClusterFeasibleSet_nonempty (S : Finset Ω) (hJBar : 0 ≤ P.JBar) :
    (P.stackClusterFeasibleSet S).Nonempty :=
  let ⟨ds, hds⟩ := P.dual.stripClusterFeasibleSet_nonempty S hJBar
  ⟨ds.ofStackDual, P.dual_isStripClusterFeasible_iff.mp hds⟩

/-- Vertex tightening preserves normalized stack-cluster feasibility and produces a binary `v'`
array while never increasing `P.stackClusterObj` under nonnegative cluster scenario weights. -/
theorem IsStackClusterFeasible.tightenStackDecision_spec
    {P : CrossDockProblem I J Ω KStrip KStack M N} {C : Type*} {clusters : C → Finset Ω} {c : C}
    {dk : StackClusterDecision I J Ω KStack M N} (h : P.IsStackClusterFeasible (clusters c) dk) :
    P.IsStackClusterFeasible (clusters c) (P.tightenStackDecision (clusters c) dk) ∧
      (∀ ω m i n j, IsBinary ((P.tightenStackDecision (clusters c) dk).v' ω m i n j)) ∧
      ((∀ ω ∈ clusters c, 0 ≤ P.w ω) →
        P.stackClusterObj clusters c (P.tightenStackDecision (clusters c) dk) ≤
          P.stackClusterObj clusters c dk) := by
  have hDual := (P.dual_isStripClusterFeasible_iff.mpr h).tightenStripDecision_spec
    (clusters := clusters) (c := c)
  rw [← P.toStripDual_tightenStackDecision] at hDual
  exact ⟨P.dual_isStripClusterFeasible_iff.mp hDual.1, fun ω m i n j ↦ hDual.2.1 ω n j m i,
    fun hw ↦ by simpa only [P.dual_stripClusterObj] using hDual.2.2 hw⟩

/-- Optimal value $\underline{z}_{stack}^c$ of the Option 2 CD stack $c$-submodel on cluster `c`. -/
noncomputable def stackClusterOptVal {C : Type*} (clusters : C → Finset Ω) (c : C) : ℝ :=
  sInf (P.stackClusterObj clusters c '' P.stackClusterFeasibleSet (clusters c))

lemma stackClusterOptVal_def {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.stackClusterOptVal clusters c =
      sInf (P.stackClusterObj clusters c '' P.stackClusterFeasibleSet (clusters c)) := rfl
@[simp, grind =] lemma stackClusterOptVal_apply {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.stackClusterOptVal clusters c =
      sInf (P.stackClusterObj clusters c '' P.stackClusterFeasibleSet (clusters c)) := rfl

private lemma dual_stripClusterObj_image {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.dual.stripClusterObj clusters c '' P.dual.stripClusterFeasibleSet (clusters c) =
      P.stackClusterObj clusters c '' P.stackClusterFeasibleSet (clusters c) :=
  Set.ext fun _ ↦ ⟨fun ⟨ds, hds, hEq⟩ ↦ ⟨ds.ofStackDual, P.dual_isStripClusterFeasible_iff.mp hds,
      (P.dual_stripClusterObj clusters c ds.ofStackDual).symm.trans hEq⟩,
    fun ⟨dk, hdk, hEq⟩ ↦ ⟨dk.toStripDual, P.dual_isStripClusterFeasible_iff.mpr hdk,
      (P.dual_stripClusterObj clusters c dk).trans hEq⟩⟩

private lemma dual_stripClusterOptVal {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.dual.stripClusterOptVal clusters c = P.stackClusterOptVal clusters c := by
  rw [stripClusterOptVal_apply, stackClusterOptVal_apply, P.dual_stripClusterObj_image]

/-- `P.stackClusterOptVal clusters c` equals the infimum over `{dk | P.IsStackClusterRawFeasible
(clusters c) dk}`. -/
theorem stackClusterOptVal_eq_raw_sInf {C : Type*} (clusters : C → Finset Ω) (c : C) :
    P.stackClusterOptVal clusters c =
      sInf (P.stackClusterObj clusters c ''
        {dk | P.IsStackClusterRawFeasible (clusters c) dk}) := by
  rw [← P.dual_stripClusterOptVal, P.dual.stripClusterOptVal_eq_raw_sInf]
  exact congrArg sInf (Set.ext fun _ ↦
    ⟨fun ⟨ds, hds, hEq⟩ ↦ ⟨ds.ofStackDual, P.dual_isStripClusterRawFeasible_iff.mp hds,
        (P.dual_stripClusterObj clusters c ds.ofStackDual).symm.trans hEq⟩,
      fun ⟨dk, hdk, hEq⟩ ↦ ⟨dk.toStripDual, P.dual_isStripClusterRawFeasible_iff.mpr hdk,
        (P.dual_stripClusterObj clusters c dk).trans hEq⟩⟩)

/-- Unconditional boundedness below of the Option 2 CD stack $c$-submodel objective image. -/
theorem bddBelow_stackCluster_image {C : Type*} (clusters : C → Finset Ω) (c : C) :
    BddBelow (P.stackClusterObj clusters c '' P.stackClusterFeasibleSet (clusters c)) := by
  rw [← P.dual_stripClusterObj_image]; exact P.dual.bddBelow_stripCluster_image clusters c

/-- Normalized stack-cluster feasible decisions achieve objective at least
$\underline{z}_{stack}^c$. -/
theorem stackClusterOptVal_le_obj {C : Type*} {clusters : C → Finset Ω} {c : C}
    {dk : StackClusterDecision I J Ω KStack M N}
    (hdk : P.IsStackClusterFeasible (clusters c) dk) :
    P.stackClusterOptVal clusters c ≤ P.stackClusterObj clusters c dk :=
  csInf_le (P.bddBelow_stackCluster_image clusters c) ⟨dk, hdk, rfl⟩

/-- Attainment of $\underline{z}_{stack}^c$ at a binary-`v'` stack-cluster solution whenever
$0 \le \overline{J}$ and scenario weights on `clusters c` are nonnegative. -/
theorem exists_stackCluster_optimal {C : Type*} (clusters : C → Finset Ω) (c : C)
    (hJBar : 0 ≤ P.JBar) (hw : ∀ ω ∈ clusters c, 0 ≤ P.w ω) :
    ∃ dk : StackClusterDecision I J Ω KStack M N,
      P.IsStackClusterFeasible (clusters c) dk ∧
      (∀ ω m i n j, IsBinary (dk.v' ω m i n j)) ∧
      IsMinOn (P.stackClusterObj clusters c) (P.stackClusterFeasibleSet (clusters c)) dk ∧
      P.stackClusterObj clusters c dk = P.stackClusterOptVal clusters c := by
  obtain ⟨ds, hds, hBin, hMin, hVal⟩ := P.dual.exists_stripCluster_optimal clusters c hJBar hw
  refine ⟨ds.ofStackDual, P.dual_isStripClusterFeasible_iff.mp hds,
    fun ω m i n j ↦ hBin ω n j m i, isMinOn_iff.mpr fun dk' hdk' ↦ ?_, ?_⟩
  · have hLe := isMinOn_iff.mp hMin dk'.toStripDual (P.dual_isStripClusterFeasible_iff.mpr hdk')
    change P.dual.stripClusterObj clusters c ds.ofStackDual.toStripDual ≤ _ at hLe
    rwa [P.dual_stripClusterObj, P.dual_stripClusterObj] at hLe
  · change P.dual.stripClusterObj clusters c ds.ofStackDual.toStripDual = _ at hVal
    rw [← P.dual_stripClusterObj, ← P.dual_stripClusterOptVal]; exact hVal

end StackAttainment
end GuignardVertexTightening

/-! ### 3. Option 2 dominance, lower bound, refinement, and best-of-two -/

section Option2Bounds
variable {I J Ω : Type*} {KStrip : I → Type*} {KStack : J → Type*} {M N : Ω → Type*}
variable (P : CrossDockProblem I J Ω KStrip KStack M N)
variable [Fintype I] [Fintype J] [∀ ω, Fintype (M ω)] [∀ ω, Fintype (N ω)]

private lemma stripClusterLB_refinement_le [∀ i, Fintype (KStrip i)] {C₁ C₂ : Type*}
    [Fintype C₁] [Fintype C₂] {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω}
    {refMap : C₁ → C₂} (hwNonneg : ∀ ω : Ω, 0 ≤ P.w ω) (hFStrip : ∀ i k, 0 ≤ P.FStrip i k)
    (hPart₁ : Optimization.IsScenarioDisjointCover clusters₁)
    (hPart₂ : Optimization.IsScenarioDisjointCover clusters₂)
    (hRef : Optimization.IsScenarioRefinement clusters₁ clusters₂ refMap) (hIBar : 0 ≤ P.IBar) :
    ∑ c₁ : C₁, P.clusterWeight clusters₁ c₁ * P.stripClusterOptVal clusters₁ c₁ ≤
      ∑ c₂ : C₂, P.clusterWeight clusters₂ c₂ * P.stripClusterOptVal clusters₂ c₂ := by
  rw [← (Optimization.isScenarioDisjointCover_fiberClusters refMap).sum_clusters_eq_sum_univ
    (fun c₁ ↦ P.clusterWeight clusters₁ c₁ * P.stripClusterOptVal clusters₁ c₁)]
  refine Finset.sum_le_sum fun c₂ _ ↦ ?_
  obtain ⟨ds₂, hds₂, _, _, hds₂Val⟩ :=
    P.exists_stripCluster_optimal clusters₂ c₂ hIBar fun ω _ ↦ hwNonneg ω
  rw [← hds₂Val]
  have hFine : ∀ c₁ ∈ Optimization.fiberClusters refMap c₂,
      P.clusterWeight clusters₁ c₁ * P.stripClusterOptVal clusters₁ c₁ ≤
        P.clusterWeight clusters₁ c₁ * P.stripClusterObj clusters₁ c₁ ds₂ := fun c₁ hc₁ ↦
    mul_le_mul_of_nonneg_left
      ((P.stripClusterOptVal_le_obj (hds₂.maskStrip_subset
        (((Optimization.mem_fiberClusters_iff refMap c₂ c₁).mp hc₁) ▸ hRef c₁))).trans_eq
        (P.stripClusterObj_maskStrip clusters₁ c₁ ds₂))
      (by rw [clusterWeight_def]; exact Optimization.clusterWeight_nonneg c₁ fun ω _ ↦ hwNonneg ω)
  have hαNonneg : ∀ i : I, 0 ≤ ∑ k : KStrip i, P.FStrip i k * ds₂.α i k := fun i ↦ by
    by_cases hi : i ∈ P.clusterStripDoors (clusters₂ c₂)
    · exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hFStrip i k) (hds₂.1.2.2.1 i hi k).nonneg
    · exact Finset.sum_nonneg fun k _ ↦ by rw [hds₂.2.1 i hi k, mul_zero]
  have hFs := Optimization.sum_clusterWeight_mul_subsum_refinement_le
    (fun c₁ ↦ P.clusterStripDoors (clusters₁ c₁)) (fun c ↦ P.clusterStripDoors (clusters₂ c))
    (fun i ↦ ∑ k, P.FStrip i k * ds₂.α i k) hwNonneg hPart₁ hPart₂ hRef
    (fun c₁ ↦ P.clusterStripDoors_mono (hRef c₁)) hαNonneg c₂
  have hRec : ∀ g : Ω → ℝ,
      ∑ c₁ ∈ Optimization.fiberClusters refMap c₂, P.clusterWeight clusters₁ c₁ *
          (∑ ω ∈ clusters₁ c₁, P.condScenarioWeight clusters₁ c₁ ω * g ω) =
        P.clusterWeight clusters₂ c₂ *
          (∑ ω ∈ clusters₂ c₂, P.condScenarioWeight clusters₂ c₂ ω * g ω) := fun g ↦ by
    simp_rw [clusterWeight_def, condScenarioWeight_def,
      Optimization.clusterWeight_mul_sum_condScenarioWeight (fun ω _ ↦ hwNonneg ω) g]
    exact hRef.sum_fiberClusters_clusters hPart₁ hPart₂ c₂ (fun ω ↦ P.w ω * g ω)
  refine (Finset.sum_le_sum hFine).trans ?_
  simp only [stripClusterObj_apply, mul_add, Finset.sum_add_distrib]
  rw [hRec (fun ω ↦ P.F0 * ds₂.α0 ω),
    hRec (fun ω ↦ ∑ m : M ω, ∑ i ∈ P.eligStripAug ω m, ∑ n : N ω, ∑ j ∈ P.eligStackAug ω n,
      (1 / 2 : ℝ) * P.G ω m i n j * ds₂.v ω m i n j)]
  simp only [← clusterWeight_def] at hFs; linarith

variable [∀ i, Fintype (KStrip i)] [∀ j, Fintype (KStack j)]

/-- **Per-Cluster Dominance**: on every cluster `c`, $\underline{z}_{strip}^c +
\underline{z}_{stack}^c \le \underline{z}^c$. -/
theorem stripClusterOptVal_add_stackClusterOptVal_le_cdOption1ClusterOptVal {C : Type*}
    (clusters : C → Finset Ω) (c : C) (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.stripClusterOptVal clusters c + P.stackClusterOptVal clusters c ≤
      P.cdOption1ClusterOptVal clusters c := by
  obtain ⟨d, hd, _, hdVal⟩ := P.exists_cdOption1Cluster_optimal clusters c hIBar hJBar
  rw [← hdVal, ← P.stripClusterObj_add_stackClusterObj_toClusterDecision clusters c d]
  exact add_le_add (P.stripClusterOptVal_le_obj hd.toStripCluster_feasible)
    (P.stackClusterOptVal_le_obj hd.toStackCluster_feasible)

/-- Weighted Option 2 Scenario Cluster Decomposition lower bound
$\underline{\underline{z}} = \sum_{c \in \mathcal{C}} w^c (\underline{z}_{strip}^c +
\underline{z}_{stack}^c)$. -/
noncomputable def cdOption2LB {C : Type*} [Fintype C] (clusters : C → Finset Ω) : ℝ :=
  ∑ c : C, P.clusterWeight clusters c *
    (P.stripClusterOptVal clusters c + P.stackClusterOptVal clusters c)

lemma cdOption2LB_def {C : Type*} [Fintype C] (clusters : C → Finset Ω) :
    P.cdOption2LB clusters = ∑ c : C, P.clusterWeight clusters c *
      (P.stripClusterOptVal clusters c + P.stackClusterOptVal clusters c) := rfl
@[simp, grind =] lemma cdOption2LB_apply {C : Type*} [Fintype C] (clusters : C → Finset Ω) :
    P.cdOption2LB clusters = ∑ c : C, P.clusterWeight clusters c *
      (P.stripClusterOptVal clusters c + P.stackClusterOptVal clusters c) := rfl

/-- **Same-Partition Option 2 vs. Option 1 Dominance**: on the same cluster family `clusters`,
under nonnegative scenario weights and $0 \le \overline{I}, \overline{J}$,
$\underline{\underline{z}} \le \underline{z}$. -/
theorem cdOption2LB_le_cdOption1LB {C : Type*} [Fintype C] {clusters : C → Finset Ω}
    (hw : ∀ ω : Ω, 0 ≤ P.w ω) (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.cdOption2LB clusters ≤ P.cdOption1LB clusters := by
  rw [cdOption2LB_apply, cdOption1LB_apply]
  refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
    (P.stripClusterOptVal_add_stackClusterOptVal_le_cdOption1ClusterOptVal clusters c hIBar hJBar)
    (by rw [clusterWeight_def]; exact Optimization.clusterWeight_nonneg c fun ω _ ↦ hw ω)

/-- Cross-partition best-of-two lower bound $\underline{z}' = \max\{\underline{z},
\underline{\underline{z}}\}$ combining Option 1 on `clusters₁` and Option 2 on `clusters₂`. -/
noncomputable def cdBestLowerBound {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    (clusters₁ : C₁ → Finset Ω) (clusters₂ : C₂ → Finset Ω) : ℝ :=
  max (P.cdOption1LB clusters₁) (P.cdOption2LB clusters₂)

lemma cdBestLowerBound_def {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    (clusters₁ : C₁ → Finset Ω) (clusters₂ : C₂ → Finset Ω) :
    P.cdBestLowerBound clusters₁ clusters₂ =
      max (P.cdOption1LB clusters₁) (P.cdOption2LB clusters₂) := rfl
@[simp, grind =] lemma cdBestLowerBound_apply {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    (clusters₁ : C₁ → Finset Ω) (clusters₂ : C₂ → Finset Ω) :
    P.cdBestLowerBound clusters₁ clusters₂ =
      max (P.cdOption1LB clusters₁) (P.cdOption2LB clusters₂) := rfl

/-- Using $\underline{z}' = \max\{\underline{z}, \underline{\underline{z}}\}$ tightens the SCS4B
relative optimality gap against any positive incumbent value `ub > 0`. -/
theorem relativeOptimalityGap_cdBestLowerBound_le {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    (clusters₁ : C₁ → Finset Ω) (clusters₂ : C₂ → Finset Ω) {ub : ℝ} (hub : 0 < ub) :
    Optimization.relativeOptimalityGap ub (P.cdBestLowerBound clusters₁ clusters₂) ≤
      min (Optimization.relativeOptimalityGap ub (P.cdOption1LB clusters₁))
        (Optimization.relativeOptimalityGap ub (P.cdOption2LB clusters₂)) :=
  Optimization.relativeOptimalityGap_bestOfTwo_le hub

variable [Fintype Ω]

/-- **Option 2 Lower Bound Theorem for Model `LIP`**: under valid scenario weights, nonnegative
installation costs, a scenario partition `clusters`, and $0 \le \overline{I}, \overline{J}$,
$\underline{\underline{z}} \le z^*$. -/
theorem cdOption2LB_le_lipOptVal {C : Type*} [Fintype C] {clusters : C → Finset Ω}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart : Optimization.IsScenarioDisjointCover clusters)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) : P.cdOption2LB clusters ≤ P.lipOptVal :=
  (P.cdOption2LB_le_cdOption1LB (hasScenarioWeights_iff.mp hw).1 hIBar hJBar).trans
    (P.cdOption1LB_le_lipOptVal hw hCost hPart hIBar hJBar)

/-- **Option 2 Lower Bound Theorem for `CDDP-TS`**: under valid scenario weights, nonnegative
installation costs, a scenario partition `clusters`, and $0 \le \overline{I}, \overline{J}$,
`P.cdOption2LB clusters ≤ P.cddpOptVal`. -/
theorem cdOption2LB_le_cddpOptVal {C : Type*} [Fintype C] {clusters : C → Finset Ω}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart : Optimization.IsScenarioDisjointCover clusters)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) : P.cdOption2LB clusters ≤ P.cddpOptVal := by
  rw [← P.lipOptVal_eq_cddpOptVal]; exact P.cdOption2LB_le_lipOptVal hw hCost hPart hIBar hJBar

/-- **Partition Refinement Monotonicity for Option 2**: if fine partition `clusters₁` refines
coarse partition `clusters₂` via `refMap : C₁ → C₂`, then
`P.cdOption2LB clusters₁ ≤ P.cdOption2LB clusters₂`. -/
theorem cdOption2LB_refinement_le {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω} {refMap : C₁ → C₂}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart₁ : Optimization.IsScenarioDisjointCover clusters₁)
    (hPart₂ : Optimization.IsScenarioDisjointCover clusters₂)
    (hRef : Optimization.IsScenarioRefinement clusters₁ clusters₂ refMap)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.cdOption2LB clusters₁ ≤ P.cdOption2LB clusters₂ := by
  rcases hasNonnegInstallCosts_iff.mp hCost with ⟨hFStrip, hFStack⟩
  have hwNonneg := (hasScenarioWeights_iff.mp hw).1
  have hStrip := P.stripClusterLB_refinement_le hwNonneg hFStrip hPart₁ hPart₂ hRef hIBar
  have hStack := P.dual.stripClusterLB_refinement_le hwNonneg hFStack hPart₁ hPart₂ hRef hJBar
  simp only [P.dual_stripClusterOptVal] at hStack
  simp only [cdOption2LB_apply, mul_add, Finset.sum_add_distrib]
  exact add_le_add hStrip hStack

/-- **Cross-Partition Best-of-Two Lower Bound for Model `LIP`**: for any two valid scenario
partitions `clusters₁` and `clusters₂`, `P.cdBestLowerBound clusters₁ clusters₂ ≤ P.lipOptVal`. -/
theorem cdBestLowerBound_le_lipOptVal {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart₁ : Optimization.IsScenarioDisjointCover clusters₁)
    (hPart₂ : Optimization.IsScenarioDisjointCover clusters₂)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.cdBestLowerBound clusters₁ clusters₂ ≤ P.lipOptVal :=
  max_le (P.cdOption1LB_le_lipOptVal hw hCost hPart₁ hIBar hJBar)
    (P.cdOption2LB_le_lipOptVal hw hCost hPart₂ hIBar hJBar)

/-- **Cross-Partition Best-of-Two Lower Bound for `CDDP-TS`**: for any two valid scenario
partitions `clusters₁` and `clusters₂`, `P.cdBestLowerBound clusters₁ clusters₂ ≤ P.cddpOptVal`. -/
theorem cdBestLowerBound_le_cddpOptVal {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂]
    {clusters₁ : C₁ → Finset Ω} {clusters₂ : C₂ → Finset Ω}
    (hw : P.HasScenarioWeights) (hCost : P.HasNonnegInstallCosts)
    (hPart₁ : Optimization.IsScenarioDisjointCover clusters₁)
    (hPart₂ : Optimization.IsScenarioDisjointCover clusters₂)
    (hIBar : 0 ≤ P.IBar) (hJBar : 0 ≤ P.JBar) :
    P.cdBestLowerBound clusters₁ clusters₂ ≤ P.cddpOptVal := by
  rw [← P.lipOptVal_eq_cddpOptVal]
  exact P.cdBestLowerBound_le_lipOptVal hw hCost hPart₁ hPart₂ hIBar hJBar

end Option2Bounds
end CrossDockProblem

/-! ### 4. Concrete witnesses and the cross-partition phenomenon -/

section ConcreteWitnesses

/-- Concrete verification of Option 2 dominance, refinement monotonicity, and best-of-two valid
lower bounding on `twoDoorExampleProblem`. -/
theorem twoDoorExample_option2_witness :
    twoDoorExampleProblem.cdOption2LB (Optimization.trivialPartition (Fin 2)) ≤
        twoDoorExampleProblem.cdOption1LB (Optimization.trivialPartition (Fin 2)) ∧
      twoDoorExampleProblem.cdOption2LB (Optimization.singletonPartition (Fin 2)) ≤
        twoDoorExampleProblem.cdOption2LB (Optimization.trivialPartition (Fin 2)) ∧
      twoDoorExampleProblem.cdOption2LB (Optimization.singletonPartition (Fin 2)) ≤
        twoDoorExampleProblem.cddpOptVal ∧
      twoDoorExampleProblem.cdBestLowerBound (Optimization.singletonPartition (Fin 2))
          (Optimization.trivialPartition (Fin 2)) ≤
        twoDoorExampleProblem.cddpOptVal := by
  rcases twoDoorExample_witness with ⟨_, hCost, hWt, hFeas, _, _, _⟩
  have hFs := hFeas.firstStage_feasible
  have hIBar : (0 : ℝ) ≤ twoDoorExampleProblem.IBar :=
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
      (hFs.strip_binary i k).nonneg).trans hFs.strip_cover
  have hJBar : (0 : ℝ) ≤ twoDoorExampleProblem.JBar :=
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
      (hFs.stack_binary j k).nonneg).trans hFs.stack_cover
  exact ⟨twoDoorExampleProblem.cdOption2LB_le_cdOption1LB
      (CrossDockProblem.hasScenarioWeights_iff.mp hWt).1 hIBar hJBar,
    twoDoorExampleProblem.cdOption2LB_refinement_le (refMap := fun _ ↦ 0) hWt hCost
      (Optimization.isScenarioDisjointCover_singletonPartition _)
      (Optimization.isScenarioDisjointCover_trivialPartition _)
      (fun _ _ _ ↦ Finset.mem_univ _) hIBar hJBar,
    twoDoorExampleProblem.cdOption2LB_le_cddpOptVal hWt hCost
      (Optimization.isScenarioDisjointCover_singletonPartition _) hIBar hJBar,
    twoDoorExampleProblem.cdBestLowerBound_le_cddpOptVal hWt hCost
      (Optimization.isScenarioDisjointCover_singletonPartition _)
      (Optimization.isScenarioDisjointCover_trivialPartition _)
      hIBar hJBar⟩

/-- Two-scenario cross-dock instance witnessing the Section 6.3 cross-partition phenomenon: with
two strip doors (`Bool`), budget $\overline{I} = 1$, outsourcing penalty $F_0 = 10$, and
complementary scenario strip disruptions ($D_i^\omega = 0 \iff \omega = i$), singleton clusters
achieve $\underline{z}(\text{singleton}) = 0$ whereas the grand-cluster strip submodel enforces
$\overline{I} = 1$ across both scenarios ($\underline{\underline{z}}(\text{grand}) = 5 = z^*$). -/
noncomputable def crossPartitionWitnessProblem :
    CrossDockProblem Bool Unit Bool (fun _ ↦ Unit) (fun _ ↦ Unit)
      (fun _ ↦ Unit) (fun _ ↦ Unit) where
  E _ _ := 1
  S _ _ := 1
  R _ _ := 1
  IBar := 1
  JBar := 1
  FStrip _ _ := 0
  FStack _ _ := 0
  F0 := 10
  w _ := 1 / 2
  H _ _ _ := 1
  DStrip ω i := if ω = i then 0 else 1
  DStack _ _ := 0
  G _ _ _ _ _ := 0

private lemma crossPartition_eligStrip (ω i : Bool) :
    i ∈ crossPartitionWitnessProblem.eligStrip ω () ↔ i = ω := by
  rw [CrossDockProblem.mem_eligStrip_iff, CrossDockProblem.inVolume_apply]
  cases ω <;> cases i <;> simp [crossPartitionWitnessProblem]

private lemma crossPartition_eligStack (ω : Bool) :
    () ∈ crossPartitionWitnessProblem.eligStack ω () := by
  rw [CrossDockProblem.mem_eligStack_iff, CrossDockProblem.outVolume_apply]
  exact ⟨(), by simp [crossPartitionWitnessProblem]⟩

private def crossPartitionDecision (ω₀ : Bool) :
    CDDPDecision Bool Unit Bool (fun _ ↦ Unit) (fun _ ↦ Unit) (fun _ ↦ Unit) (fun _ ↦ Unit) where
  firstStage := { α := fun i _ ↦ if i = ω₀ then 1 else 0, β := fun _ _ ↦ 1 }
  secondStage ω :=
    { α0 := if ω == ω₀ then 0 else 1, β0 := 0
      x := fun _ o ↦ if o = (if ω == ω₀ then some ω else none) then 1 else 0
      y := fun _ o ↦ if o = some () then 1 else 0 }

private lemma crossPartitionDecision_feasible (ω₀ : Bool) :
    crossPartitionWitnessProblem.IsCDDPFeasible (crossPartitionDecision ω₀) := by
  let P₀ := crossPartitionWitnessProblem
  refine P₀.isCDDPFeasible_iff.mpr ⟨P₀.isFirstStageFeasible_iff.mpr
    ⟨fun i ↦ by cases i <;> cases ω₀ <;> simp [crossPartitionDecision],
      by cases ω₀ <;> simp [crossPartitionDecision, P₀, crossPartitionWitnessProblem],
      fun i _ ↦ by by_cases h : i = ω₀ <;> simp [crossPartitionDecision, h],
      fun _ ↦ by simp [crossPartitionDecision],
      by simp [crossPartitionDecision, P₀, crossPartitionWitnessProblem],
      fun _ _ ↦ by simp [crossPartitionDecision]⟩, fun ω ↦ ?_⟩
  rw [CrossDockProblem.isSecondStageFeasible_iff]
  refine ⟨fun i ↦ ?_, fun _ ↦ ⟨by cases ω <;> cases ω₀ <;> simp [crossPartitionDecision], ?_⟩,
    ⟨fun _ o _ ↦ ?_, fun _ o ho ↦ ?_⟩, fun _ ↦ ?_,
    fun _ ↦ ⟨by simp [crossPartitionDecision], ?_⟩,
    ⟨fun _ o _ ↦ by cases o <;> simp [crossPartitionDecision], fun _ o ho ↦ ?_⟩,
    ⟨by cases ω <;> cases ω₀ <;> simp [crossPartitionDecision], by simp [crossPartitionDecision]⟩⟩
  · refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ?_).trans ?_ <;>
      cases ω <;> cases ω₀ <;> cases i <;>
      simp [CrossDockProblem.inVolume_apply, crossPartitionDecision, P₀,
        crossPartitionWitnessProblem]
  · rw [P₀.sum_eligStripAug, Finset.sum_eq_single ω
      (fun i hi hne ↦ (hne ((crossPartition_eligStrip ω i).mp hi)).elim)
      (fun hAbs ↦ (hAbs ((crossPartition_eligStrip ω ω).mpr rfl)).elim)]
    cases ω <;> cases ω₀ <;> simp [crossPartitionDecision]
  · cases ω <;> cases ω₀ <;> cases o with
    | none => simp [crossPartitionDecision]
    | some i => cases i <;> simp [crossPartitionDecision]
  · have hNone := P₀.none_mem_eligStripAug ω ()
    have hSome := P₀.some_mem_eligStripAug_iff.mpr ((crossPartition_eligStrip ω ω).mpr rfl)
    cases ω <;> cases ω₀ <;> cases o with
    | none => exact (ho hNone).elim
    | some i => cases i <;> first | exact (ho hSome).elim | simp [crossPartitionDecision]
  · refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ?_).trans ?_ <;>
      simp [CrossDockProblem.outVolume_apply, crossPartitionDecision, P₀,
        crossPartitionWitnessProblem]
  · rw [P₀.sum_eligStackAug, Finset.sum_eq_single () (fun _ _ hne ↦ (hne rfl).elim)
      (fun hAbs ↦ (hAbs (crossPartition_eligStack ω)).elim)]; simp [crossPartitionDecision]
  · have hne : o ≠ some () := fun h ↦ ho (h ▸ P₀.some_mem_eligStackAug_iff.mpr
      (crossPartition_eligStack ω))
    simp [crossPartitionDecision, hne]

/-- **Cross-Partition Strict Improvement Theorem**: on `crossPartitionWitnessProblem`, Option 2 on
`Optimization.trivialPartition Bool` strictly dominates Option 1 on
`Optimization.singletonPartition Bool`, attaining
$0 = \underline{z}(\text{singleton}) < 5 = \underline{\underline{z}}(\text{grand}) =
\underline{z}' = z^*$. -/
theorem exists_crossPartition_option2_gt_option1 :
    let P₀ := crossPartitionWitnessProblem
    P₀.HasScenarioWeights ∧ P₀.HasNonnegInstallCosts ∧ 0 ≤ P₀.IBar ∧ 0 ≤ P₀.JBar ∧
      P₀.cdOption1LB (Optimization.singletonPartition Bool) = 0 ∧
      P₀.cdOption2LB (Optimization.trivialPartition Bool) = 5 ∧
      P₀.cdBestLowerBound (Optimization.singletonPartition Bool)
          (Optimization.trivialPartition Bool) = 5 ∧
      P₀.cddpOptVal = 5 ∧
      P₀.cdOption1LB (Optimization.singletonPartition Bool) <
        P₀.cdOption2LB (Optimization.trivialPartition Bool) := by
  intro P₀
  have hWt : P₀.HasScenarioWeights := CrossDockProblem.hasScenarioWeights_iff.mpr
    ⟨fun _ ↦ by norm_num [P₀, crossPartitionWitnessProblem],
      by simp [P₀, crossPartitionWitnessProblem]⟩
  have hCost : P₀.HasNonnegInstallCosts :=
    CrossDockProblem.hasNonnegInstallCosts_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  have hIBar : 0 ≤ P₀.IBar := by norm_num [P₀, crossPartitionWitnessProblem]
  have hJBar : 0 ≤ P₀.JBar := by norm_num [P₀, crossPartitionWitnessProblem]
  have hOpt1Zero : P₀.cdOption1LB (Optimization.singletonPartition Bool) = 0 := by
    rw [CrossDockProblem.cdOption1LB_apply]; refine Finset.sum_eq_zero fun ω₀ _ ↦ ?_
    suffices hVal0 : P₀.cdOption1ClusterOptVal (Optimization.singletonPartition Bool) ω₀ = 0 by
      rw [hVal0, mul_zero]
    refine le_antisymm ?_ ?_
    · have hLIP := P₀.isLIPFeasible_toLIPDecision_iff.mpr (crossPartitionDecision_feasible ω₀)
      refine ((P₀.cdOption1ClusterOptVal_le_obj
        (hLIP.mask_isCDOption1ClusterFeasible _)).trans_eq
        (P₀.cdOption1ClusterObj_maskLIPDecisionToCluster _ ω₀ _)).trans ?_
      simp [Optimization.singletonPartition_apply, CrossDockProblem.cdOption1ClusterObj_apply,
        CrossDockProblem.clusterFirstStageCost_apply, CrossDockProblem.scenarioOutsourceCost_apply,
        CrossDockProblem.scenarioLinearCost_apply, crossPartitionDecision, P₀,
        crossPartitionWitnessProblem]
    · obtain ⟨d, hd, _, hdVal⟩ := P₀.exists_cdOption1Cluster_optimal
        (Optimization.singletonPartition Bool) ω₀ hIBar hJBar
      rw [← hdVal, CrossDockProblem.cdOption1ClusterObj_apply,
        CrossDockProblem.clusterFirstStageCost_apply]
      have hSs :=
        hd.isSecondStageFeasible (ω := ω₀) (by simp [Optimization.singletonPartition_apply])
      have hOut0 := add_nonneg hSs.α0_binary.nonneg hSs.β0_binary.nonneg
      simp only [Optimization.singletonPartition_apply, Finset.sum_singleton,
        CrossDockProblem.condScenarioWeight_apply, CrossDockProblem.clusterWeight_apply,
        CrossDockProblem.scenarioOutsourceCost_apply, CrossDockProblem.scenarioLinearCost_apply,
        P₀, crossPartitionWitnessProblem, zero_mul, Finset.sum_const_zero, add_zero]
      linarith
  have hOpt2Ge5 : 5 ≤ P₀.cdOption2LB (Optimization.trivialPartition Bool) := by
    have hW1 : P₀.clusterWeight (Optimization.trivialPartition Bool) 0 = 1 := by
      rw [CrossDockProblem.clusterWeight_apply, Optimization.trivialPartition_apply]
      exact (CrossDockProblem.hasScenarioWeights_iff.mp hWt).2
    rw [CrossDockProblem.cdOption2LB_apply, Fin.sum_univ_one, hW1, one_mul]
    obtain ⟨ds, hds, _, _, hdsVal⟩ := P₀.exists_stripCluster_optimal
      (Optimization.trivialPartition Bool) 0 hIBar
      fun _ _ ↦ (CrossDockProblem.hasScenarioWeights_iff.mp hWt).1 _
    obtain ⟨dk, hdk, _, _, hdkVal⟩ := P₀.exists_stackCluster_optimal
      (Optimization.trivialPartition Bool) 0 hJBar
      fun _ _ ↦ (CrossDockProblem.hasScenarioWeights_iff.mp hWt).1 _
    rw [← hdsVal, ← hdkVal]
    have hMemDoor : ∀ b : Bool,
        b ∈ P₀.clusterStripDoors (Optimization.trivialPartition Bool 0) := fun b ↦
      P₀.mem_clusterStripDoors_iff.mpr ⟨b, Finset.mem_univ b, (),
        (crossPartition_eligStrip b b).mpr rfl⟩
    have hCov : ds.α false () + ds.α true () ≤ 1 := by
      have hC := hds.1.2.1; rw [Finset.eq_univ_of_forall hMemDoor] at hC
      simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, P₀,
        crossPartitionWitnessProblem] at hC
      linarith
    have hScenBnd : ∀ b : Bool, 1 ≤ ds.α0 b + ds.α b () := fun b ↦ by
      rcases hds.1.2.2.2 b (Finset.mem_univ b) with ⟨hCap, hxAsg, _, _, _⟩
      have hxSum : ds.x b () none + ds.x b () (some b) = 1 := by
        have h1 := (hxAsg ()).2
        rw [P₀.sum_eligStripAug, Finset.sum_eq_single b
          (fun i hi hne ↦ (hne ((crossPartition_eligStrip b i).mp hi)).elim)
          (fun hAbs ↦ (hAbs ((crossPartition_eligStrip b b).mpr rfl)).elim)] at h1
        exact h1
      have hFlt : @Finset.filter Unit (fun _ ↦ b ∈ P₀.eligStrip b ()) (Classical.decPred _)
          Finset.univ = Finset.univ := Finset.eq_univ_of_forall fun _ ↦
        (@Finset.mem_filter Unit _ (Classical.decPred _) Finset.univ ()).mpr
          ⟨Finset.mem_univ (), (crossPartition_eligStrip b b).mpr rfl⟩
      have hCapB := hCap b (hMemDoor b); rw [hFlt] at hCapB
      simp only [Finset.univ_unique, Finset.sum_singleton, CrossDockProblem.inVolume_apply,
        P₀, crossPartitionWitnessProblem, ↓reduceIte, sub_zero, one_mul] at hCapB
      linarith [(hxAsg ()).1]
    have hStrip5 : 5 ≤ P₀.stripClusterObj (Optimization.trivialPartition Bool) 0 ds := by
      rw [CrossDockProblem.stripClusterObj_apply]
      simp_rw [CrossDockProblem.condScenarioWeight_apply, hW1, div_one]
      simp only [Optimization.trivialPartition_apply, Fintype.sum_bool, P₀,
        crossPartitionWitnessProblem, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      linarith [hScenBnd false, hScenBnd true, hCov]
    have hStack0 : 0 ≤ P₀.stackClusterObj (Optimization.trivialPartition Bool) 0 dk := by
      rw [CrossDockProblem.stackClusterObj_apply]
      have hβ0F := (hdk.1.2.2.2 false (Finset.mem_univ false)).2.2.2.1.nonneg
      have hβ0T := (hdk.1.2.2.2 true (Finset.mem_univ true)).2.2.2.1.nonneg
      simp_rw [CrossDockProblem.condScenarioWeight_apply, hW1, div_one]
      simp only [Optimization.trivialPartition_apply, Fintype.sum_bool, P₀,
        crossPartitionWitnessProblem, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
      linarith
    linarith
  have hCddpLe5 : P₀.cddpOptVal ≤ 5 := by
    refine (P₀.cddpOptVal_le_cddpObj (crossPartitionDecision_feasible false)).trans_eq ?_
    simp only [CrossDockProblem.cddpObj_apply, CrossDockProblem.firstStageCost_apply,
      CrossDockProblem.scenarioOutsourceCost_apply, CrossDockProblem.scenarioQuadCost_apply,
      Fintype.sum_bool, crossPartitionDecision, P₀, crossPartitionWitnessProblem]
    norm_num
  have hLeOpt := P₀.cdOption2LB_le_cddpOptVal hWt hCost
    (Optimization.isScenarioDisjointCover_trivialPartition Bool) hIBar hJBar
  have hOpt2Eq5 : P₀.cdOption2LB (Optimization.trivialPartition Bool) = 5 :=
    le_antisymm (hLeOpt.trans hCddpLe5) hOpt2Ge5
  have hCddpEq5 : P₀.cddpOptVal = 5 := le_antisymm hCddpLe5 (hOpt2Ge5.trans hLeOpt)
  have hBestEq5 : P₀.cdBestLowerBound (Optimization.singletonPartition Bool)
      (Optimization.trivialPartition Bool) = 5 := by
    rw [CrossDockProblem.cdBestLowerBound_apply, hOpt1Zero, hOpt2Eq5]; norm_num
  exact ⟨hWt, hCost, hIBar, hJBar, hOpt1Zero, hOpt2Eq5, hBestEq5, hCddpEq5, by linarith⟩

end ConcreteWitnesses

end Papers.arxiv_2403_03686
