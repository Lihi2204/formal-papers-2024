/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mohamed Abouelmaati, Sylvester
   Aboagye, Hina Tabassum, "Joint Spectrum Partitioning and Power Allocation for Energy
   Efficient Semi-Integrated Sensing and Communications", arXiv:2404.18187 (v1),
   https://arxiv.org/abs/2404.18187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_18187.ConcavityAndHessian

import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Joint Convexity, Compactness, Global Attainment, and Slater Witness for Semi-ISaC Optimization

Formalization of the joint spectrum partitioning and power allocation convex optimization problem
(\ref{eepp}) in Section III.A (`Writeup.tex:198-209,249`) and the Section IV simulation network
feasibility, monotonicity, and Slater analysis (`Writeup.tex:347,367`) of Abouelmaati, Aboagye,
and Tabassum (`arXiv:2404.18187v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.18187».ineqConstraints`, `Papers.«arxiv-2404.18187».bandwidthSumCLM`:
  standard-form inequality ($\mathbf{C}_1, \mathbf{C}_2, \mathbf{C}_3, \mathbf{C}_4, \mathbf{C}_6$)
  and affine equality ($\mathbf{C}_5$) constraint maps on `(Fin 3 → ℝ) × (Fin 3 → ℝ)`.
* `Papers.«arxiv-2404.18187».IsFeasible`, `Papers.«arxiv-2404.18187».feasibleSet`,
  `Papers.«arxiv-2404.18187».isFeasible_iff_isStdConvexFeasible`,
  `Papers.«arxiv-2404.18187».feasibleSet_eq_stdConvexFeasibleSet`: exact equivalence between
  Eq. (9) feasibility and `Optimization.IsStdConvexFeasible` / `Optimization.stdConvexFeasibleSet`.
* `Papers.«arxiv-2404.18187».convexOn_ineqConstraints`,
  `Papers.«arxiv-2404.18187».convex_feasibleSet`,
  `Papers.«arxiv-2404.18187».convexOn_neg_aggregateUtility`,
  `Papers.«arxiv-2404.18187».concaveOn_aggregateUtility_feasibleSet`,
  `Papers.«arxiv-2404.18187».isMaxOn_aggregateUtility_of_isLocalMaxOn`: joint convexity of
  Eq. (9) and local-to-global optimality.
* `Papers.«arxiv-2404.18187».tauMin`, `Papers.«arxiv-2404.18187».powMin`,
  `Papers.«arxiv-2404.18187».isClosed_feasibleSet`,
  `Papers.«arxiv-2404.18187».isCompact_feasibleSet`,
  `Papers.«arxiv-2404.18187».exists_isMaxOn_aggregateUtility`,
  `Papers.«arxiv-2404.18187».sSup_aggregateUtility_mono_pMax`: compactness, global attainment under
  positive QoS thresholds, and monotonicity in the power budget $P_{\max}$.
* `Papers.«arxiv-2404.18187».benchmarkNetwork_hasStdSlater`,
  `Papers.«arxiv-2404.18187».benchmarkNetwork_feasibleSet_nonempty`,
  `Papers.«arxiv-2404.18187».benchmarkNetwork_feasibleSet_isCompact`,
  `Papers.«arxiv-2404.18187».benchmarkNetwork_exists_isMaxOn_aggregateUtility`: concrete Section IV
  Slater witness and global attainment.
* `Papers.«arxiv-2404.18187».isMaxOn_feasibleSet_iff_exists_isStdKKT`: KKT optimality
  characterization on `EuclideanSpace ℝ (Fin 6)` via Slater's condition.

## Source correspondence

* Section III.A Eq. (9) (`Writeup.tex:198-209,249`): `ineqConstraints`, `bandwidthSumCLM`,
  `IsFeasible`, `feasibleSet`, `convexOn_ineqConstraints`, `convex_feasibleSet`,
  `concaveOn_aggregateUtility_feasibleSet`, `isMaxOn_aggregateUtility_of_isLocalMaxOn`,
  `isCompact_feasibleSet`, `exists_isMaxOn_aggregateUtility`,
  `isMaxOn_feasibleSet_iff_exists_isStdKKT`.
* Section IV (`Writeup.tex:347,367,428`): `sSup_aggregateUtility_mono_pMax`,
  `feasibleSet_anti_qos`, `sSup_aggregateUtility_anti_qos`,
  `benchmarkNetwork_hasStdSlater`, `benchmarkNetwork_feasibleSet_nonempty`,
  `benchmarkNetwork_feasibleSet_isCompact`, `benchmarkNetwork_exists_isMaxOn_aggregateUtility`.
-/

public section

namespace Papers.arxiv_2404_18187

open Filter Set Topology
open scoped BigOperators

open SemiISaCNetwork

/-! ### 1. Standard-Form Convex Program Formulation of (\ref{eepp}) -/

/-- Inequality constraint vector `Fin 5 → ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ` encoding
$\mathbf{C}_1, \mathbf{C}_2, \mathbf{C}_3, \mathbf{C}_4, \mathbf{C}_6$ of (\ref{eepp}) in
standard form $g_i(P, \tau) \le 0$. -/
noncomputable def ineqConstraints {J : ℕ} (net : SemiISaCNetwork J) (i : Fin 5)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  match i with
  | 0 => net.qosRadar - net.mi1 (x.1 0) (x.2 0)
  | 1 => net.qosComm - net.rate2d (x.1 1) (x.2 1)
  | 2 => net.qosRadar - net.mi2u (x.1 1) (x.2 1)
  | 3 => net.qosComm - net.rate3 (x.1 2) (x.2 2)
  | 4 => (x.1 0 + x.1 1 + x.1 2) - net.pMax

/-- Definitional unfolding of `ineqConstraints`. -/
lemma ineqConstraints_def {J : ℕ} (net : SemiISaCNetwork J) (i : Fin 5)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ineqConstraints net i x =
      match i with
      | 0 => net.qosRadar - net.mi1 (x.1 0) (x.2 0)
      | 1 => net.qosComm - net.rate2d (x.1 1) (x.2 1)
      | 2 => net.qosRadar - net.mi2u (x.1 1) (x.2 1)
      | 3 => net.qosComm - net.rate3 (x.1 2) (x.2 2)
      | 4 => (x.1 0 + x.1 1 + x.1 2) - net.pMax := by
  fin_cases i <;> rw [ineqConstraints.eq_def]

/-- Radar target 1 QoS constraint $\mathbf{C}_1$: $R_r - I_1(P_1, \tau_1)$. -/
@[simp, grind =] lemma ineqConstraints_zero {J : ℕ} (net : SemiISaCNetwork J)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ineqConstraints net 0 x = net.qosRadar - net.mi1 (x.1 0) (x.2 0) := by
  rw [ineqConstraints_def]

/-- ISaC user 2 downlink communication QoS constraint $\mathbf{C}_2$: $R_c - I_2^d$. -/
@[simp, grind =] lemma ineqConstraints_one {J : ℕ} (net : SemiISaCNetwork J)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ineqConstraints net 1 x = net.qosComm - net.rate2d (x.1 1) (x.2 1) := by
  rw [ineqConstraints_def]

/-- ISaC user 2 uplink sensing QoS constraint $\mathbf{C}_3$: $R_r - I_2^u$. -/
@[simp, grind =] lemma ineqConstraints_two {J : ℕ} (net : SemiISaCNetwork J)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ineqConstraints net 2 x = net.qosRadar - net.mi2u (x.1 1) (x.2 1) := by
  rw [ineqConstraints_def]

/-- Communication-only user 3 QoS constraint $\mathbf{C}_4$: $R_c - I_3(P_3, \tau_3)$. -/
@[simp, grind =] lemma ineqConstraints_three {J : ℕ} (net : SemiISaCNetwork J)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ineqConstraints net 3 x = net.qosComm - net.rate3 (x.1 2) (x.2 2) := by
  rw [ineqConstraints_def]

/-- Transmit power budget constraint $\mathbf{C}_6$: $P_1 + P_2 + P_3 - P_{\max}$. -/
@[simp, grind =] lemma ineqConstraints_four {J : ℕ} (net : SemiISaCNetwork J)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ineqConstraints net 4 x = (x.1 0 + x.1 1 + x.1 2) - net.pMax := by
  rw [ineqConstraints_def]

/-- Continuous linear map `(P, τ) ↦ τ 0 + τ 1 + τ 2` representing the normalized total
bandwidth constraint $\mathbf{C}_5$. -/
noncomputable def bandwidthSumCLM : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))

/-- Definitional unfolding of `bandwidthSumCLM`. -/
lemma bandwidthSumCLM_def :
    (bandwidthSumCLM : ((Fin 3 → ℝ) × (Fin 3 → ℝ)) → ℝ) = fun x ↦ x.2 0 + x.2 1 + x.2 2 := by
  ext x; rw [bandwidthSumCLM]; rfl

/-- Evaluation lemma for `bandwidthSumCLM`. -/
@[simp, grind =] lemma bandwidthSumCLM_apply (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    bandwidthSumCLM x = x.2 0 + x.2 1 + x.2 2 :=
  congr_fun bandwidthSumCLM_def x

/-- Feasibility predicate for the joint spectrum partitioning and power allocation problem
(\ref{eepp}). -/
def IsFeasible {J : ℕ} (net : SemiISaCNetwork J) (P τ : Fin 3 → ℝ) : Prop :=
  (∀ s, 0 < P s) ∧ (∀ s, 0 < τ s) ∧
    net.qosRadar ≤ net.mi1 (P 0) (τ 0) ∧
    net.qosComm ≤ net.rate2d (P 1) (τ 1) ∧
    net.qosRadar ≤ net.mi2u (P 1) (τ 1) ∧
    net.qosComm ≤ net.rate3 (P 2) (τ 2) ∧
    τ 0 + τ 1 + τ 2 = 1 ∧
    P 0 + P 1 + P 2 ≤ net.pMax

/-- Definitional unfolding of `IsFeasible`. -/
lemma isFeasible_def {J : ℕ} (net : SemiISaCNetwork J) (P τ : Fin 3 → ℝ) :
    IsFeasible net P τ =
      ((∀ s, 0 < P s) ∧ (∀ s, 0 < τ s) ∧
        net.qosRadar ≤ net.mi1 (P 0) (τ 0) ∧
        net.qosComm ≤ net.rate2d (P 1) (τ 1) ∧
        net.qosRadar ≤ net.mi2u (P 1) (τ 1) ∧
        net.qosComm ≤ net.rate3 (P 2) (τ 2) ∧
        τ 0 + τ 1 + τ 2 = 1 ∧
        P 0 + P 1 + P 2 ≤ net.pMax) := by
  rw [IsFeasible]

/-- Characterization of `IsFeasible`. -/
@[simp, grind =] lemma isFeasible_iff {J : ℕ} (net : SemiISaCNetwork J) (P τ : Fin 3 → ℝ) :
    IsFeasible net P τ ↔
      (∀ s, 0 < P s) ∧ (∀ s, 0 < τ s) ∧
        net.qosRadar ≤ net.mi1 (P 0) (τ 0) ∧
        net.qosComm ≤ net.rate2d (P 1) (τ 1) ∧
        net.qosRadar ≤ net.mi2u (P 1) (τ 1) ∧
        net.qosComm ≤ net.rate3 (P 2) (τ 2) ∧
        τ 0 + τ 1 + τ 2 = 1 ∧
        P 0 + P 1 + P 2 ≤ net.pMax := by
  rw [isFeasible_def]

/-- Feasible allocation set `{(P, τ) | IsFeasible net P τ}` of (\ref{eepp}). -/
def feasibleSet {J : ℕ} (net : SemiISaCNetwork J) : Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  {x | IsFeasible net x.1 x.2}

/-- Definitional unfolding of `feasibleSet`. -/
lemma feasibleSet_def {J : ℕ} (net : SemiISaCNetwork J) :
    feasibleSet net = {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) | IsFeasible net x.1 x.2} := by
  rw [feasibleSet]

/-- Membership characterization for `feasibleSet`. -/
@[simp, grind =] lemma mem_feasibleSet_iff {J : ℕ} (net : SemiISaCNetwork J)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    x ∈ feasibleSet net ↔ IsFeasible net x.1 x.2 := by
  rw [feasibleSet_def, Set.mem_ofPred_eq]

/-- Exact equivalence between `IsFeasible net P τ` and standard-form convex feasibility
`Optimization.IsStdConvexFeasible posOrthant (ineqConstraints net) bandwidthSumCLM 1 (P, τ)`. -/
theorem isFeasible_iff_isStdConvexFeasible {J : ℕ} (net : SemiISaCNetwork J)
    (P τ : Fin 3 → ℝ) :
    IsFeasible net P τ ↔
      Optimization.IsStdConvexFeasible posOrthant (ineqConstraints net)
        bandwidthSumCLM 1 (P, τ) := by
  rw [isFeasible_iff, Optimization.isStdConvexFeasible_iff, mem_posOrthant_iff,
    bandwidthSumCLM_apply, sub_eq_zero]
  constructor
  · rintro ⟨hP, hτ, h0, h1, h2, h3, hsum, hpmax⟩
    refine ⟨⟨hP, hτ⟩, fun i ↦ ?_, hsum⟩
    fin_cases i
    · simpa [ineqConstraints_zero, sub_nonpos] using h0
    · simpa [ineqConstraints_one, sub_nonpos] using h1
    · simpa [ineqConstraints_two, sub_nonpos] using h2
    · simpa [ineqConstraints_three, sub_nonpos] using h3
    · simpa [ineqConstraints_four, sub_nonpos] using hpmax
  · rintro ⟨⟨hP, hτ⟩, hIneq, hsum⟩
    have h0 := hIneq 0
    have h1 := hIneq 1
    have h2 := hIneq 2
    have h3 := hIneq 3
    have h4 := hIneq 4
    simp only [ineqConstraints_zero, ineqConstraints_one, ineqConstraints_two,
      ineqConstraints_three, ineqConstraints_four, sub_nonpos] at h0 h1 h2 h3 h4
    exact ⟨hP, hτ, h0, h1, h2, h3, hsum, h4⟩

/-- Exact identity equating `feasibleSet net` with `Optimization.stdConvexFeasibleSet`. -/
theorem feasibleSet_eq_stdConvexFeasibleSet {J : ℕ} (net : SemiISaCNetwork J) :
    feasibleSet net =
      Optimization.stdConvexFeasibleSet posOrthant (ineqConstraints net) bandwidthSumCLM 1 := by
  ext x
  rw [mem_feasibleSet_iff, Optimization.mem_stdConvexFeasibleSet_iff,
    isFeasible_iff_isStdConvexFeasible]

/-- Every feasible allocation lies in the strict positive orthant `posOrthant`. -/
theorem feasibleSet_subset_posOrthant {J : ℕ} (net : SemiISaCNetwork J) :
    feasibleSet net ⊆ posOrthant := fun x hx ↦ by
  rw [mem_feasibleSet_iff, isFeasible_iff] at hx
  rw [mem_posOrthant_iff]
  exact ⟨hx.1, hx.2.1⟩

/-- Every feasible `(P, τ)` belongs to `dom M` and `dom K` (`0 < τ s ≤ 1`, `0 < P s ≤ pMax`). -/
theorem feasibleSet_mem_dom {J : ℕ} {net : SemiISaCNetwork J}
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net) (s : Fin 3) :
    (0 < x.2 s ∧ x.2 s ≤ 1) ∧ (0 < x.1 s ∧ x.1 s ≤ net.pMax) := by
  rw [mem_feasibleSet_iff, isFeasible_iff] at hx
  rcases hx with ⟨hP, hτ, _, _, _, _, hsum, hpmax⟩
  refine ⟨⟨hτ s, ?_⟩, ⟨hP s, ?_⟩⟩ <;> fin_cases s <;> dsimp <;>
    linarith [hτ 0, hτ 1, hτ 2, hP 0, hP 1, hP 2]

/-! ### 2. Joint Convexity of (\ref{eepp}) and Local-to-Global Optimality -/

/-- Each inequality constraint `ineqConstraints net i` is convex on `posOrthant`. -/
theorem convexOn_ineqConstraints {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (i : Fin 5) : ConvexOn ℝ posOrthant (ineqConstraints net i) := by
  fin_cases i
  · exact ((convexOn_const net.qosRadar convex_posOrthant).sub (concaveOn_mi1 hnet)).congr
      fun x _ ↦ (ineqConstraints_zero net x).symm
  · exact ((convexOn_const net.qosComm convex_posOrthant).sub (concaveOn_rate2d hnet)).congr
      fun x _ ↦ (ineqConstraints_one net x).symm
  · exact ((convexOn_const net.qosRadar convex_posOrthant).sub (concaveOn_mi2u hnet)).congr
      fun x _ ↦ (ineqConstraints_two net x).symm
  · exact ((convexOn_const net.qosComm convex_posOrthant).sub (concaveOn_rate3 hnet)).congr
      fun x _ ↦ (ineqConstraints_three net x).symm
  · change ConvexOn ℝ posOrthant (ineqConstraints net 4)
    refine ⟨convex_posOrthant, fun x _ y _ a b _ _ hab ↦ le_of_eq ?_⟩
    simp only [ineqConstraints_four, smul_eq_mul, Prod.fst_add, Prod.smul_fst,
      Pi.add_apply, Pi.smul_apply]
    linear_combination net.pMax * hab

/-- Convexity of `feasibleSet net` via `Optimization.convex_stdConvexFeasibleSet`. -/
theorem convex_feasibleSet {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    Convex ℝ (feasibleSet net) := by
  rw [feasibleSet_eq_stdConvexFeasibleSet]
  exact Optimization.convex_stdConvexFeasibleSet convex_posOrthant (convexOn_ineqConstraints hnet)

/-- Joint convexity of the negated objective `-net.aggregateUtility` on `posOrthant`. -/
theorem convexOn_neg_aggregateUtility {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    ConvexOn ℝ posOrthant (fun x ↦ -net.aggregateUtility x.1 x.2) :=
  (concaveOn_aggregateUtility hnet).neg

/-- Joint concavity of `aggregateUtility` on the convex feasible set `feasibleSet net`. -/
theorem concaveOn_aggregateUtility_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) :
    ConcaveOn ℝ (feasibleSet net) (fun x ↦ net.aggregateUtility x.1 x.2) :=
  (concaveOn_aggregateUtility hnet).subset (feasibleSet_subset_posOrthant net)
    (convex_feasibleSet hnet)

/-- Continuity of `aggregateUtility` on `feasibleSet net`. -/
theorem continuousOn_aggregateUtility_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) :
    ContinuousOn (fun x ↦ net.aggregateUtility x.1 x.2) (feasibleSet net) :=
  (continuousOn_aggregateUtility hnet).mono (feasibleSet_subset_posOrthant net)

/-- Any local maximizer of `aggregateUtility` on `feasibleSet net` is a global maximizer of
(\ref{eepp}). -/
theorem isMaxOn_aggregateUtility_of_isLocalMaxOn {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net)
    (hloc : IsLocalMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility y.1 y.2)
      (feasibleSet net) x) :
    IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility y.1 y.2)
      (feasibleSet net) x :=
  IsMaxOn.of_isLocalMaxOn_of_concaveOn hx hloc (concaveOn_aggregateUtility_feasibleSet hnet)

/-- Any local minimizer of `-aggregateUtility` on `feasibleSet net` is a global minimizer. -/
theorem isMinOn_neg_aggregateUtility_of_isLocalMinOn {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net)
    (hloc : IsLocalMinOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
      (feasibleSet net) x) :
    IsMinOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
      (feasibleSet net) x :=
  IsMinOn.of_isLocalMinOn_of_convexOn hx hloc
    ((convexOn_neg_aggregateUtility hnet).subset (feasibleSet_subset_posOrthant net)
      (convex_feasibleSet hnet))

/-! ### 3. Compactness, Global Attainment, and Power-Budget Monotonicity -/

private lemma miFun_le_sqrt_mul {W a b c Pmax x q : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 < x) (hx1 : x ≤ 1) (hq0 : 0 ≤ q) (hqP : q ≤ Pmax) :
    miFun W a b c x q ≤ (2 * W * Real.sqrt (1 + a * Pmax / c) / Real.log 2) * Real.sqrt x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hu : 0 ≤ a * Pmax / c := by
    have hP0 : 0 ≤ Pmax := hq0.trans hqP
    positivity
  have hden_pos : 0 < c * x := mul_pos hc hx
  have hden_le : c * x ≤ b * q + c * x := le_add_of_nonneg_left (mul_nonneg hb hq0)
  have harg1 : 1 ≤ 1 + a * q / (b * q + c * x) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg ha hq0) (hden_pos.le.trans hden_le))
  have hratio : a * q / (b * q + c * x) ≤ (a * Pmax / c) / x := by
    have h1 : a * q / (b * q + c * x) ≤ a * q / (c * x) :=
      div_le_div_of_nonneg_left (mul_nonneg ha hq0) hden_pos hden_le
    have h2 : a * q / (c * x) ≤ a * Pmax / (c * x) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hqP ha) hden_pos.le
    calc
      a * q / (b * q + c * x) ≤ a * q / (c * x) := h1
      _ ≤ a * Pmax / (c * x) := h2
      _ = (a * Pmax / c) / x := by ring
  have hinv : 1 ≤ 1 / x := (one_le_div hx).2 hx1
  have harg_le : 1 + a * q / (b * q + c * x) ≤ (1 + a * Pmax / c) / x := by
    calc
      1 + a * q / (b * q + c * x) ≤ 1 / x + (a * Pmax / c) / x := add_le_add hinv hratio
      _ = (1 + a * Pmax / c) / x := by ring
  have hlog_le : Real.log (1 + a * q / (b * q + c * x)) ≤
      Real.log ((1 + a * Pmax / c) / x) :=
    Real.log_le_log (by linarith) harg_le
  have hy_pos : 0 < (1 + a * Pmax / c) / x := div_pos (by linarith) hx
  have hsqrt_log : Real.log ((1 + a * Pmax / c) / x) ≤
      2 * Real.sqrt ((1 + a * Pmax / c) / x) := by
    have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy_pos)
    have hsq := Real.log_sqrt hy_pos.le
    linarith
  have hsqrt_div : Real.sqrt ((1 + a * Pmax / c) / x) =
      Real.sqrt (1 + a * Pmax / c) / Real.sqrt x :=
    Real.sqrt_div (by linarith) x
  have hsqrt_x : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hmul_x : x * (2 * (Real.sqrt (1 + a * Pmax / c) / Real.sqrt x)) =
      2 * Real.sqrt (1 + a * Pmax / c) * Real.sqrt x := by
    have hxx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    field_simp [hsqrt_x.ne']
    rw [hxx]; ring
  rw [miFun_apply, Real.logb]
  calc
    W * x * (Real.log (1 + a * q / (b * q + c * x)) / Real.log 2)
        ≤ (W / Real.log 2) * (x * Real.log ((1 + a * Pmax / c) / x)) := by
          have h1 := mul_le_mul_of_nonneg_left hlog_le (div_nonneg (mul_nonneg hW hx.le) hlog2.le)
          linarith [show W * x * (Real.log (1 + a * q / (b * q + c * x)) / Real.log 2) =
            W * x / Real.log 2 * Real.log (1 + a * q / (b * q + c * x)) by ring,
            show W * x / Real.log 2 * Real.log ((1 + a * Pmax / c) / x) =
            (W / Real.log 2) * (x * Real.log ((1 + a * Pmax / c) / x)) by ring]
    _ ≤ (W / Real.log 2) * (x * (2 * (Real.sqrt (1 + a * Pmax / c) / Real.sqrt x))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hx.le)
            (div_nonneg hW hlog2.le)
          rwa [← hsqrt_div]
    _ = (2 * W * Real.sqrt (1 + a * Pmax / c) / Real.log 2) * Real.sqrt x := by
          rw [hmul_x]; ring

private lemma tau_ge_of_le_miFun {W a b c Pmax R x q : ℝ} (hW : 0 < W) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 < c) (hx : 0 < x) (hx1 : x ≤ 1) (hq0 : 0 ≤ q) (hqP : q ≤ Pmax)
    (hR : 0 ≤ R) (hmi : R ≤ miFun W a b c x q) :
    (R * Real.log 2 / (2 * W * Real.sqrt (1 + a * Pmax / c))) ^ 2 ≤ x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hP0 : 0 ≤ Pmax := hq0.trans hqP
  have hrad : 0 < 1 + a * Pmax / c := by positivity
  have hK : 0 < 2 * W * Real.sqrt (1 + a * Pmax / c) := by positivity
  have hbd := hmi.trans (miFun_le_sqrt_mul hW.le ha hb hc hx hx1 hq0 hqP)
  have h1 := mul_le_mul_of_nonneg_right hbd hlog2.le
  have h2 : (2 * W * Real.sqrt (1 + a * Pmax / c) / Real.log 2) * Real.sqrt x * Real.log 2 =
      Real.sqrt x * (2 * W * Real.sqrt (1 + a * Pmax / c)) := by
    field_simp [hlog2.ne']
  rw [h2] at h1
  have hsqrt_le : R * Real.log 2 / (2 * W * Real.sqrt (1 + a * Pmax / c)) ≤ Real.sqrt x :=
    (div_le_iff₀ hK).2 h1
  have hB0 : 0 ≤ R * Real.log 2 / (2 * W * Real.sqrt (1 + a * Pmax / c)) := by positivity
  have hsq : (R * Real.log 2 / (2 * W * Real.sqrt (1 + a * Pmax / c))) ^ 2 ≤
      (Real.sqrt x) ^ 2 := by
    nlinarith
  rwa [Real.sq_sqrt hx.le] at hsq

private lemma miFun_le_lin_mul {W a b c x q : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 < x) (hq0 : 0 ≤ q) :
    miFun W a b c x q ≤ (W * a / (c * Real.log 2)) * q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < c * x := mul_pos hc hx
  have hden_le : c * x ≤ b * q + c * x := le_add_of_nonneg_left (mul_nonneg hb hq0)
  have harg1 : 1 ≤ 1 + a * q / (b * q + c * x) :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg ha hq0) (hden_pos.le.trans hden_le))
  have harg_le : 1 + a * q / (b * q + c * x) ≤ 1 + a * q / (c * x) :=
    add_le_add_right (div_le_div_of_nonneg_left (mul_nonneg ha hq0) hden_pos hden_le) 1
  have hlog_le : Real.log (1 + a * q / (b * q + c * x)) ≤ Real.log (1 + a * q / (c * x)) :=
    Real.log_le_log (by linarith) harg_le
  have hlin : Real.log (1 + a * q / (c * x)) ≤ a * q / (c * x) := by
    have hpos : 0 < 1 + a * q / (c * x) := by positivity
    linarith [Real.log_le_sub_one_of_pos hpos]
  rw [miFun_apply, Real.logb]
  have hmul : W * x * (Real.log (1 + a * q / (b * q + c * x)) / Real.log 2) ≤
      W * x * ((a * q / (c * x)) / Real.log 2) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hlog_le.trans hlin) hlog2.le) (mul_nonneg hW hx.le)
  refine hmul.trans_eq ?_
  field_simp [hc.ne', hx.ne', hlog2.ne']

private lemma q_ge_of_le_miFun {W a b c R x q : ℝ} (hW : 0 < W) (ha : 0 < a) (hb : 0 ≤ b)
    (hc : 0 < c) (hx : 0 < x) (hq0 : 0 ≤ q) (hmi : R ≤ miFun W a b c x q) :
    R * c * Real.log 2 / (W * a) ≤ q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hclog : 0 < c * Real.log 2 := mul_pos hc hlog2
  have hbd := hmi.trans (miFun_le_lin_mul hW.le ha.le hb hc hx hq0)
  have h1 := mul_le_mul_of_nonneg_right hbd hclog.le
  have h2 : (W * a / (c * Real.log 2) * q) * (c * Real.log 2) = q * (W * a) := by
    field_simp [hclog.ne']
  rw [h2] at h1
  exact (div_le_iff₀ (mul_pos hW ha)).2 (by linarith)

/-- Explicit positive lower bound on each bandwidth allocation $\tau_s$ for feasible points under
positive QoS thresholds (`0 < net.qosRadar`, `0 < net.qosComm`). -/
noncomputable def tauMin {J : ℕ} (net : SemiISaCNetwork J) : ℝ :=
  min
    ((net.qosRadar * Real.log 2 /
      (2 * net.bandwidth * Real.sqrt (1 + net.radarCoeffA1 * net.pMax / net.radarCoeffC))) ^ 2)
    (min
      ((net.qosComm * Real.log 2 /
        (2 * net.bandwidth *
          Real.sqrt (1 + net.commCoeffD2 * net.pMax / net.commCoeffE))) ^ 2)
      ((net.qosComm * Real.log 2 /
        (2 * net.bandwidth *
          Real.sqrt (1 + net.commCoeffD3 * net.pMax / net.commCoeffE))) ^ 2))

/-- Definitional unfolding of `tauMin`. -/
lemma tauMin_def {J : ℕ} (net : SemiISaCNetwork J) :
    tauMin net =
      min
        ((net.qosRadar * Real.log 2 /
          (2 * net.bandwidth *
            Real.sqrt (1 + net.radarCoeffA1 * net.pMax / net.radarCoeffC))) ^ 2)
        (min
          ((net.qosComm * Real.log 2 /
            (2 * net.bandwidth *
              Real.sqrt (1 + net.commCoeffD2 * net.pMax / net.commCoeffE))) ^ 2)
          ((net.qosComm * Real.log 2 /
            (2 * net.bandwidth *
              Real.sqrt (1 + net.commCoeffD3 * net.pMax / net.commCoeffE))) ^ 2)) := by
  rw [tauMin]

/-- Strict positivity of `tauMin net` under `IsPhysical` and positive QoS thresholds. -/
theorem tauMin_pos {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm) : 0 < tauMin net := by
  have hpmax : 0 < net.pMax := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.2.1
  have hW : 0 < net.bandwidth := ((isPhysical_iff net).1 hnet).1
  have ha1 : 0 ≤ net.radarCoeffA1 := radarCoeffA1_nonneg hnet
  have hd2 : 0 ≤ net.commCoeffD2 := commCoeffD2_nonneg hnet
  have hd3 : 0 ≤ net.commCoeffD3 := commCoeffD3_nonneg hnet
  have hcR : 0 < net.radarCoeffC := radarCoeffC_pos hnet
  have hcE : 0 < net.commCoeffE := commCoeffE_pos hnet
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq1 : 0 < 1 + net.radarCoeffA1 * net.pMax / net.radarCoeffC := by positivity
  have hsq2 : 0 < 1 + net.commCoeffD2 * net.pMax / net.commCoeffE := by positivity
  have hsq3 : 0 < 1 + net.commCoeffD3 * net.pMax / net.commCoeffE := by positivity
  rw [tauMin_def]
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Explicit positive lower bound on each transmit power $P_s$ for feasible points under
`IsPhysical`, `HasPosGains`, and positive QoS thresholds. -/
noncomputable def powMin {J : ℕ} (net : SemiISaCNetwork J) : ℝ :=
  min
    (net.qosRadar * net.radarCoeffC * Real.log 2 / (net.bandwidth * net.radarCoeffA1))
    (min
      (net.qosComm * net.commCoeffE * Real.log 2 / (net.bandwidth * net.commCoeffD2))
      (net.qosComm * net.commCoeffE * Real.log 2 / (net.bandwidth * net.commCoeffD3)))

/-- Definitional unfolding of `powMin`. -/
lemma powMin_def {J : ℕ} (net : SemiISaCNetwork J) :
    powMin net =
      min
        (net.qosRadar * net.radarCoeffC * Real.log 2 / (net.bandwidth * net.radarCoeffA1))
        (min
          (net.qosComm * net.commCoeffE * Real.log 2 / (net.bandwidth * net.commCoeffD2))
          (net.qosComm * net.commCoeffE * Real.log 2 / (net.bandwidth * net.commCoeffD3))) := by
  rw [powMin]

/-- Strict positivity of `powMin net` under `IsPhysical`, `HasPosGains`, and positive QoS. -/
theorem powMin_pos {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm) : 0 < powMin net := by
  have hW : 0 < net.bandwidth := ((isPhysical_iff net).1 hnet).1
  have ha1 : 0 < net.radarCoeffA1 := radarCoeffA1_pos hnet hg
  have hd2 : 0 < net.commCoeffD2 := commCoeffD2_pos hnet hg
  have hd3 : 0 < net.commCoeffD3 := commCoeffD3_pos hnet hg
  have hcR : 0 < net.radarCoeffC := radarCoeffC_pos hnet
  have hcE : 0 < net.commCoeffE := commCoeffE_pos hnet
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [powMin_def]
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Every feasible bandwidth share satisfies `tauMin net ≤ x.2 s`. -/
theorem feasibleSet_tau_ge_tauMin {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net) (s : Fin 3) :
    tauMin net ≤ x.2 s := by
  have hW : 0 < net.bandwidth := ((isPhysical_iff net).1 hnet).1
  have hqr : 0 ≤ net.qosRadar := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.2.2.1
  have hqc : 0 ≤ net.qosComm := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.2.2.2.1
  have hxdom := fun t ↦ feasibleSet_mem_dom hx t
  rw [mem_feasibleSet_iff, isFeasible_iff] at hx
  rcases hx with ⟨_, _, hC1, hC2, _, hC4, _⟩
  rw [tauMin_def]
  fin_cases s
  · refine (min_le_left _ _).trans ?_
    rw [mi1_eq_miFun] at hC1
    exact tau_ge_of_le_miFun hW (radarCoeffA1_nonneg hnet) (radarCoeffB_nonneg hnet)
      (radarCoeffC_pos hnet) (hxdom 0).1.1 (hxdom 0).1.2 (hxdom 0).2.1.le (hxdom 0).2.2 hqr hC1
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    rw [rate2d_eq_rateFun, rateFun_eq_miFun_zero] at hC2
    exact tau_ge_of_le_miFun hW (commCoeffD2_nonneg hnet) le_rfl (commCoeffE_pos hnet)
      (hxdom 1).1.1 (hxdom 1).1.2 (hxdom 1).2.1.le (hxdom 1).2.2 hqc hC2
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    rw [rate3_eq_rateFun, rateFun_eq_miFun_zero] at hC4
    exact tau_ge_of_le_miFun hW (commCoeffD3_nonneg hnet) le_rfl (commCoeffE_pos hnet)
      (hxdom 2).1.1 (hxdom 2).1.2 (hxdom 2).2.1.le (hxdom 2).2.2 hqc hC4

/-- Every feasible power allocation satisfies `powMin net ≤ x.1 s`. -/
theorem feasibleSet_pow_ge_powMin {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) {x : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hx : x ∈ feasibleSet net)
    (s : Fin 3) : powMin net ≤ x.1 s := by
  have hW : 0 < net.bandwidth := ((isPhysical_iff net).1 hnet).1
  have hxdom := fun t ↦ feasibleSet_mem_dom hx t
  rw [mem_feasibleSet_iff, isFeasible_iff] at hx
  rcases hx with ⟨_, _, hC1, hC2, _, hC4, _⟩
  rw [powMin_def]
  fin_cases s
  · refine (min_le_left _ _).trans ?_
    rw [mi1_eq_miFun] at hC1
    exact q_ge_of_le_miFun hW (radarCoeffA1_pos hnet hg) (radarCoeffB_nonneg hnet)
      (radarCoeffC_pos hnet) (hxdom 0).1.1 (hxdom 0).2.1.le hC1
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    rw [rate2d_eq_rateFun, rateFun_eq_miFun_zero] at hC2
    exact q_ge_of_le_miFun hW (commCoeffD2_pos hnet hg) le_rfl (commCoeffE_pos hnet)
      (hxdom 1).1.1 (hxdom 1).2.1.le hC2
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    rw [rate3_eq_rateFun, rateFun_eq_miFun_zero] at hC4
    exact q_ge_of_le_miFun hW (commCoeffD3_pos hnet hg) le_rfl (commCoeffE_pos hnet)
      (hxdom 2).1.1 (hxdom 2).2.1.le hC4

/-- Compact bounding hyperrectangle `[powMin net, net.pMax]³ × [tauMin net, 1]³`. -/
noncomputable def feasibleBox {J : ℕ} (net : SemiISaCNetwork J) :
    Set ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  (Set.pi Set.univ fun (_ : Fin 3) ↦ Icc (powMin net) net.pMax) ×ˢ
    (Set.pi Set.univ fun (_ : Fin 3) ↦ Icc (tauMin net) 1)

/-- Definitional unfolding of `feasibleBox`. -/
lemma feasibleBox_def {J : ℕ} (net : SemiISaCNetwork J) :
    feasibleBox net =
      (Set.pi Set.univ fun (_ : Fin 3) ↦ Icc (powMin net) net.pMax) ×ˢ
        (Set.pi Set.univ fun (_ : Fin 3) ↦ Icc (tauMin net) 1) := by
  rw [feasibleBox]

/-- Membership characterization for `feasibleBox`. -/
@[simp, grind =] lemma mem_feasibleBox_iff {J : ℕ} (net : SemiISaCNetwork J)
    (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    x ∈ feasibleBox net ↔
      (∀ s, powMin net ≤ x.1 s ∧ x.1 s ≤ net.pMax) ∧
        (∀ s, tauMin net ≤ x.2 s ∧ x.2 s ≤ 1) := by
  rw [feasibleBox_def, Set.mem_prod, Set.mem_pi, Set.mem_pi]
  simp only [Set.mem_univ, forall_true_left, mem_Icc]

/-- Compactness of `feasibleBox net`. -/
theorem isCompact_feasibleBox {J : ℕ} (net : SemiISaCNetwork J) :
    IsCompact (feasibleBox net) := by
  rw [feasibleBox_def]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-- Closedness of `feasibleBox net`. -/
theorem isClosed_feasibleBox {J : ℕ} (net : SemiISaCNetwork J) :
    IsClosed (feasibleBox net) :=
  (isCompact_feasibleBox net).isClosed

/-- Under positive QoS and gains, `feasibleBox net` lies inside `posOrthant`. -/
theorem feasibleBox_subset_posOrthant {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) : feasibleBox net ⊆ posOrthant := fun x hx ↦ by
  rw [mem_feasibleBox_iff] at hx
  rw [mem_posOrthant_iff]
  exact ⟨fun s ↦ (powMin_pos hnet hg hr hc).trans_le (hx.1 s).1,
    fun s ↦ (tauMin_pos hnet hr hc).trans_le (hx.2 s).1⟩

/-- Every feasible point lies inside `feasibleBox net`. -/
theorem feasibleSet_subset_feasibleBox {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) :
    feasibleSet net ⊆ feasibleBox net := fun x hx ↦ by
  rw [mem_feasibleBox_iff]
  refine ⟨fun s ↦ ⟨feasibleSet_pow_ge_powMin hnet hg hx s, (feasibleSet_mem_dom hx s).2.2⟩,
    fun s ↦ ⟨feasibleSet_tau_ge_tauMin hnet hx s, (feasibleSet_mem_dom hx s).1.2⟩⟩

/-- Closedness of `feasibleSet net` under `IsPhysical`, `HasPosGains`, and positive QoS. -/
theorem isClosed_feasibleSet {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm) :
    IsClosed (feasibleSet net) := by
  let B := feasibleBox net
  have hB_closed : IsClosed B := isClosed_feasibleBox net
  have hB_pos : B ⊆ posOrthant := feasibleBox_subset_posOrthant hnet hg hr hc
  have hEq : feasibleSet net =
      {x ∈ B | net.qosRadar ≤ net.mi1 (x.1 0) (x.2 0)} ∩
      {x ∈ B | net.qosComm ≤ net.rate2d (x.1 1) (x.2 1)} ∩
      {x ∈ B | net.qosRadar ≤ net.mi2u (x.1 1) (x.2 1)} ∩
      {x ∈ B | net.qosComm ≤ net.rate3 (x.1 2) (x.2 2)} ∩
      {x ∈ B | x.2 0 + x.2 1 + x.2 2 = 1} ∩
      {x ∈ B | x.1 0 + x.1 1 + x.1 2 ≤ net.pMax} := by
    ext x
    constructor
    · intro hx
      have hxB : x ∈ B := feasibleSet_subset_feasibleBox hnet hg hx
      rw [mem_feasibleSet_iff, isFeasible_iff] at hx
      rcases hx with ⟨_, _, h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨⟨⟨⟨⟨hxB, h1⟩, ⟨hxB, h2⟩⟩, ⟨hxB, h3⟩⟩, ⟨hxB, h4⟩⟩, ⟨hxB, h5⟩⟩, ⟨hxB, h6⟩⟩
    · rintro ⟨⟨⟨⟨⟨⟨hxB, h1⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩, ⟨_, h4⟩⟩, ⟨_, h5⟩⟩, ⟨_, h6⟩⟩
      have hxPos := (mem_posOrthant_iff x).1 (hB_pos hxB)
      rw [mem_feasibleSet_iff, isFeasible_iff]
      exact ⟨hxPos.1, hxPos.2, h1, h2, h3, h4, h5, h6⟩
  rw [hEq]
  have hc1 : IsClosed {x ∈ B | net.qosRadar ≤ net.mi1 (x.1 0) (x.2 0)} :=
    hB_closed.isClosed_le continuousOn_const ((continuousOn_mi1 hnet).mono hB_pos)
  have hc2 : IsClosed {x ∈ B | net.qosComm ≤ net.rate2d (x.1 1) (x.2 1)} :=
    hB_closed.isClosed_le continuousOn_const ((continuousOn_rate2d hnet).mono hB_pos)
  have hc3 : IsClosed {x ∈ B | net.qosRadar ≤ net.mi2u (x.1 1) (x.2 1)} :=
    hB_closed.isClosed_le continuousOn_const ((continuousOn_mi2u hnet).mono hB_pos)
  have hc4 : IsClosed {x ∈ B | net.qosComm ≤ net.rate3 (x.1 2) (x.2 2)} :=
    hB_closed.isClosed_le continuousOn_const ((continuousOn_rate3 hnet).mono hB_pos)
  have hc5 : IsClosed {x ∈ B | x.2 0 + x.2 1 + x.2 2 = 1} :=
    hB_closed.isClosed_eq bandwidthSumCLM.continuous.continuousOn continuousOn_const
  have hc6 : IsClosed {x ∈ B | x.1 0 + x.1 1 + x.1 2 ≤ net.pMax} :=
    hB_closed.isClosed_le
      ((((continuous_apply 0).comp continuous_fst).add
        ((continuous_apply 1).comp continuous_fst)).add
        ((continuous_apply 2).comp continuous_fst)).continuousOn continuousOn_const
  exact ((((hc1.inter hc2).inter hc3).inter hc4).inter hc5).inter hc6

/-- **Compactness of the feasible set** `feasibleSet net` under `IsPhysical`, `HasPosGains`,
and positive QoS thresholds (`0 < net.qosRadar`, `0 < net.qosComm`). -/
theorem isCompact_feasibleSet {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm) :
    IsCompact (feasibleSet net) :=
  (isCompact_feasibleBox net).of_isClosed_subset
    (isClosed_feasibleSet hnet hg hr hc) (feasibleSet_subset_feasibleBox hnet hg)

/-- **Global attainment of (\ref{eepp})**: if `feasibleSet net` is nonempty under `IsPhysical`,
`HasPosGains`, and positive QoS thresholds, then `aggregateUtility` attains its global maximum. -/
theorem exists_isMaxOn_aggregateUtility {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) :
    ∃ x ∈ feasibleSet net,
      IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility y.1 y.2)
        (feasibleSet net) x :=
  (isCompact_feasibleSet hnet hg hr hc).exists_isMaxOn hne
    (continuousOn_aggregateUtility_feasibleSet hnet)

/-- Boundedness above of `aggregateUtility` on `feasibleSet net` under `IsPhysical`. -/
theorem bddAbove_aggregateUtility_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) :
    BddAbove ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility x.1 x.2) ''
      feasibleSet net) := by
  have hW : 0 ≤ net.bandwidth := ((isPhysical_iff net).1 hnet).1.le
  have hΓ := ((isPhysical_iff net).1 hnet).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Cmi1 := 2 * net.bandwidth * Real.sqrt (1 + net.radarCoeffA1 * net.pMax / net.radarCoeffC) /
    Real.log 2
  let Cr2d := 2 * net.bandwidth * Real.sqrt (1 + net.commCoeffD2 * net.pMax / net.commCoeffE) /
    Real.log 2
  let Cmi2 := 2 * net.bandwidth * Real.sqrt (1 + net.radarCoeffA2 * net.pMax / net.radarCoeffC) /
    Real.log 2
  let Cr3 := 2 * net.bandwidth * Real.sqrt (1 + net.commCoeffD3 * net.pMax / net.commCoeffE) /
    Real.log 2
  refine ⟨net.priority 0 * Cmi1 + net.priority 1 * (Cr2d + Cmi2) + net.priority 2 * Cr3, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hdom := fun s ↦ feasibleSet_mem_dom hx s
  have hsqrt_le : ∀ s, Real.sqrt (x.2 s) ≤ 1 := fun s ↦
    (Real.sqrt_le_sqrt (hdom s).1.2).trans (by norm_num)
  have hC1 : 0 ≤ Cmi1 := by
    have hcR := radarCoeffC_pos hnet
    positivity
  have hC2d : 0 ≤ Cr2d := by
    have hcE := commCoeffE_pos hnet
    positivity
  have hC2u : 0 ≤ Cmi2 := by
    have hcR := radarCoeffC_pos hnet
    positivity
  have hC3 : 0 ≤ Cr3 := by
    have hcE := commCoeffE_pos hnet
    positivity
  have hb1 : net.mi1 (x.1 0) (x.2 0) ≤ Cmi1 := by
    rw [mi1_eq_miFun]
    exact (miFun_le_sqrt_mul hW (radarCoeffA1_nonneg hnet) (radarCoeffB_nonneg hnet)
      (radarCoeffC_pos hnet) (hdom 0).1.1 (hdom 0).1.2 (hdom 0).2.1.le (hdom 0).2.2).trans
      (mul_le_of_le_one_right hC1 (hsqrt_le 0))
  have hb2d : net.rate2d (x.1 1) (x.2 1) ≤ Cr2d := by
    rw [rate2d_eq_rateFun, rateFun_eq_miFun_zero]
    exact (miFun_le_sqrt_mul hW (commCoeffD2_nonneg hnet) le_rfl (commCoeffE_pos hnet)
      (hdom 1).1.1 (hdom 1).1.2 (hdom 1).2.1.le (hdom 1).2.2).trans
      (mul_le_of_le_one_right hC2d (hsqrt_le 1))
  have hb2u : net.mi2u (x.1 1) (x.2 1) ≤ Cmi2 := by
    rw [mi2u_eq_miFun]
    exact (miFun_le_sqrt_mul hW (radarCoeffA2_nonneg hnet) (radarCoeffB_nonneg hnet)
      (radarCoeffC_pos hnet) (hdom 1).1.1 (hdom 1).1.2 (hdom 1).2.1.le (hdom 1).2.2).trans
      (mul_le_of_le_one_right hC2u (hsqrt_le 1))
  have hb3 : net.rate3 (x.1 2) (x.2 2) ≤ Cr3 := by
    rw [rate3_eq_rateFun, rateFun_eq_miFun_zero]
    exact (miFun_le_sqrt_mul hW (commCoeffD3_nonneg hnet) le_rfl (commCoeffE_pos hnet)
      (hdom 2).1.1 (hdom 2).1.2 (hdom 2).2.1.le (hdom 2).2.2).trans
      (mul_le_of_le_one_right hC3 (hsqrt_le 2))
  dsimp only
  rw [aggregateUtility_def]
  have hm0 := mul_le_mul_of_nonneg_left hb1 (hΓ 0)
  have hm1 := mul_le_mul_of_nonneg_left (add_le_add hb2d hb2u) (hΓ 1)
  have hm2 := mul_le_mul_of_nonneg_left hb3 (hΓ 2)
  linarith

/-- Increasing the power budget $P_{\max}$ enlarges the feasible set (`Writeup.tex:367`). -/
theorem feasibleSet_mono_pMax {J : ℕ} (net : SemiISaCNetwork J) {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    feasibleSet {net with pMax := p₁} ⊆ feasibleSet {net with pMax := p₂} := by
  intro x hx
  rw [mem_feasibleSet_iff, isFeasible_iff] at hx ⊢
  rcases hx with ⟨hP, hτ, h1, h2, h3, h4, h5, h6⟩
  refine ⟨hP, hτ, ?_, ?_, ?_, ?_, h5, h6.trans hp⟩
  · simpa [mi1_def, scnr1_def, radarPathLoss_def, target1Gain_def, clutterCoeff_def,
      clutterGain_def, noiseVar_def] using h1
  · simpa [rate2d_def, snr2d_def, commPathLoss_def, noiseVar_def] using h2
  · simpa [mi2u_def, scnr2u_def, radarPathLoss_def, target2Gain_def, clutterCoeff_def,
      clutterGain_def, noiseVar_def] using h3
  · simpa [rate3_def, snr3_def, commPathLoss_def, noiseVar_def] using h4

/-- Modifying `pMax` leaves `aggregateUtility` unchanged. -/
@[simp, grind =] lemma aggregateUtility_with_pMax {J : ℕ} (net : SemiISaCNetwork J) (p : ℝ)
    (P τ : Fin 3 → ℝ) :
    ({net with pMax := p} : SemiISaCNetwork J).aggregateUtility P τ =
      net.aggregateUtility P τ := by
  simp [aggregateUtility_def, mi1_def, rate2d_def, mi2u_def, rate3_def, scnr1_def, snr2d_def,
    scnr2u_def, snr3_def, radarPathLoss_def, commPathLoss_def, target1Gain_def, target2Gain_def,
    clutterCoeff_def, clutterGain_def, noiseVar_def]

private lemma isPhysical_with_pMax {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {p : ℝ} (hp : 0 < p) : ({net with pMax := p} : SemiISaCNetwork J).IsPhysical := by
  rw [isPhysical_iff] at hnet ⊢
  rcases hnet with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hp, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩

/-- Increasing the power budget $P_{\max}$ increases the optimal aggregate utility
(`Writeup.tex:367`). -/
theorem sSup_aggregateUtility_mono_pMax {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp : p₁ ≤ p₂) :
    sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility x.1 x.2) ''
        feasibleSet {net with pMax := p₁}) ≤
      sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility x.1 x.2) ''
        feasibleSet {net with pMax := p₂}) := by
  have hnet₂ := isPhysical_with_pMax hnet (hp₁.trans_le hp)
  have hbdd₂ : BddAbove ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility x.1 x.2) ''
      feasibleSet {net with pMax := p₂}) := by
    simpa [aggregateUtility_with_pMax] using bddAbove_aggregateUtility_feasibleSet hnet₂
  by_cases hne₁ : (feasibleSet {net with pMax := p₁}).Nonempty
  · exact csSup_le_csSup hbdd₂ (hne₁.image _)
      (Set.image_mono (feasibleSet_mono_pMax net hp))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne₁, Set.image_empty, Real.sSup_empty]
    by_cases hne₂ : (feasibleSet {net with pMax := p₂}).Nonempty
    · obtain ⟨y, hy⟩ := hne₂
      have hyPos := (mem_posOrthant_iff y).1 (feasibleSet_subset_posOrthant _ hy)
      have h0 : 0 ≤ net.aggregateUtility y.1 y.2 :=
        aggregateUtility_nonneg hnet (fun s ↦ (hyPos.1 s).le) (fun s ↦ (hyPos.2 s).le)
      exact h0.trans (le_csSup hbdd₂ ⟨y, hy, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne₂, Set.image_empty, Real.sSup_empty]

/-- Higher minimum sensing/communication QoS thresholds `(R_r, R_c)` shrink the feasible
set (`Writeup.tex:428`). -/
theorem feasibleSet_anti_qos {J : ℕ} (net : SemiISaCNetwork J) {r₁ r₂ c₁ c₂ : ℝ}
    (hr : r₁ ≤ r₂) (hc : c₁ ≤ c₂) :
    feasibleSet {net with qosRadar := r₂, qosComm := c₂} ⊆
      feasibleSet {net with qosRadar := r₁, qosComm := c₁} := by
  intro x hx
  rw [mem_feasibleSet_iff, isFeasible_iff] at hx ⊢
  rcases hx with ⟨hP, hτ, h1, h2, h3, h4, h5, h6⟩
  refine ⟨hP, hτ, ?_, ?_, ?_, ?_, h5, h6⟩
  · simpa [mi1_def, scnr1_def, radarPathLoss_def, target1Gain_def, clutterCoeff_def,
      clutterGain_def, noiseVar_def] using hr.trans h1
  · simpa [rate2d_def, snr2d_def, commPathLoss_def, noiseVar_def] using hc.trans h2
  · simpa [mi2u_def, scnr2u_def, radarPathLoss_def, target2Gain_def, clutterCoeff_def,
      clutterGain_def, noiseVar_def] using hr.trans h3
  · simpa [rate3_def, snr3_def, commPathLoss_def, noiseVar_def] using hc.trans h4

/-- Modifying `qosRadar` and `qosComm` leaves `aggregateUtility` unchanged. -/
@[simp, grind =] lemma aggregateUtility_with_qos {J : ℕ} (net : SemiISaCNetwork J)
    (r c : ℝ) (P τ : Fin 3 → ℝ) :
    ({net with qosRadar := r, qosComm := c} : SemiISaCNetwork J).aggregateUtility P τ =
      net.aggregateUtility P τ := by
  simp [aggregateUtility_def, mi1_def, rate2d_def, mi2u_def, rate3_def, scnr1_def, snr2d_def,
    scnr2u_def, snr3_def, radarPathLoss_def, commPathLoss_def, target1Gain_def, target2Gain_def,
    clutterCoeff_def, clutterGain_def, noiseVar_def]

private lemma isPhysical_with_qos {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ({net with qosRadar := r, qosComm := c} : SemiISaCNetwork J).IsPhysical := by
  rw [isPhysical_iff] at hnet ⊢
  rcases hnet with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _, _, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hr, hc, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22⟩

/-- Higher QoS thresholds `(R_r, R_c)` decrease the optimal aggregate utility
(`Writeup.tex:428`). -/
theorem sSup_aggregateUtility_anti_qos {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {r₁ r₂ c₁ c₂ : ℝ} (hr₁ : 0 ≤ r₁) (hc₁ : 0 ≤ c₁) (hr : r₁ ≤ r₂) (hc : c₁ ≤ c₂) :
    sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility x.1 x.2) ''
        feasibleSet {net with qosRadar := r₂, qosComm := c₂}) ≤
      sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility x.1 x.2) ''
        feasibleSet {net with qosRadar := r₁, qosComm := c₁}) := by
  have hnet₁ := isPhysical_with_qos hnet hr₁ hc₁
  have hbdd₁ : BddAbove ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility x.1 x.2) ''
      feasibleSet {net with qosRadar := r₁, qosComm := c₁}) := by
    simpa [aggregateUtility_with_qos] using bddAbove_aggregateUtility_feasibleSet hnet₁
  by_cases hne₂ : (feasibleSet {net with qosRadar := r₂, qosComm := c₂}).Nonempty
  · exact csSup_le_csSup hbdd₁ (hne₂.image _)
      (Set.image_mono (feasibleSet_anti_qos net hr hc))
  · rw [Set.not_nonempty_iff_eq_empty.1 hne₂, Set.image_empty, Real.sSup_empty]
    by_cases hne₁ : (feasibleSet {net with qosRadar := r₁, qosComm := c₁}).Nonempty
    · obtain ⟨y, hy⟩ := hne₁
      have hyPos := (mem_posOrthant_iff y).1 (feasibleSet_subset_posOrthant _ hy)
      have h0 : 0 ≤ net.aggregateUtility y.1 y.2 :=
        aggregateUtility_nonneg hnet (fun s ↦ (hyPos.1 s).le) (fun s ↦ (hyPos.2 s).le)
      exact h0.trans (le_csSup hbdd₁ ⟨y, hy, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne₁, Set.image_empty, Real.sSup_empty]

/-! ### 4. Section IV `benchmarkNetwork` Slater Witness and Attainment -/

/-- Explicit strict power allocation witness `P₀ = ![10, 28, 1]` for `benchmarkNetwork`. -/
def benchP : Fin 3 → ℝ := ![10, 28, 1]

/-- Explicit equal spectrum partition witness `τ₀ = ![1 / 3, 1 / 3, 1 / 3]` for
`benchmarkNetwork`. -/
noncomputable def benchTau : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

/-- Definitional unfolding of `benchP`. -/
lemma benchP_def : benchP = ![10, 28, 1] := by rw [benchP]

/-- Definitional unfolding of `benchTau`. -/
lemma benchTau_def : benchTau = ![1 / 3, 1 / 3, 1 / 3] := by rw [benchTau]

/-- Coordinate evaluation of `benchP`. -/
@[simp, grind =] lemma benchP_apply (s : Fin 3) :
    benchP s = (![10, 28, 1] : Fin 3 → ℝ) s := by rw [benchP_def]

/-- Coordinate evaluation of `benchTau`. -/
@[simp, grind =] lemma benchTau_apply (s : Fin 3) :
    benchTau s = (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) s := by rw [benchTau_def]

private lemma quarter_lt_logb_two_five_fourths : (1 / 4 : ℝ) < Real.logb 2 (5 / 4) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, lt_div_iff₀ hlog2]
  have hpow : Real.log 2 < Real.log ((5 / 4 : ℝ) ^ (4 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at hpow
  linarith

private lemma one_lt_logb_two_of_two_lt {y : ℝ} (hy : 2 < y) : (1 : ℝ) < Real.logb 2 y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, lt_div_iff₀ hlog2, one_mul]
  exact Real.log_lt_log (by norm_num) hy

private lemma rpow_neg_five_eq {d : ℝ} : d ^ (-(2 * (2.5 : ℝ))) = (d ^ (5 : ℕ))⁻¹ := by
  rw [show -(2 * (2.5 : ℝ)) = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    show (-5 : ℤ) = -((5 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]

private lemma rpow_neg_three_le_neg_two_five {d : ℝ} (hd : 1 ≤ d) :
    (d ^ (3 : ℕ))⁻¹ ≤ d ^ (-(2.5 : ℝ)) := by
  have h1 : d ^ ((-3 : ℤ) : ℝ) ≤ d ^ (-(2.5 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  rwa [Real.rpow_intCast, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast] at h1

private lemma bench_noiseVar : benchmarkNetwork.noiseVar (1 / 3) = 3.3304e-13 := by
  rw [noiseVar_def]
  dsimp [benchmarkNetwork]
  norm_num

private lemma bench_clutterCoeff_lt :
    benchmarkNetwork.clutterCoeff < 9e-5 / 1728 * (0.01 / 15 ^ 5 + 0.001 / 25 ^ 5) := by
  rw [clutterCoeff_def, Fin.sum_univ_two, radarPathLoss_def, radarPathLoss_def, clutterGain_def,
    clutterGain_def]
  dsimp [benchmarkNetwork]
  rw [rpow_neg_five_eq, rpow_neg_five_eq]
  have hpi_lb : (1728 : ℝ) < (4 * Real.pi) ^ 3 := by
    have hpi3 : (12 : ℝ) < 4 * Real.pi := by linarith [Real.pi_gt_three]
    have hsq : (144 : ℝ) < (4 * Real.pi) ^ 2 := by nlinarith
    nlinarith
  have hpi_pos : (0 : ℝ) < (4 * Real.pi) ^ 3 := by positivity
  have hsum : (15 ^ 5 : ℝ)⁻¹ * (0.1 * 0.1) + (25 ^ 5 : ℝ)⁻¹ * (0.05 * 0.02) =
      0.01 / 15 ^ 5 + 0.001 / 25 ^ 5 := by norm_num
  have hdiv : 9e-5 / (4 * Real.pi) ^ 3 < 9e-5 / 1728 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lb
  have hnum : (1 * (15 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 / (4 * Real.pi) ^ 3) * (0.1 * 0.1) +
      (1 * (25 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 / (4 * Real.pi) ^ 3) * (0.05 * 0.02) =
      (9e-5 / (4 * Real.pi) ^ 3) * (0.01 / 15 ^ 5 + 0.001 / 25 ^ 5) := by ring
  rw [hnum]
  exact mul_lt_mul_of_pos_right hdiv (by norm_num)

private lemma bench_pi_cube_lt : (4 * Real.pi) ^ 3 < 2001 := by
  have h1 : 4 * Real.pi < 12.6 := by linarith [Real.pi_lt_d2]
  have h0 : 0 ≤ 4 * Real.pi := by positivity [Real.pi_pos]
  have hsq : (4 * Real.pi) ^ 2 < 158.76 := by nlinarith
  nlinarith

private lemma bench_pi_fc_sq_lt : (4 * Real.pi * 1e10) ^ 2 < (12.6 * 1e10) ^ 2 := by
  have h1 : 4 * Real.pi * 1e10 < 12.6 * 1e10 := by linarith [Real.pi_lt_d2]
  have h0 : 0 ≤ 4 * Real.pi * 1e10 := by positivity [Real.pi_pos]
  nlinarith

private lemma benchP_zero : benchP 0 = 10 := by rw [benchP_apply]; norm_num
private lemma benchP_one : benchP 1 = 28 := by rw [benchP_apply]; norm_num
private lemma benchP_two : benchP 2 = 1 := by rw [benchP_apply]; norm_num
private lemma benchTau_zero : benchTau 0 = 1 / 3 := by rw [benchTau_apply]; norm_num
private lemma benchTau_one : benchTau 1 = 1 / 3 := by rw [benchTau_apply]; norm_num
private lemma benchTau_two : benchTau 2 = 1 / 3 := by rw [benchTau_apply]; norm_num

private lemma bench_slater_witness :
    (benchP, benchTau) ∈ posOrthant ∧
      (∀ i, ineqConstraints benchmarkNetwork i (benchP, benchTau) < 0) ∧
      bandwidthSumCLM (benchP, benchTau) - 1 = 0 := by
  refine ⟨(mem_posOrthant_iff _).2 ⟨fun s ↦ ?_, fun s ↦ ?_⟩, fun i ↦ ?_, ?_⟩
  · fin_cases s <;> norm_num
  · fin_cases s <;> norm_num
  · have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have hclut_nonneg : 0 ≤ benchmarkNetwork.clutterCoeff :=
      clutterCoeff_nonneg benchmarkNetwork_isPhysical.1
    fin_cases i
    · change ineqConstraints benchmarkNetwork 0 (benchP, benchTau) < 0
      rw [ineqConstraints_zero]
      dsimp only
      rw [benchP_zero, benchTau_zero, sub_lt_zero, mi1_def, scnr1_def, radarPathLoss_def,
        target1Gain_def, bench_noiseVar,
        show benchmarkNetwork.qosRadar = 5e6 from rfl,
        show benchmarkNetwork.bandwidth = 1e8 from rfl,
        show benchmarkNetwork.gTx = 1 from rfl,
        show benchmarkNetwork.dist 0 = 20 from rfl,
        show benchmarkNetwork.alphaRadar = 2.5 from rfl,
        show benchmarkNetwork.rcs = 0.1 from rfl,
        show benchmarkNetwork.wavelength = 3e-2 from rfl,
        show benchmarkNetwork.h1dSq = 1 from rfl,
        show benchmarkNetwork.h1uSq = 1 from rfl,
        rpow_neg_five_eq]
      have hnum : 9e-4 / (20 ^ 5 * 2001) <
          10 * (1 * (20 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 / (4 * Real.pi) ^ 3) * (1 * 1) := by
        rw [show 10 * (1 * (20 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 / (4 * Real.pi) ^ 3) * (1 * 1) =
          9e-4 / (20 ^ 5 * (4 * Real.pi) ^ 3) by ring]
        exact div_lt_div_of_pos_left (by norm_num) (by positivity)
          (by nlinarith [bench_pi_cube_lt])
      have hden : 10 * benchmarkNetwork.clutterCoeff + 3.3304e-13 <
          10 * (9e-5 / 1728 * (0.01 / 15 ^ 5 + 0.001 / 25 ^ 5)) + 3.3304e-13 := by
        linarith [bench_clutterCoeff_lt]
      have hden_pos : 0 < 10 * benchmarkNetwork.clutterCoeff + 3.3304e-13 := by positivity
      have hscnr_gt : (1 / 4 : ℝ) < 10 * (1 * (20 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 /
          (4 * Real.pi) ^ 3) * (1 * 1) / (10 * benchmarkNetwork.clutterCoeff + 3.3304e-13) :=
        calc (1 / 4 : ℝ)
            < (9e-4 / (20 ^ 5 * 2001)) /
                (10 * (9e-5 / 1728 * (0.01 / 15 ^ 5 + 0.001 / 25 ^ 5)) + 3.3304e-13) := by
              norm_num
          _ < (9e-4 / (20 ^ 5 * 2001)) / (10 * benchmarkNetwork.clutterCoeff + 3.3304e-13) :=
              div_lt_div_of_pos_left (by positivity) hden_pos hden
          _ < 10 * (1 * (20 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 / (4 * Real.pi) ^ 3) * (1 * 1) /
                (10 * benchmarkNetwork.clutterCoeff + 3.3304e-13) :=
              div_lt_div_of_pos_right hnum hden_pos
      have hlog : (1 / 4 : ℝ) < Real.logb 2 (1 + 10 * (1 * (20 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 /
          (4 * Real.pi) ^ 3) * (1 * 1) / (10 * benchmarkNetwork.clutterCoeff + 3.3304e-13)) :=
        quarter_lt_logb_two_five_fourths.trans
          (Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith))
      nlinarith
    · change ineqConstraints benchmarkNetwork 1 (benchP, benchTau) < 0
      rw [ineqConstraints_one]
      dsimp only
      rw [benchP_one, benchTau_one, sub_lt_zero, rate2d_def, snr2d_def, commPathLoss_def,
        bench_noiseVar,
        show benchmarkNetwork.qosComm = 2e7 from rfl,
        show benchmarkNetwork.bandwidth = 1e8 from rfl,
        show benchmarkNetwork.gTx = 1 from rfl,
        show benchmarkNetwork.dist 1 = 25 from rfl,
        show benchmarkNetwork.alphaComm = 2.5 from rfl,
        show benchmarkNetwork.speedOfLight = 3e8 from rfl,
        show benchmarkNetwork.carrierFreq = 1e10 from rfl,
        show benchmarkNetwork.h2dSq = 1 from rfl]
      have hpow : (25 ^ 3 : ℝ)⁻¹ ≤ (25 : ℝ) ^ (-(2.5 : ℝ)) :=
        rpow_neg_three_le_neg_two_five (by norm_num)
      have hden : 0 < (4 * Real.pi * 1e10) ^ 2 := by positivity
      have hcomm : 1 * (25 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 / (12.6 * 1e10) ^ 2 <
          1 * (25 : ℝ) ^ (-(2.5 : ℝ)) * (3e8) ^ 2 / (4 * Real.pi * 1e10) ^ 2 := by
        have h1 : 1 * (25 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 ≤ 1 * (25 : ℝ) ^ (-(2.5 : ℝ)) * (3e8) ^ 2 := by
          nlinarith
        have h2 : 1 * (25 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 / (12.6 * 1e10) ^ 2 <
            1 * (25 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 / (4 * Real.pi * 1e10) ^ 2 :=
          div_lt_div_of_pos_left (by norm_num) hden bench_pi_fc_sq_lt
        exact h2.trans_le (div_le_div_of_nonneg_right h1 hden.le)
      have hsnr_gt : (1 : ℝ) <
          28 * (1 * (25 : ℝ) ^ (-(2.5 : ℝ)) * (3e8) ^ 2 / (4 * Real.pi * 1e10) ^ 2) * 1 /
            3.3304e-13 := by
        have hrat : (1 : ℝ) < 28 * (1 * (25 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 / (12.6 * 1e10) ^ 2) * 1 /
            3.3304e-13 := by norm_num
        exact hrat.trans (div_lt_div_of_pos_right (by linarith [hcomm]) (by norm_num))
      have hlog := one_lt_logb_two_of_two_lt (by linarith :
        2 < 1 + 28 * (1 * (25 : ℝ) ^ (-(2.5 : ℝ)) * (3e8) ^ 2 /
          (4 * Real.pi * 1e10) ^ 2) * 1 / 3.3304e-13)
      nlinarith
    · change ineqConstraints benchmarkNetwork 2 (benchP, benchTau) < 0
      rw [ineqConstraints_two]
      dsimp only
      rw [benchP_one, benchTau_one, sub_lt_zero, mi2u_def, scnr2u_def, radarPathLoss_def,
        target2Gain_def, bench_noiseVar,
        show benchmarkNetwork.qosRadar = 5e6 from rfl,
        show benchmarkNetwork.bandwidth = 1e8 from rfl,
        show benchmarkNetwork.gTx = 1 from rfl,
        show benchmarkNetwork.dist 1 = 25 from rfl,
        show benchmarkNetwork.alphaRadar = 2.5 from rfl,
        show benchmarkNetwork.rcs = 0.1 from rfl,
        show benchmarkNetwork.wavelength = 3e-2 from rfl,
        show benchmarkNetwork.h2dSq = 1 from rfl,
        show benchmarkNetwork.h2uSq = 1 from rfl,
        rpow_neg_five_eq]
      have hnum : 2.52e-3 / (25 ^ 5 * 2001) <
          28 * (1 * (25 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 / (4 * Real.pi) ^ 3) * (1 * 1) := by
        rw [show 28 * (1 * (25 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 / (4 * Real.pi) ^ 3) * (1 * 1) =
          2.52e-3 / (25 ^ 5 * (4 * Real.pi) ^ 3) by ring]
        exact div_lt_div_of_pos_left (by norm_num) (by positivity)
          (by nlinarith [bench_pi_cube_lt])
      have hden : 28 * benchmarkNetwork.clutterCoeff + 3.3304e-13 <
          28 * (9e-5 / 1728 * (0.01 / 15 ^ 5 + 0.001 / 25 ^ 5)) + 3.3304e-13 := by
        linarith [bench_clutterCoeff_lt]
      have hden_pos : 0 < 28 * benchmarkNetwork.clutterCoeff + 3.3304e-13 := by positivity
      have hscnr_gt : (1 / 4 : ℝ) < 28 * (1 * (25 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 /
          (4 * Real.pi) ^ 3) * (1 * 1) / (28 * benchmarkNetwork.clutterCoeff + 3.3304e-13) :=
        calc (1 / 4 : ℝ)
            < (2.52e-3 / (25 ^ 5 * 2001)) /
                (28 * (9e-5 / 1728 * (0.01 / 15 ^ 5 + 0.001 / 25 ^ 5)) + 3.3304e-13) := by
              norm_num
          _ < (2.52e-3 / (25 ^ 5 * 2001)) / (28 * benchmarkNetwork.clutterCoeff + 3.3304e-13) :=
              div_lt_div_of_pos_left (by positivity) hden_pos hden
          _ < 28 * (1 * (25 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 / (4 * Real.pi) ^ 3) * (1 * 1) /
                (28 * benchmarkNetwork.clutterCoeff + 3.3304e-13) :=
              div_lt_div_of_pos_right hnum hden_pos
      have hlog : (1 / 4 : ℝ) < Real.logb 2 (1 + 28 * (1 * (25 ^ 5 : ℝ)⁻¹ * 0.1 * (3e-2) ^ 2 /
          (4 * Real.pi) ^ 3) * (1 * 1) / (28 * benchmarkNetwork.clutterCoeff + 3.3304e-13)) :=
        quarter_lt_logb_two_five_fourths.trans
          (Real.logb_lt_logb (by norm_num) (by norm_num) (by linarith))
      nlinarith
    · change ineqConstraints benchmarkNetwork 3 (benchP, benchTau) < 0
      rw [ineqConstraints_three]
      dsimp only
      rw [benchP_two, benchTau_two, sub_lt_zero, rate3_def, snr3_def, commPathLoss_def,
        bench_noiseVar,
        show benchmarkNetwork.qosComm = 2e7 from rfl,
        show benchmarkNetwork.bandwidth = 1e8 from rfl,
        show benchmarkNetwork.gTx = 1 from rfl,
        show benchmarkNetwork.dist 2 = 30 from rfl,
        show benchmarkNetwork.alphaComm = 2.5 from rfl,
        show benchmarkNetwork.speedOfLight = 3e8 from rfl,
        show benchmarkNetwork.carrierFreq = 1e10 from rfl,
        show benchmarkNetwork.h3Sq = 1 from rfl]
      have hpow : (30 ^ 3 : ℝ)⁻¹ ≤ (30 : ℝ) ^ (-(2.5 : ℝ)) :=
        rpow_neg_three_le_neg_two_five (by norm_num)
      have hden : 0 < (4 * Real.pi * 1e10) ^ 2 := by positivity
      have hcomm : 1 * (30 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 / (12.6 * 1e10) ^ 2 <
          1 * (30 : ℝ) ^ (-(2.5 : ℝ)) * (3e8) ^ 2 / (4 * Real.pi * 1e10) ^ 2 := by
        have h1 : 1 * (30 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 ≤ 1 * (30 : ℝ) ^ (-(2.5 : ℝ)) * (3e8) ^ 2 := by
          nlinarith
        have h2 : 1 * (30 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 / (12.6 * 1e10) ^ 2 <
            1 * (30 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 / (4 * Real.pi * 1e10) ^ 2 :=
          div_lt_div_of_pos_left (by norm_num) hden bench_pi_fc_sq_lt
        exact h2.trans_le (div_le_div_of_nonneg_right h1 hden.le)
      have hsnr_gt : (1 : ℝ) <
          1 * (1 * (30 : ℝ) ^ (-(2.5 : ℝ)) * (3e8) ^ 2 / (4 * Real.pi * 1e10) ^ 2) * 1 /
            3.3304e-13 := by
        have hrat : (1 : ℝ) < 1 * (1 * (30 ^ 3 : ℝ)⁻¹ * (3e8) ^ 2 / (12.6 * 1e10) ^ 2) * 1 /
            3.3304e-13 := by norm_num
        exact hrat.trans (div_lt_div_of_pos_right (by linarith [hcomm]) (by norm_num))
      have hlog := one_lt_logb_two_of_two_lt (by linarith :
        2 < 1 + 1 * (1 * (30 : ℝ) ^ (-(2.5 : ℝ)) * (3e8) ^ 2 /
          (4 * Real.pi * 1e10) ^ 2) * 1 / 3.3304e-13)
      nlinarith
    · change ineqConstraints benchmarkNetwork 4 (benchP, benchTau) < 0
      rw [ineqConstraints_four]
      dsimp only
      rw [benchP_zero, benchP_one, benchP_two, show benchmarkNetwork.pMax = 40 from rfl]
      norm_num
  · rw [bandwidthSumCLM_apply]
    dsimp only
    rw [benchTau_zero, benchTau_one, benchTau_two]
    norm_num

/-- **Slater's strict feasibility condition for Section IV `benchmarkNetwork`**: achieved at
`benchP = ![10, 28, 1]` (`∑ P = 39 < 40`) and `benchTau = ![1 / 3, 1 / 3, 1 / 3]`. -/
theorem benchmarkNetwork_hasStdSlater :
    Optimization.HasStdSlater posOrthant (ineqConstraints benchmarkNetwork) bandwidthSumCLM 1 := by
  rw [Optimization.hasStdSlater_iff]
  exact ⟨(benchP, benchTau), bench_slater_witness⟩

/-- `(benchP, benchTau)` is feasible for `benchmarkNetwork`. -/
theorem benchmarkNetwork_mem_feasibleSet : (benchP, benchTau) ∈ feasibleSet benchmarkNetwork := by
  rw [feasibleSet_eq_stdConvexFeasibleSet, Optimization.mem_stdConvexFeasibleSet_iff,
    Optimization.isStdConvexFeasible_iff]
  have hw := bench_slater_witness
  exact ⟨hw.1, fun i ↦ (hw.2.1 i).le, hw.2.2⟩

/-- Nonemptiness of `feasibleSet benchmarkNetwork`. -/
theorem benchmarkNetwork_feasibleSet_nonempty : (feasibleSet benchmarkNetwork).Nonempty := by
  rw [feasibleSet_eq_stdConvexFeasibleSet]
  exact benchmarkNetwork_hasStdSlater.nonempty_stdConvexFeasibleSet

/-- Compactness of `feasibleSet benchmarkNetwork`. -/
theorem benchmarkNetwork_feasibleSet_isCompact : IsCompact (feasibleSet benchmarkNetwork) :=
  isCompact_feasibleSet benchmarkNetwork_isPhysical.1 benchmarkNetwork_isPhysical.2
    (by dsimp [benchmarkNetwork]; norm_num) (by dsimp [benchmarkNetwork]; norm_num)

/-- Global attainment of (\ref{eepp}) on `benchmarkNetwork`. -/
theorem benchmarkNetwork_exists_isMaxOn_aggregateUtility :
    ∃ x ∈ feasibleSet benchmarkNetwork,
      IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ benchmarkNetwork.aggregateUtility y.1 y.2)
        (feasibleSet benchmarkNetwork) x :=
  exists_isMaxOn_aggregateUtility benchmarkNetwork_isPhysical.1 benchmarkNetwork_isPhysical.2
    (by dsimp [benchmarkNetwork]; norm_num) (by dsimp [benchmarkNetwork]; norm_num)
    benchmarkNetwork_feasibleSet_nonempty

/-! ### 5. KKT Optimality Characterization on `EuclideanSpace ℝ (Fin 6)` -/

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin 6)` and
`((Fin 3 → ℝ) × (Fin 3 → ℝ))`, mapping `u` to `((u₀, u₁, u₂), (u₃, u₄, u₅))`. -/
noncomputable def euc6ToPairCLE : EuclideanSpace ℝ (Fin 6) ≃L[ℝ] ((Fin 3 → ℝ) × (Fin 3 → ℝ)) where
  toFun u := (fun s ↦ u.ofLp ⟨s.1, by omega⟩, fun s ↦ u.ofLp ⟨s.1 + 3, by omega⟩)
  invFun x := WithLp.toLp 2 fun i ↦
    if h : i.1 < 3 then x.1 ⟨i.1, h⟩ else x.2 ⟨i.1 - 3, by omega⟩
  map_add' _ _ := by ext s <;> simp
  map_smul' _ _ := by ext s <;> simp
  left_inv u := by
    ext i; fin_cases i <;> simp
  right_inv x := by
    ext s <;> fin_cases s <;> simp
  continuous_toFun :=
    (continuous_pi fun s ↦ (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) _)).prodMk
      (continuous_pi fun s ↦ (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) _))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    by_cases h : i.1 < 3
    · have heq : (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          if h' : i.1 < 3 then x.1 ⟨i.1, h'⟩ else x.2 ⟨i.1 - 3, by omega⟩) =
          fun x ↦ x.1 ⟨i.1, h⟩ := funext fun _ ↦ by simp only [h, ↓reduceDIte]
      rw [heq]
      exact (continuous_apply _).comp continuous_fst
    · have heq : (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
          if h' : i.1 < 3 then x.1 ⟨i.1, h'⟩ else x.2 ⟨i.1 - 3, by omega⟩) =
          fun x ↦ x.2 ⟨i.1 - 3, by omega⟩ := funext fun _ ↦ by simp only [h, ↓reduceDIte]
      rw [heq]
      exact (continuous_apply _).comp continuous_snd

/-- Definitional evaluation of `euc6ToPairCLE`. -/
lemma euc6ToPairCLE_apply (u : EuclideanSpace ℝ (Fin 6)) :
    euc6ToPairCLE u = (fun s ↦ u.ofLp ⟨s.1, by omega⟩, fun s ↦ u.ofLp ⟨s.1 + 3, by omega⟩) := by
  rw [euc6ToPairCLE]; rfl

/-- Inverse evaluation of `euc6ToPairCLE`. -/
lemma euc6ToPairCLE_symm_apply (x : (Fin 3 → ℝ) × (Fin 3 → ℝ)) (i : Fin 6) :
    (euc6ToPairCLE.symm x).ofLp i =
      if h : i.1 < 3 then x.1 ⟨i.1, h⟩ else x.2 ⟨i.1 - 3, by omega⟩ := by
  rw [euc6ToPairCLE]; rfl

/-- Strict positive orthant in `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def posOrthantEuc : Set (EuclideanSpace ℝ (Fin 6)) := euc6ToPairCLE ⁻¹' posOrthant

/-- Definitional unfolding of `posOrthantEuc`. -/
lemma posOrthantEuc_def : posOrthantEuc = euc6ToPairCLE ⁻¹' posOrthant := by rw [posOrthantEuc]

/-- Membership characterization for `posOrthantEuc`. -/
@[simp, grind =] lemma mem_posOrthantEuc_iff (u : EuclideanSpace ℝ (Fin 6)) :
    u ∈ posOrthantEuc ↔ euc6ToPairCLE u ∈ posOrthant := by
  rw [posOrthantEuc_def, Set.mem_preimage]

/-- Inequality constraints pulled back to `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def ineqConstraintsEuc {J : ℕ} (net : SemiISaCNetwork J) (i : Fin 5)
    (u : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ineqConstraints net i (euc6ToPairCLE u)

/-- Definitional unfolding of `ineqConstraintsEuc`. -/
lemma ineqConstraintsEuc_def {J : ℕ} (net : SemiISaCNetwork J) (i : Fin 5) :
    ineqConstraintsEuc net i = fun u ↦ ineqConstraints net i (euc6ToPairCLE u) := by
  ext u; rw [ineqConstraintsEuc]

/-- Evaluation lemma for `ineqConstraintsEuc`. -/
@[simp, grind =] lemma ineqConstraintsEuc_apply {J : ℕ} (net : SemiISaCNetwork J) (i : Fin 5)
    (u : EuclideanSpace ℝ (Fin 6)) :
    ineqConstraintsEuc net i u = ineqConstraints net i (euc6ToPairCLE u) := by
  rw [ineqConstraintsEuc]

/-- Bandwidth equality constraint pulled back to `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def bandwidthSumEucCLM : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  bandwidthSumCLM.comp euc6ToPairCLE.toContinuousLinearMap

/-- Evaluation lemma for `bandwidthSumEucCLM`. -/
@[simp, grind =] lemma bandwidthSumEucCLM_apply (u : EuclideanSpace ℝ (Fin 6)) :
    bandwidthSumEucCLM u = bandwidthSumCLM (euc6ToPairCLE u) := by
  rw [bandwidthSumEucCLM]; rfl

/-- Negated aggregate utility pulled back to `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def negUtilityEuc {J : ℕ} (net : SemiISaCNetwork J)
    (u : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  -net.aggregateUtility (euc6ToPairCLE u).1 (euc6ToPairCLE u).2

/-- Definitional unfolding of `negUtilityEuc`. -/
lemma negUtilityEuc_def {J : ℕ} (net : SemiISaCNetwork J) :
    negUtilityEuc net = fun u ↦ -net.aggregateUtility (euc6ToPairCLE u).1 (euc6ToPairCLE u).2 :=
  by ext u; rw [negUtilityEuc]

/-- Evaluation lemma for `negUtilityEuc`. -/
@[simp, grind =] lemma negUtilityEuc_apply {J : ℕ} (net : SemiISaCNetwork J)
    (u : EuclideanSpace ℝ (Fin 6)) :
    negUtilityEuc net u = -net.aggregateUtility (euc6ToPairCLE u).1 (euc6ToPairCLE u).2 := by
  rw [negUtilityEuc]

private noncomputable def eucPairSlotCLM (s : Fin 3) :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) s).comp
      ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
        euc6ToPairCLE.toContinuousLinearMap)).prod
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) s).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
        euc6ToPairCLE.toContinuousLinearMap))

private lemma differentiableAt_netMI_euc {W a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (s : Fin 3) {u : EuclideanSpace ℝ (Fin 6)} (hu : u ∈ posOrthantEuc) :
    DifferentiableAt ℝ (fun v ↦ miFun W a b c ((euc6ToPairCLE v).2 s) ((euc6ToPairCLE v).1 s))
      u := by
  have hpos := (mem_posOrthant_iff (euc6ToPairCLE u)).1 ((mem_posOrthantEuc_iff u).1 hu)
  exact (hasFDerivAt_miFun W ha hb hc (p := eucPairSlotCLM s u) (hpos.2 s)
    (hpos.1 s).le).differentiableAt.comp u (eucPairSlotCLM s).differentiableAt

/-- Differentiability of each inequality constraint `ineqConstraintsEuc net i` on
`posOrthantEuc`. -/
theorem differentiableAt_ineqConstraintsEuc {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {u : EuclideanSpace ℝ (Fin 6)} (hu : u ∈ posOrthantEuc) (i : Fin 5) :
    DifferentiableAt ℝ (ineqConstraintsEuc net i) u := by
  fin_cases i
  · have hd := differentiableAt_netMI_euc (W := net.bandwidth) (radarCoeffA1_nonneg hnet)
      (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet) 0 hu
    simpa [ineqConstraintsEuc_def, mi1_eq_miFun] using hd.const_sub net.qosRadar
  · have hd := differentiableAt_netMI_euc (W := net.bandwidth) (commCoeffD2_nonneg hnet) le_rfl
      (commCoeffE_pos hnet) 1 hu
    simpa [ineqConstraintsEuc_def, rate2d_eq_rateFun, rateFun_eq_miFun_zero] using
      hd.const_sub net.qosComm
  · have hd := differentiableAt_netMI_euc (W := net.bandwidth) (radarCoeffA2_nonneg hnet)
      (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet) 1 hu
    simpa [ineqConstraintsEuc_def, mi2u_eq_miFun] using hd.const_sub net.qosRadar
  · have hd := differentiableAt_netMI_euc (W := net.bandwidth) (commCoeffD3_nonneg hnet) le_rfl
      (commCoeffE_pos hnet) 2 hu
    simpa [ineqConstraintsEuc_def, rate3_eq_rateFun, rateFun_eq_miFun_zero] using
      hd.const_sub net.qosComm
  · let L : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
          ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
            euc6ToPairCLE.toContinuousLinearMap))
    simpa [ineqConstraintsEuc_def, L] using L.differentiableAt.sub_const net.pMax

/-- Differentiability of `negUtilityEuc net` on `posOrthantEuc`. -/
theorem differentiableAt_negUtilityEuc {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {u : EuclideanSpace ℝ (Fin 6)} (hu : u ∈ posOrthantEuc) :
    DifferentiableAt ℝ (negUtilityEuc net) u := by
  have h1 := differentiableAt_netMI_euc (W := net.bandwidth) (radarCoeffA1_nonneg hnet)
    (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet) 0 hu
  have h2d := differentiableAt_netMI_euc (W := net.bandwidth) (commCoeffD2_nonneg hnet) le_rfl
    (commCoeffE_pos hnet) 1 hu
  have h2u := differentiableAt_netMI_euc (W := net.bandwidth) (radarCoeffA2_nonneg hnet)
    (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet) 1 hu
  have h3 := differentiableAt_netMI_euc (W := net.bandwidth) (commCoeffD3_nonneg hnet) le_rfl
    (commCoeffE_pos hnet) 2 hu
  have hcomb : DifferentiableAt ℝ (fun v ↦
      -(net.priority 0 * miFun net.bandwidth net.radarCoeffA1 net.radarCoeffB net.radarCoeffC
          ((euc6ToPairCLE v).2 0) ((euc6ToPairCLE v).1 0) +
        net.priority 1 * (miFun net.bandwidth net.commCoeffD2 0 net.commCoeffE
          ((euc6ToPairCLE v).2 1) ((euc6ToPairCLE v).1 1) +
          miFun net.bandwidth net.radarCoeffA2 net.radarCoeffB net.radarCoeffC
          ((euc6ToPairCLE v).2 1) ((euc6ToPairCLE v).1 1)) +
        net.priority 2 * miFun net.bandwidth net.commCoeffD3 0 net.commCoeffE
          ((euc6ToPairCLE v).2 2) ((euc6ToPairCLE v).1 2))) u :=
    (((h1.const_mul (net.priority 0)).fun_add
      ((h2d.fun_add h2u).const_mul (net.priority 1))).fun_add
      (h3.const_mul (net.priority 2))).fun_neg
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  rw [negUtilityEuc_apply, aggregateUtility_eq_reduced, rateFun_eq_miFun_zero,
    rateFun_eq_miFun_zero]

/-- Equivalence between `Optimization.IsStdConvexFeasible` on `EuclideanSpace ℝ (Fin 6)` and
membership of `euc6ToPairCLE u` in `feasibleSet net`. -/
theorem isStdFeasibleEuc_iff {J : ℕ} (net : SemiISaCNetwork J)
    (u : EuclideanSpace ℝ (Fin 6)) :
    Optimization.IsStdConvexFeasible posOrthantEuc (ineqConstraintsEuc net) bandwidthSumEucCLM 1 u ↔
      euc6ToPairCLE u ∈ feasibleSet net := by
  rw [feasibleSet_eq_stdConvexFeasibleSet, Optimization.mem_stdConvexFeasibleSet_iff,
    Optimization.isStdConvexFeasible_iff, Optimization.isStdConvexFeasible_iff]
  rfl

/-- **Boyd–Vandenberghe KKT characterization of (\ref{eepp}) on `EuclideanSpace ℝ (Fin 6)`**:
under Slater's condition, a feasible point `euc6ToPairCLE u` maximizes `aggregateUtility` over
`feasibleSet net` if and only if `u` satisfies `Optimization.IsStdKKT`. -/
theorem isMaxOn_feasibleSet_iff_exists_isStdKKT {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical)
    (hSlater : Optimization.HasStdSlater posOrthant (ineqConstraints net) bandwidthSumCLM 1)
    {u : EuclideanSpace ℝ (Fin 6)} (hu : euc6ToPairCLE u ∈ feasibleSet net) :
    IsMaxOn (fun x ↦ net.aggregateUtility x.1 x.2) (feasibleSet net) (euc6ToPairCLE u) ↔
      ∃ (lam : Fin 5 → ℝ) (ν : ℝ),
        Optimization.IsStdKKT posOrthantEuc (negUtilityEuc net) (ineqConstraintsEuc net)
          bandwidthSumEucCLM 1 u lam ν := by
  have hOpen : IsOpen posOrthantEuc :=
    isOpen_posOrthant.preimage euc6ToPairCLE.continuous
  have hConv : Convex ℝ posOrthantEuc :=
    convex_posOrthant.linear_preimage euc6ToPairCLE.toLinearMap
  have hf_conv : ConvexOn ℝ posOrthantEuc (negUtilityEuc net) :=
    ((convexOn_neg_aggregateUtility hnet).comp_linearMap euc6ToPairCLE.toLinearMap).congr
      fun v _ ↦ by simp [negUtilityEuc_apply]
  have hg_conv : ∀ i, ConvexOn ℝ posOrthantEuc (ineqConstraintsEuc net i) := fun i ↦
    ((convexOn_ineqConstraints hnet i).comp_linearMap euc6ToPairCLE.toLinearMap).congr
      fun v _ ↦ by simp [ineqConstraintsEuc_apply]
  have hSlaterEuc : Optimization.HasStdSlater posOrthantEuc (ineqConstraintsEuc net)
      bandwidthSumEucCLM 1 := by
    rw [Optimization.hasStdSlater_iff] at hSlater ⊢
    obtain ⟨x, hx, hgx, hAx⟩ := hSlater
    refine ⟨euc6ToPairCLE.symm x, ?_, fun i ↦ ?_, ?_⟩
    · simpa [mem_posOrthantEuc_iff] using hx
    · simpa [ineqConstraintsEuc_apply] using hgx i
    · simpa [bandwidthSumEucCLM_apply] using hAx
  have hu_std : Optimization.IsStdConvexFeasible posOrthantEuc (ineqConstraintsEuc net)
      bandwidthSumEucCLM 1 u := (isStdFeasibleEuc_iff net u).2 hu
  have hu_pos : u ∈ posOrthantEuc := hu_std.1
  have hmax_iff :
      IsMaxOn (fun x ↦ net.aggregateUtility x.1 x.2) (feasibleSet net) (euc6ToPairCLE u) ↔
        IsMinOn (negUtilityEuc net)
          (Optimization.stdConvexFeasibleSet posOrthantEuc (ineqConstraintsEuc net)
            bandwidthSumEucCLM 1) u := by
    simp only [isMaxOn_iff, isMinOn_iff, Optimization.mem_stdConvexFeasibleSet_iff,
      isStdFeasibleEuc_iff, negUtilityEuc_apply, neg_le_neg_iff]
    constructor
    · intro h v hv; exact h (euc6ToPairCLE v) hv
    · intro h y hy; simpa using h (euc6ToPairCLE.symm y) (by simpa using hy)
  rw [hmax_iff]
  exact Optimization.isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT_of_isOpen hOpen hf_conv
    hg_conv (differentiableAt_negUtilityEuc hnet hu_pos)
    (fun i ↦ differentiableAt_ineqConstraintsEuc hnet hu_pos i) hSlaterEuc hu_std

/-- Existence of a global optimal KKT primal-dual solution for Section IV `benchmarkNetwork`. -/
theorem benchmarkNetwork_exists_isMaxOn_and_isStdKKT :
    ∃ u : EuclideanSpace ℝ (Fin 6),
      euc6ToPairCLE u ∈ feasibleSet benchmarkNetwork ∧
        IsMaxOn (fun x ↦ benchmarkNetwork.aggregateUtility x.1 x.2)
          (feasibleSet benchmarkNetwork) (euc6ToPairCLE u) ∧
        ∃ (lam : Fin 5 → ℝ) (ν : ℝ),
          Optimization.IsStdKKT posOrthantEuc (negUtilityEuc benchmarkNetwork)
            (ineqConstraintsEuc benchmarkNetwork) bandwidthSumEucCLM 1 u lam ν := by
  obtain ⟨x, hx, hmax⟩ := benchmarkNetwork_exists_isMaxOn_aggregateUtility
  let u := euc6ToPairCLE.symm x
  have hxu : euc6ToPairCLE u = x := euc6ToPairCLE.apply_symm_apply x
  have hxu_mem : euc6ToPairCLE u ∈ feasibleSet benchmarkNetwork := hxu ▸ hx
  have hxu_max : IsMaxOn (fun y ↦ benchmarkNetwork.aggregateUtility y.1 y.2)
      (feasibleSet benchmarkNetwork) (euc6ToPairCLE u) := hxu ▸ hmax
  exact ⟨u, hxu_mem, hxu_max,
    (isMaxOn_feasibleSet_iff_exists_isStdKKT benchmarkNetwork_isPhysical.1
      benchmarkNetwork_hasStdSlater hxu_mem).1 hxu_max⟩

end Papers.arxiv_2404_18187
