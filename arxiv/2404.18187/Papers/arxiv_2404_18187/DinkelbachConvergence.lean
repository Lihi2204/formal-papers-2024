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

public import Papers.arxiv_2404_18187.EnergyEfficiency

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dinkelbach Value Regularity, KKT Subproblem Optimality, and Algorithm 1 Convergence

Formalization of the parametric Dinkelbach equivalence, master value-function analysis, KKT
optimality of subproblem (\ref{eepp3}), and global + Crouzeix–Ferland–Schaible linear
convergence and finite termination of Algorithm 1 (`Writeup.tex:277-313`) in Abouelmaati,
Aboagye, and Tabassum (`arXiv:2404.18187v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.18187».negDinkelbachMaxObjEuc`,
  `Papers.«arxiv-2404.18187».isMaxOn_dinkelbachMaxObj_iff_exists_isStdKKT`: KKT optimality
  characterization of each convex parametric subproblem (\ref{eepp3}) on
  `EuclideanSpace ℝ (Fin 6)`.
* `Papers.«arxiv-2404.18187».convexOn_dinkelbachMaxVal`,
  `Papers.«arxiv-2404.18187».strictAnti_dinkelbachMaxVal`,
  `Papers.«arxiv-2404.18187».dinkelbachMaxVal_sub_bounds_explicit`,
  `Papers.«arxiv-2404.18187».lipschitzWith_dinkelbachMaxVal`,
  `Papers.«arxiv-2404.18187».continuous_dinkelbachMaxVal`: convexity, strict antitonicity,
  two-sided difference bounds, and Lipschitz continuity of $F(\eta)$.
* `Papers.«arxiv-2404.18187».isMaxOn_energyEfficiency_iff_isMaxOn_dinkelbachMaxObj`,
  `Papers.«arxiv-2404.18187».isMaxOn_energyEfficiency_iff_dinkelbachMaxVal_eq_zero`,
  `Papers.«arxiv-2404.18187».existsUnique_dinkelbachMaxVal_eq_zero`,
  `Papers.«arxiv-2404.18187».isMaxOn_energyEfficiency_of_dinkelbachMaxVal_eq_zero`: Dinkelbach
  root equivalence theorem.
* `Papers.«arxiv-2404.18187».IsEEAlgorithmSeq`,
  `Papers.«arxiv-2404.18187».exists_isEEAlgorithmSeq`,
  `Papers.«arxiv-2404.18187».IsEEAlgorithmSeq.exists_isGreatest_and_tendsto`: Algorithm 1
  iteration predicate, existence, monotonicity, stopping criteria, and global convergence.
* `Papers.«arxiv-2404.18187».eeContractionFactor`,
  `Papers.«arxiv-2404.18187».IsEEAlgorithmSeq.one_step_linear_rate`,
  `Papers.«arxiv-2404.18187».IsEEAlgorithmSeq.linear_convergence_pow`,
  `Papers.«arxiv-2404.18187».IsEEAlgorithmSeq.exists_delta_termination_with_gap`:
  Crouzeix–Ferland–Schaible linear convergence rate and finite $\delta$-termination.
-/

public section

namespace Papers.arxiv_2404_18187

open Filter Set Topology

open SemiISaCNetwork

/-! ### 1. KKT Optimality of Parametric Subproblem (\ref{eepp3}) on `EuclideanSpace ℝ (Fin 6)` -/

section SubproblemKKT

/-- Negated parametric objective of (\ref{eepp3}) pulled back to `EuclideanSpace ℝ (Fin 6)`. -/
noncomputable def negDinkelbachMaxObjEuc {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  -dinkelbachMaxObj net η (euc6ToPairCLE u)

/-- Definitional unfolding of `negDinkelbachMaxObjEuc`. -/
lemma negDinkelbachMaxObjEuc_def {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ) :
    negDinkelbachMaxObjEuc net η = fun u ↦ -dinkelbachMaxObj net η (euc6ToPairCLE u) := by
  ext u; rw [negDinkelbachMaxObjEuc]

/-- Evaluation lemma for `negDinkelbachMaxObjEuc`. -/
@[simp, grind =] lemma negDinkelbachMaxObjEuc_apply {J : ℕ} (net : SemiISaCNetwork J) (η : ℝ)
    (u : EuclideanSpace ℝ (Fin 6)) :
    negDinkelbachMaxObjEuc net η u =
      negUtilityEuc net u + η * net.totalPower (euc6ToPairCLE u).1 := by
  rw [negDinkelbachMaxObjEuc, dinkelbachMaxObj_apply, negUtilityEuc_apply]
  ring

private noncomputable def totalPowerEucCLM : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).comp
      ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).comp
        euc6ToPairCLE.toContinuousLinearMap)

private lemma differentiableAt_totalPowerEuc {J : ℕ} (net : SemiISaCNetwork J)
    (u : EuclideanSpace ℝ (Fin 6)) :
    DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 6) ↦
      net.totalPower (euc6ToPairCLE v).1) u := by
  have h : (fun v : EuclideanSpace ℝ (Fin 6) ↦ net.totalPower (euc6ToPairCLE v).1) =
      fun v ↦ totalPowerEucCLM v + net.circuitPower := by
    ext v; simp [totalPowerEucCLM, totalPower_def]
  rw [h]
  exact totalPowerEucCLM.differentiableAt.add_const net.circuitPower

private lemma differentiableAt_negDinkelbachMaxObjEuc {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (η : ℝ) {u : EuclideanSpace ℝ (Fin 6)} (hu : u ∈ posOrthantEuc) :
    DifferentiableAt ℝ (negDinkelbachMaxObjEuc net η) u := by
  have hcomb : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 6) ↦
      negUtilityEuc net v + η * net.totalPower (euc6ToPairCLE v).1) u :=
    (differentiableAt_negUtilityEuc hnet hu).fun_add
      ((differentiableAt_totalPowerEuc net u).const_mul η)
  refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun v ↦ ?_)
  exact negDinkelbachMaxObjEuc_apply net η v

/-- **Boyd–Vandenberghe KKT characterization of parametric subproblem (\ref{eepp3})**
(`Writeup.tex:311`): under Slater's condition, for every `η : ℝ`, a feasible point
`euc6ToPairCLE u` maximizes `dinkelbachMaxObj net η` over `feasibleSet net` if and only if
`u` satisfies `Optimization.IsStdKKT`. -/
theorem isMaxOn_dinkelbachMaxObj_iff_exists_isStdKKT {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical)
    (hSlater : Optimization.HasStdSlater posOrthant (ineqConstraints net) bandwidthSumCLM 1)
    (η : ℝ) {u : EuclideanSpace ℝ (Fin 6)} (hu : euc6ToPairCLE u ∈ feasibleSet net) :
    IsMaxOn (dinkelbachMaxObj net η) (feasibleSet net) (euc6ToPairCLE u) ↔
      ∃ (lam : Fin 5 → ℝ) (ν : ℝ),
        Optimization.IsStdKKT posOrthantEuc (negDinkelbachMaxObjEuc net η)
          (ineqConstraintsEuc net) bandwidthSumEucCLM 1 u lam ν := by
  have hOpen : IsOpen posOrthantEuc := by
    rw [posOrthantEuc_def]
    exact isOpen_posOrthant.preimage euc6ToPairCLE.continuous
  have hf_conv : ConvexOn ℝ posOrthantEuc (negDinkelbachMaxObjEuc net η) := by
    rw [posOrthantEuc_def]
    exact ((convexOn_neg_dinkelbachMaxObj hnet η).comp_linearMap
      euc6ToPairCLE.toLinearMap).congr fun v _ ↦ by
        rw [negDinkelbachMaxObjEuc_def]; rfl
  have hg_conv : ∀ i, ConvexOn ℝ posOrthantEuc (ineqConstraintsEuc net i) := fun i ↦ by
    rw [posOrthantEuc_def]
    exact ((convexOn_ineqConstraints hnet i).comp_linearMap euc6ToPairCLE.toLinearMap).congr
      fun v _ ↦ by rw [ineqConstraintsEuc_def]; rfl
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
      IsMaxOn (dinkelbachMaxObj net η) (feasibleSet net) (euc6ToPairCLE u) ↔
        IsMinOn (negDinkelbachMaxObjEuc net η)
          (Optimization.stdConvexFeasibleSet posOrthantEuc (ineqConstraintsEuc net)
            bandwidthSumEucCLM 1) u := by
    simp only [isMaxOn_iff, isMinOn_iff, Optimization.mem_stdConvexFeasibleSet_iff,
      isStdFeasibleEuc_iff, negDinkelbachMaxObjEuc, neg_le_neg_iff]
    constructor
    · intro h v hv; exact h (euc6ToPairCLE v) hv
    · intro h y hy; simpa using h (euc6ToPairCLE.symm y) (by simpa using hy)
  rw [hmax_iff]
  exact Optimization.isMinOn_stdConvexFeasibleSet_iff_exists_isStdKKT_of_isOpen hOpen hf_conv
    hg_conv (differentiableAt_negDinkelbachMaxObjEuc hnet η hu_pos)
    (fun i ↦ differentiableAt_ineqConstraintsEuc hnet hu_pos i) hSlaterEuc hu_std

end SubproblemKKT

/-! ### 2. Master Value Function Regularity and Dinkelbach Equivalence Theorem -/

section ValueFunctionAndEquivalence

private lemma continuousOn_neg_aggregateUtility_feasibleSet {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) :
    ContinuousOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
      (feasibleSet net) :=
  (continuousOn_aggregateUtility_feasibleSet hnet).neg

/-- Convexity of `dinkelbachMaxVal net` on `ℝ` (`F(η)` as pointwise supremum of affine
functions). -/
theorem convexOn_dinkelbachMaxVal {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) :
    ConvexOn ℝ Set.univ (dinkelbachMaxVal net) := by
  have hconc := Optimization.concaveOn_dinkelbachVal hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
  refine ⟨convex_univ, fun η₁ _ η₂ _ a b ha hb hab ↦ ?_⟩
  have h := hconc.2 (Set.mem_univ (-η₁)) (Set.mem_univ (-η₂)) ha hb hab
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, dinkelbachMaxVal_eq_neg_dinkelbachVal,
    dinkelbachMaxVal_eq_neg_dinkelbachVal]
  simp only [smul_eq_mul] at h ⊢
  rw [show a * -η₁ + b * -η₂ = -(a * η₁ + b * η₂) by ring] at h
  linarith

/-- Two-sided difference bounds on `dinkelbachMaxVal net` in terms of extremal total power over
`feasibleSet net`. -/
theorem dinkelbachMaxVal_sub_bounds {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    (η₂ - η₁) *
        sInf ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.totalPower x.1) '' feasibleSet net) ≤
        dinkelbachMaxVal net η₁ - dinkelbachMaxVal net η₂ ∧
      dinkelbachMaxVal net η₁ - dinkelbachMaxVal net η₂ ≤
        (η₂ - η₁) *
          sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.totalPower x.1) '' feasibleSet net) := by
  have hbd := Optimization.dinkelbachVal_sub_bounds hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
    (neg_le_neg hη)
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, dinkelbachMaxVal_eq_neg_dinkelbachVal]
  have heq1 : -η₁ - -η₂ = η₂ - η₁ := by ring
  have heq2 : -Optimization.dinkelbachVal
      (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
      (fun y ↦ net.totalPower y.1) (feasibleSet net) (-η₁) -
      -Optimization.dinkelbachVal
      (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
      (fun y ↦ net.totalPower y.1) (feasibleSet net) (-η₂) =
      Optimization.dinkelbachVal
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
        (fun y ↦ net.totalPower y.1) (feasibleSet net) (-η₂) -
      Optimization.dinkelbachVal
        (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
        (fun y ↦ net.totalPower y.1) (feasibleSet net) (-η₁) := by ring
  simpa [heq1, heq2] using hbd

/-- Explicit two-sided difference bounds
$(\eta_2 - \eta_1)(3 P_{\min} + \omega) \le F(\eta_1) - F(\eta_2) \le
(\eta_2 - \eta_1)(P_{\max} + \omega)$ for $\eta_1 \le \eta_2$. -/
theorem dinkelbachMaxVal_sub_bounds_explicit {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) :
    (η₂ - η₁) * (3 * powMin net + net.circuitPower) ≤
        dinkelbachMaxVal net η₁ - dinkelbachMaxVal net η₂ ∧
      dinkelbachMaxVal net η₁ - dinkelbachMaxVal net η₂ ≤
        (η₂ - η₁) * (net.pMax + net.circuitPower) := by
  obtain ⟨hlo, hhi⟩ := dinkelbachMaxVal_sub_bounds hnet hg hr hc hne hη
  have hη0 : 0 ≤ η₂ - η₁ := sub_nonneg.mpr hη
  have hS_ne : ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.totalPower x.1) ''
      feasibleSet net).Nonempty := hne.image _
  have hlb_inf : 3 * powMin net + net.circuitPower ≤
      sInf ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.totalPower x.1) '' feasibleSet net) := by
    refine le_csInf hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact totalPower_ge_lowerBound hnet hg hx
  have hsup_ub :
      sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.totalPower x.1) '' feasibleSet net) ≤
      net.pMax + net.circuitPower := by
    refine csSup_le hS_ne ?_
    rintro _ ⟨x, hx, rfl⟩
    exact totalPower_le_upperBound hx
  exact ⟨(mul_le_mul_of_nonneg_left hlb_inf hη0).trans hlo,
    hhi.trans (mul_le_mul_of_nonneg_left hsup_ub hη0)⟩

/-- Strict antitonicity of `dinkelbachMaxVal net` on `ℝ`. -/
theorem strictAnti_dinkelbachMaxVal {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) :
    StrictAnti (dinkelbachMaxVal net) := by
  have hanti := Optimization.strictAnti_dinkelbachVal hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx)
  intro η₁ η₂ hη
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, dinkelbachMaxVal_eq_neg_dinkelbachVal]
  exact neg_lt_neg (hanti (neg_lt_neg hη))

/-- Global Lipschitz continuity of `dinkelbachMaxVal net` with constant `sSup (totalPower '' K)`. -/
theorem lipschitzWith_dinkelbachMaxVal {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) :
    LipschitzWith
      (Real.toNNReal (sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.totalPower x.1) ''
        feasibleSet net)))
      (dinkelbachMaxVal net) := by
  have hlip := Optimization.lipschitzWith_dinkelbachVal hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx)
  refine LipschitzWith.of_dist_le_mul fun η₁ η₂ ↦ ?_
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, dinkelbachMaxVal_eq_neg_dinkelbachVal, dist_neg_neg]
  simpa [Real.dist_eq, dist_neg_neg] using hlip.dist_le_mul (-η₁) (-η₂)

/-- Global Lipschitz continuity of `dinkelbachMaxVal net` with explicit constant
`net.pMax + net.circuitPower`. -/
theorem lipschitzWith_dinkelbachMaxVal_pMax {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) :
    LipschitzWith (Real.toNNReal (net.pMax + net.circuitPower)) (dinkelbachMaxVal net) := by
  refine (lipschitzWith_dinkelbachMaxVal hnet hg hr hc hne).weaken (Real.toNNReal_le_toNNReal ?_)
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact totalPower_le_upperBound hx

/-- Global continuity of `dinkelbachMaxVal net` on `ℝ`. -/
theorem continuous_dinkelbachMaxVal {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) :
    Continuous (dinkelbachMaxVal net) :=
  (lipschitzWith_dinkelbachMaxVal_pMax hnet hg hr hc hne).continuous

/-- At `η = 0`, `dinkelbachMaxVal net 0` equals the optimal aggregate utility of (\ref{eepp}). -/
theorem dinkelbachMaxVal_zero_eq_sSup_aggregateUtility {J : ℕ} (net : SemiISaCNetwork J) :
    dinkelbachMaxVal net 0 =
      sSup ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.aggregateUtility x.1 x.2) ''
        feasibleSet net) := by
  simp [dinkelbachMaxVal_def]

/-- Nonnegativity of `dinkelbachMaxVal net 0` on a nonempty feasible set under `IsPhysical`. -/
theorem dinkelbachMaxVal_zero_nonneg {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hne : (feasibleSet net).Nonempty) :
    0 ≤ dinkelbachMaxVal net 0 := by
  obtain ⟨x, hx⟩ := hne
  have hxPos := (mem_posOrthant_iff x).1 (feasibleSet_subset_posOrthant net hx)
  have h0 : 0 ≤ net.aggregateUtility x.1 x.2 :=
    aggregateUtility_nonneg hnet (fun s ↦ (hxPos.1 s).le) (fun s ↦ (hxPos.2 s).le)
  rw [dinkelbachMaxVal_zero_eq_sSup_aggregateUtility]
  exact h0.trans (le_csSup (bddAbove_aggregateUtility_feasibleSet hnet) ⟨x, hx, rfl⟩)

/-- Nonpositivity characterization: `dinkelbachMaxVal net η ≤ 0 ↔ ∀ x ∈ K, EE x ≤ η`. -/
theorem dinkelbachMaxVal_nonpos_iff {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) (η : ℝ) :
    dinkelbachMaxVal net η ≤ 0 ↔
      ∀ x ∈ feasibleSet net, net.energyEfficiency x.1 x.2 ≤ η := by
  have hiff := Optimization.dinkelbachVal_nonneg_iff hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx) (-η)
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_nonpos]
  refine hiff.trans (forall₂_congr fun x _ ↦ ?_)
  rw [energyEfficiency_def, neg_div]
  exact neg_le_neg_iff

/-- Nonnegativity characterization: `0 ≤ dinkelbachMaxVal net η ↔ ∃ x ∈ K, η ≤ EE x`. -/
theorem dinkelbachMaxVal_nonneg_iff {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) (η : ℝ) :
    0 ≤ dinkelbachMaxVal net η ↔
      ∃ x ∈ feasibleSet net, η ≤ net.energyEfficiency x.1 x.2 := by
  have hiff := Optimization.dinkelbachVal_nonpos_iff hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx) (-η)
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_nonneg]
  refine hiff.trans (exists_congr fun x ↦ and_congr_right fun _ ↦ ?_)
  rw [energyEfficiency_def, neg_div]
  exact neg_le_neg_iff

/-- Strict positivity characterization: `0 < dinkelbachMaxVal net η ↔ ∃ x ∈ K, η < EE x`. -/
theorem dinkelbachMaxVal_pos_iff {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) (η : ℝ) :
    0 < dinkelbachMaxVal net η ↔
      ∃ x ∈ feasibleSet net, η < net.energyEfficiency x.1 x.2 := by
  have hiff := Optimization.dinkelbachVal_neg_iff hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx) (-η)
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_pos]
  refine hiff.trans (exists_congr fun x ↦ and_congr_right fun _ ↦ ?_)
  rw [energyEfficiency_def, neg_div]
  exact neg_lt_neg_iff

/-- Strict negativity characterization: `dinkelbachMaxVal net η < 0 ↔ ∀ x ∈ K, EE x < η`. -/
theorem dinkelbachMaxVal_neg_iff {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) (η : ℝ) :
    dinkelbachMaxVal net η < 0 ↔
      ∀ x ∈ feasibleSet net, net.energyEfficiency x.1 x.2 < η := by
  have hiff := Optimization.dinkelbachVal_pos_iff hne (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx) (-η)
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_lt_zero]
  refine hiff.trans (forall₂_congr fun x _ ↦ ?_)
  rw [energyEfficiency_def, neg_div]
  exact neg_lt_neg_iff

/-- **Dinkelbach parametric equivalence** (`Writeup.tex:311`): a feasible point `xStar` globally
maximizes `energyEfficiency` on `feasibleSet net` if and only if `xStar` globally maximizes
`dinkelbachMaxObj net (net.energyEfficiency xStar.1 xStar.2)`. -/
theorem isMaxOn_energyEfficiency_iff_isMaxOn_dinkelbachMaxObj {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hxStar : xStar ∈ feasibleSet net) :
    IsMaxOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2)
        (feasibleSet net) xStar ↔
      IsMaxOn (dinkelbachMaxObj net (net.energyEfficiency xStar.1 xStar.2))
        (feasibleSet net) xStar := by
  have hiff := Optimization.isMinOn_div_iff_isMinOn_dinkelbachObj
    (f := fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
    (g := fun y ↦ net.totalPower y.1)
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx) hxStar
  have hmin : IsMinOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        -net.aggregateUtility x.1 x.2 / net.totalPower x.1) (feasibleSet net) xStar ↔
      IsMaxOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2)
        (feasibleSet net) xStar := by
    simp only [isMinOn_iff, isMaxOn_iff, energyEfficiency_def, neg_div, neg_le_neg_iff]
  have hobj :
      IsMinOn
        (Optimization.dinkelbachObj
          (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
          (fun y ↦ net.totalPower y.1)
          (-net.aggregateUtility xStar.1 xStar.2 / net.totalPower xStar.1))
        (feasibleSet net) xStar ↔
      IsMaxOn (dinkelbachMaxObj net (net.energyEfficiency xStar.1 xStar.2))
        (feasibleSet net) xStar := by
    have heq : -net.aggregateUtility xStar.1 xStar.2 / net.totalPower xStar.1 =
        -net.energyEfficiency xStar.1 xStar.2 := by
      rw [energyEfficiency_def, neg_div]
    rw [heq]
    exact (isMaxOn_dinkelbachMaxObj_iff_isMinOn_dinkelbachObj net (feasibleSet net)
      (net.energyEfficiency xStar.1 xStar.2) xStar).symm
  exact hmin.symm.trans (hiff.trans hobj)

/-- **Dinkelbach root characterization of EE optimality**: a feasible point `xStar` maximizes
`energyEfficiency` over `feasibleSet net` if and only if
`dinkelbachMaxVal net (net.energyEfficiency xStar.1 xStar.2) = 0`. -/
theorem isMaxOn_energyEfficiency_iff_dinkelbachMaxVal_eq_zero {J : ℕ}
    {net : SemiISaCNetwork J} (hnet : net.IsPhysical) (hg : net.HasPosGains)
    (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hxStar : xStar ∈ feasibleSet net) :
    IsMaxOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2)
        (feasibleSet net) xStar ↔
      dinkelbachMaxVal net (net.energyEfficiency xStar.1 xStar.2) = 0 := by
  have hiff := Optimization.isMinOn_div_iff_dinkelbachVal_eq_zero
    (isCompact_feasibleSet hnet hg hr hc)
    (continuousOn_neg_aggregateUtility_feasibleSet hnet) (continuousOn_totalPower_feasibleSet net)
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx) hxStar
  have hmin : IsMinOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦
        -net.aggregateUtility x.1 x.2 / net.totalPower x.1) (feasibleSet net) xStar ↔
      IsMaxOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2)
        (feasibleSet net) xStar := by
    simp only [isMinOn_iff, isMaxOn_iff, energyEfficiency_def, neg_div, neg_le_neg_iff]
  rw [← hmin, hiff, dinkelbachMaxVal_eq_neg_dinkelbachVal, energyEfficiency_def, neg_div,
    neg_eq_zero]

/-- Root characterization `dinkelbachMaxVal net ηStar = 0 ↔ IsGreatest (EE '' K) ηStar`. -/
theorem dinkelbachMaxVal_eq_zero_iff_isGreatest {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) (ηStar : ℝ) :
    dinkelbachMaxVal net ηStar = 0 ↔
      IsGreatest
        ((fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2) ''
          feasibleSet net)
        ηStar := by
  have hiff := Optimization.dinkelbachVal_eq_zero_iff_isLeast hne
    (isCompact_feasibleSet hnet hg hr hc) (continuousOn_neg_aggregateUtility_feasibleSet hnet)
    (continuousOn_totalPower_feasibleSet net) (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx)
    (-ηStar)
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_eq_zero, hiff]
  constructor
  · rintro ⟨⟨x, hx, hval⟩, hlb⟩
    refine ⟨⟨x, hx, ?_⟩, ?_⟩
    · dsimp only at hval ⊢
      rw [energyEfficiency_def]
      linarith [show -net.aggregateUtility x.1 x.2 / net.totalPower x.1 =
        -(net.aggregateUtility x.1 x.2 / net.totalPower x.1) by ring]
    · rintro _ ⟨y, hy, rfl⟩
      have hle := hlb ⟨y, hy, rfl⟩
      dsimp only at hle ⊢
      rw [energyEfficiency_def]
      linarith [show -net.aggregateUtility y.1 y.2 / net.totalPower y.1 =
        -(net.aggregateUtility y.1 y.2 / net.totalPower y.1) by ring]
  · rintro ⟨⟨x, hx, hval⟩, hub⟩
    refine ⟨⟨x, hx, ?_⟩, ?_⟩
    · dsimp only at hval ⊢
      rw [energyEfficiency_def] at hval
      linarith [show -net.aggregateUtility x.1 x.2 / net.totalPower x.1 =
        -(net.aggregateUtility x.1 x.2 / net.totalPower x.1) by ring]
    · rintro _ ⟨y, hy, rfl⟩
      have hle := hub ⟨y, hy, rfl⟩
      dsimp only at hle ⊢
      rw [energyEfficiency_def] at hle
      linarith [show -net.aggregateUtility y.1 y.2 / net.totalPower y.1 =
        -(net.aggregateUtility y.1 y.2 / net.totalPower y.1) by ring]

/-- **Existence and uniqueness of the Dinkelbach root** (`Writeup.tex:311`): there exists a
unique `ηStar` solving `dinkelbachMaxVal net ηStar = 0` (which automatically satisfies
`0 ≤ ηStar`). -/
theorem existsUnique_dinkelbachMaxVal_eq_zero {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) (hne : (feasibleSet net).Nonempty) :
    ∃! ηStar, dinkelbachMaxVal net ηStar = 0 := by
  obtain ⟨rStar, hrStar, huniq⟩ := Optimization.existsUnique_dinkelbachVal_eq_zero hne
    (isCompact_feasibleSet hnet hg hr hc) (continuousOn_neg_aggregateUtility_feasibleSet hnet)
    (continuousOn_totalPower_feasibleSet net) (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx)
  refine ⟨-rStar, ?_, fun η hη ↦ ?_⟩
  · dsimp only
    rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_neg, hrStar, neg_zero]
  · dsimp only at hη
    rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_eq_zero] at hη
    linarith [huniq (-η) hη]

/-- Primal recovery at the Dinkelbach root (`Writeup.tex:311`): if `dinkelbachMaxVal net ηStar = 0`
and `xStar ∈ feasibleSet net` solves (\ref{eepp3}) at `ηStar`, then `0 ≤ ηStar`,
`net.energyEfficiency xStar.1 xStar.2 = ηStar`, and `xStar` is globally optimal for
(\ref{eepp1}). -/
theorem isMaxOn_energyEfficiency_of_dinkelbachMaxVal_eq_zero {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {ηStar : ℝ} (hroot : dinkelbachMaxVal net ηStar = 0)
    {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hxStar : xStar ∈ feasibleSet net)
    (hmax : IsMaxOn (dinkelbachMaxObj net ηStar) (feasibleSet net) xStar) :
    0 ≤ ηStar ∧ net.energyEfficiency xStar.1 xStar.2 = ηStar ∧
      IsMaxOn (fun x : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency x.1 x.2)
        (feasibleSet net) xStar := by
  have hmin := (isMaxOn_dinkelbachMaxObj_iff_isMinOn_dinkelbachObj net (feasibleSet net) ηStar
    xStar).1 hmax
  have hval_zero : Optimization.dinkelbachVal
      (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
      (fun y ↦ net.totalPower y.1) (feasibleSet net) (-ηStar) = 0 := by
    rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_eq_zero] at hroot
    exact hroot
  obtain ⟨hratio, hmin_div⟩ := Optimization.isMinOn_div_of_dinkelbachVal_eq_zero
    (fun x hx ↦ totalPower_pos_of_mem_feasibleSet hnet hx) hval_zero hxStar hmin
  have hEE : net.energyEfficiency xStar.1 xStar.2 = ηStar := by
    rw [energyEfficiency_def]
    linarith [show -net.aggregateUtility xStar.1 xStar.2 / net.totalPower xStar.1 =
      -(net.aggregateUtility xStar.1 xStar.2 / net.totalPower xStar.1) by ring]
  have hEE_nn : 0 ≤ ηStar := by
    rw [← hEE]
    exact energyEfficiency_nonneg_of_mem_feasibleSet hnet hxStar
  refine ⟨hEE_nn, hEE, ?_⟩
  simp only [isMinOn_iff, isMaxOn_iff, energyEfficiency_def, neg_div, neg_le_neg_iff] at hmin_div ⊢
  exact hmin_div

end ValueFunctionAndEquivalence

/-! ### 3. Algorithm 1: Monotonicity, Global Convergence, Linear Rate, and Termination -/

section Algorithm1

/-- **Algorithm 1 Dinkelbach iteration sequence** (`Writeup.tex:277-290`): initialized at
`η 0 = 0`, each step `k` solves subproblem (\ref{eepp3}) at `η k` for a feasible maximizer
`x (k + 1) ∈ feasibleSet net` and updates `η (k + 1) = net.energyEfficiency (x (k + 1)).1 ...`. -/
def IsEEAlgorithmSeq {J : ℕ} (net : SemiISaCNetwork J)
    (x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (η : ℕ → ℝ) : Prop :=
  η 0 = 0 ∧
    ∀ k, x (k + 1) ∈ feasibleSet net ∧
      IsMaxOn (dinkelbachMaxObj net (η k)) (feasibleSet net) (x (k + 1)) ∧
      η (k + 1) = net.energyEfficiency (x (k + 1)).1 (x (k + 1)).2

/-- Definitional unfolding of `IsEEAlgorithmSeq`. -/
lemma isEEAlgorithmSeq_def {J : ℕ} (net : SemiISaCNetwork J)
    (x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (η : ℕ → ℝ) :
    IsEEAlgorithmSeq net x η =
      (η 0 = 0 ∧
        ∀ k, x (k + 1) ∈ feasibleSet net ∧
          IsMaxOn (dinkelbachMaxObj net (η k)) (feasibleSet net) (x (k + 1)) ∧
          η (k + 1) = net.energyEfficiency (x (k + 1)).1 (x (k + 1)).2) := by
  rw [IsEEAlgorithmSeq]

/-- Characterization of `IsEEAlgorithmSeq`. -/
@[simp, grind =] lemma isEEAlgorithmSeq_iff {J : ℕ} (net : SemiISaCNetwork J)
    (x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (η : ℕ → ℝ) :
    IsEEAlgorithmSeq net x η ↔
      η 0 = 0 ∧
        ∀ k, x (k + 1) ∈ feasibleSet net ∧
          IsMaxOn (dinkelbachMaxObj net (η k)) (feasibleSet net) (x (k + 1)) ∧
          η (k + 1) = net.energyEfficiency (x (k + 1)).1 (x (k + 1)).2 := by
  rw [isEEAlgorithmSeq_def]

/-- Bridge from Algorithm 1 sequences to `Optimization.IsDinkelbachSeq` with `r k = -η k`. -/
theorem IsEEAlgorithmSeq.to_isDinkelbachSeq {J : ℕ} {net : SemiISaCNetwork J}
    {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ} (hseq : IsEEAlgorithmSeq net x η) :
    Optimization.IsDinkelbachSeq (feasibleSet net)
      (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ -net.aggregateUtility y.1 y.2)
      (fun y ↦ net.totalPower y.1) x (fun k ↦ -η k) := by
  rw [Optimization.isDinkelbachSeq_iff]
  intro k
  obtain ⟨hxK, hmax, hη⟩ := (isEEAlgorithmSeq_iff net x η).1 hseq |>.2 k
  refine ⟨hxK, (isMaxOn_dinkelbachMaxObj_iff_isMinOn_dinkelbachObj net (feasibleSet net) (η k)
    (x (k + 1))).1 hmax, ?_⟩
  rw [hη, energyEfficiency_def, neg_div]

/-- Existence of an Algorithm 1 trajectory starting from any initial point and `η 0 = 0`
whenever `feasibleSet net` is nonempty. -/
theorem exists_isEEAlgorithmSeq {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) (x₀ : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ∃ (x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (η : ℕ → ℝ),
      x 0 = x₀ ∧ IsEEAlgorithmSeq net x η := by
  obtain ⟨x, r, hx0, hr0, hseq⟩ := Optimization.exists_isDinkelbachSeq hne
    (isCompact_feasibleSet hnet hg hr hc) (continuousOn_neg_aggregateUtility_feasibleSet hnet)
    (continuousOn_totalPower_feasibleSet net) x₀ 0
  rw [Optimization.isDinkelbachSeq_iff] at hseq
  refine ⟨x, fun k ↦ -r k, hx0, (isEEAlgorithmSeq_iff net x (fun k ↦ -r k)).2 ⟨by simp [hr0],
    fun k ↦ ?_⟩⟩
  obtain ⟨hxK, hmin, hrk⟩ := hseq k
  refine ⟨hxK, ?_, ?_⟩
  · rw [isMaxOn_dinkelbachMaxObj_iff_isMinOn_dinkelbachObj]
    simpa using hmin
  · rw [hrk, energyEfficiency_def, neg_div, neg_neg]

namespace IsEEAlgorithmSeq

/-- Exact step identity for Algorithm 1:
$F(\eta_k) = \mathcal{B}(P_{k+1})(\eta_{k+1} - \eta_k)$. -/
theorem dinkelbachMaxVal_eq_mul_sub {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ} (hseq : IsEEAlgorithmSeq net x η)
    (k : ℕ) :
    dinkelbachMaxVal net (η k) = net.totalPower (x (k + 1)).1 * (η (k + 1) - η k) := by
  have hid := hseq.to_isDinkelbachSeq.dinkelbachVal_eq_mul_sub
    (fun y hy ↦ totalPower_pos_of_mem_feasibleSet hnet hy) k
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, hid]
  ring

/-- Nonnegativity of every Algorithm 1 iterate `0 ≤ η k`. -/
theorem nonneg {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ} (hseq : IsEEAlgorithmSeq net x η)
    (k : ℕ) : 0 ≤ η k := by
  rcases k with _ | m
  · rw [(isEEAlgorithmSeq_iff net x η).1 hseq |>.1]
  · obtain ⟨hxK, _, hη⟩ := (isEEAlgorithmSeq_iff net x η).1 hseq |>.2 m
    rw [hη]
    exact energyEfficiency_nonneg_of_mem_feasibleSet hnet hxK

private lemma overest_neg_zero {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hne : (feasibleSet net).Nonempty) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) :
    ∃ y ∈ feasibleSet net, -net.aggregateUtility y.1 y.2 / net.totalPower y.1 ≤ -η 0 := by
  obtain ⟨y, hy⟩ := hne
  refine ⟨y, hy, ?_⟩
  rw [(isEEAlgorithmSeq_iff net x η).1 hseq |>.1, neg_zero, neg_div, neg_nonpos,
    ← energyEfficiency_def]
  exact energyEfficiency_nonneg_of_mem_feasibleSet hnet hy

/-- Monotonicity of Algorithm 1 EE iterates `Monotone η` (`η k ≤ η (k + 1)`). -/
theorem monotone {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hne : (feasibleSet net).Nonempty) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) : Monotone η := by
  have hanti := hseq.to_isDinkelbachSeq.antitone
    (fun y hy ↦ totalPower_pos_of_mem_feasibleSet hnet hy) (overest_neg_zero hnet hne hseq)
  intro i j hij
  have := hanti hij
  linarith

/-- Nonnegativity of the parametric residual `0 ≤ dinkelbachMaxVal net (η k)` along Algorithm 1. -/
theorem dinkelbachMaxVal_nonneg {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hne : (feasibleSet net).Nonempty) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) (k : ℕ) :
    0 ≤ dinkelbachMaxVal net (η k) := by
  have hnp := hseq.to_isDinkelbachSeq.dinkelbachVal_nonpos
    (fun y hy ↦ totalPower_pos_of_mem_feasibleSet hnet hy) (overest_neg_zero hnet hne hseq) k
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal]
  linarith

/-- Strict single-step improvement characterization
`η k < η (k + 1) ↔ 0 < dinkelbachMaxVal net (η k)`. -/
theorem iter_succ_gt_iff_dinkelbachMaxVal_pos {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) (k : ℕ) :
    η k < η (k + 1) ↔ 0 < dinkelbachMaxVal net (η k) := by
  have hiff := hseq.to_isDinkelbachSeq.iter_succ_lt_iff_dinkelbachVal_neg
    (fun y hy ↦ totalPower_pos_of_mem_feasibleSet hnet hy) k
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal]
  constructor
  · intro hlt; linarith [hiff.mp (by linarith)]
  · intro hpos; linarith [hiff.mpr (by linarith)]

/-- Exact stopping criterion (`Writeup.tex:282`):
`η (k + 1) = η k ↔ dinkelbachMaxVal net (η k) = 0`. -/
theorem iter_succ_eq_iff_dinkelbachMaxVal_eq_zero {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) (k : ℕ) :
    η (k + 1) = η k ↔ dinkelbachMaxVal net (η k) = 0 := by
  have hiff := hseq.to_isDinkelbachSeq.iter_succ_eq_iff_dinkelbachVal_eq_zero
    (fun y hy ↦ totalPower_pos_of_mem_feasibleSet hnet hy) k
  rw [dinkelbachMaxVal_eq_neg_dinkelbachVal]
  constructor
  · intro heq; linarith [hiff.mp (by linarith)]
  · intro hz; linarith [hiff.mpr (by linarith)]

/-- Upper bound `η k ≤ ηStar` against the optimal EE `ηStar`. -/
theorem le_of_isGreatest {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hne : (feasibleSet net).Nonempty) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) {ηStar : ℝ}
    (hηStar : IsGreatest
      ((fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2) ''
        feasibleSet net) ηStar)
    (k : ℕ) : η k ≤ ηStar := by
  rcases k with _ | m
  · rw [(isEEAlgorithmSeq_iff net x η).1 hseq |>.1]
    obtain ⟨y, hy⟩ := hne
    exact (energyEfficiency_nonneg_of_mem_feasibleSet hnet hy).trans (hηStar.2 ⟨y, hy, rfl⟩)
  · obtain ⟨hxK, _, hη⟩ := (isEEAlgorithmSeq_iff net x η).1 hseq |>.2 m
    rw [hη]
    exact hηStar.2 ⟨x (m + 1), hxK, rfl⟩

/-- **Global convergence of Algorithm 1** (`Writeup.tex:311`): `η` converges monotonically from
`0` up to the unique optimal energy efficiency `ηStar`, and `F(η k)` converges to `0`. -/
theorem exists_isGreatest_and_tendsto {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) :
    ∃ ηStar, 0 ≤ ηStar ∧
      IsGreatest
        ((fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2) ''
          feasibleSet net) ηStar ∧
      (∀ k, η k ≤ ηStar) ∧
      Tendsto η atTop (𝓝 ηStar) ∧
      Tendsto (fun k ↦ dinkelbachMaxVal net (η k)) atTop (𝓝 0) := by
  obtain ⟨rStar, hrStar, htend_r⟩ := Optimization.exists_isLeast_and_tendsto_of_isDinkelbachSeq hne
    (isCompact_feasibleSet hnet hg hr hc) (continuousOn_neg_aggregateUtility_feasibleSet hnet)
    (continuousOn_totalPower_feasibleSet net) (fun y hy ↦ totalPower_pos_of_mem_feasibleSet hnet hy)
    hseq.to_isDinkelbachSeq
  have hroot : dinkelbachMaxVal net (-rStar) = 0 := by
    have hdv := (Optimization.dinkelbachVal_eq_zero_iff_isLeast hne
      (isCompact_feasibleSet hnet hg hr hc) (continuousOn_neg_aggregateUtility_feasibleSet hnet)
      (continuousOn_totalPower_feasibleSet net)
      (fun y hy ↦ totalPower_pos_of_mem_feasibleSet hnet hy) rStar).mpr hrStar
    rw [dinkelbachMaxVal_eq_neg_dinkelbachVal, neg_neg, hdv, neg_zero]
  have hgreat : IsGreatest
      ((fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2) ''
        feasibleSet net) (-rStar) :=
    (dinkelbachMaxVal_eq_zero_iff_isGreatest hnet hg hr hc hne (-rStar)).1 hroot
  have hnn : 0 ≤ -rStar := (hseq.nonneg hnet 0).trans (hseq.le_of_isGreatest hnet hne hgreat 0)
  have htend_η : Tendsto η atTop (𝓝 (-rStar)) := by
    simpa using htend_r.neg
  have htend_val : Tendsto (fun k ↦ dinkelbachMaxVal net (η k)) atTop (𝓝 0) := by
    have hcont := (continuous_dinkelbachMaxVal hnet hg hr hc hne).continuousAt.tendsto.comp htend_η
    rwa [hroot] at hcont
  exact ⟨-rStar, hnn, hgreat, fun k ↦ hseq.le_of_isGreatest hnet hne hgreat k, htend_η, htend_val⟩

/-- One-step Crouzeix–Ferland–Schaible quotient bound: for any feasible `xStar ∈ K` with
`ηStar = EE xStar`, `ηStar - η (k + 1) ≤ (ηStar - η k) * (1 - B(xStar) / B(x (k + 1)))`. -/
theorem iter_sub_le_mul_one_sub_div {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ} (hseq : IsEEAlgorithmSeq net x η)
    {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hxStar : xStar ∈ feasibleSet net) (k : ℕ) :
    net.energyEfficiency xStar.1 xStar.2 - η (k + 1) ≤
      (net.energyEfficiency xStar.1 xStar.2 - η k) *
        (1 - net.totalPower xStar.1 / net.totalPower (x (k + 1)).1) := by
  have hbd := hseq.to_isDinkelbachSeq.iter_sub_le_mul_one_sub_div
    (fun y hy ↦ totalPower_pos_of_mem_feasibleSet hnet hy) hxStar k
  rw [energyEfficiency_def]
  have h1 : -net.aggregateUtility xStar.1 xStar.2 / net.totalPower xStar.1 =
      -(net.aggregateUtility xStar.1 xStar.2 / net.totalPower xStar.1) := by ring
  rw [h1] at hbd
  linarith

/-- At every strictly sub-optimal iteration `η k < ηStar`, the next iterate consumes at least as
much power as any optimal allocation: `B(xStar) ≤ B(x (k + 1))`. -/
theorem totalPower_opt_le_totalPower_succ_of_lt {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hxStar : xStar ∈ feasibleSet net)
    (hmaxEE : IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2)
      (feasibleSet net) xStar)
    {k : ℕ} (hlt : η k < net.energyEfficiency xStar.1 xStar.2) :
    net.totalPower xStar.1 ≤ net.totalPower (x (k + 1)).1 := by
  set ηStar := net.energyEfficiency xStar.1 xStar.2
  obtain ⟨hxk_mem, hxk_max, _⟩ := (isEEAlgorithmSeq_iff net x η).1 hseq |>.2 k
  have hB_star : 0 < net.totalPower xStar.1 := totalPower_pos_of_mem_feasibleSet hnet hxStar
  have hB_next : 0 < net.totalPower (x (k + 1)).1 :=
    totalPower_pos_of_mem_feasibleSet hnet hxk_mem
  have h1 : dinkelbachMaxObj net (η k) xStar ≤ dinkelbachMaxObj net (η k) (x (k + 1)) :=
    hxk_max hxStar
  have h2 : dinkelbachMaxObj net ηStar (x (k + 1)) ≤ 0 := by
    rw [dinkelbachMaxObj_apply, sub_nonpos, ← div_le_iff₀ hB_next, ← energyEfficiency_def]
    exact hmaxEE hxk_mem
  have h3 : dinkelbachMaxObj net ηStar xStar = 0 := by
    rw [dinkelbachMaxObj_apply, show ηStar = net.aggregateUtility xStar.1 xStar.2 /
      net.totalPower xStar.1 by rw [show ηStar = net.energyEfficiency xStar.1 xStar.2 from rfl,
      energyEfficiency_def]]
    rw [div_mul_cancel₀ _ hB_star.ne', sub_self]
  have hdiff : (ηStar - η k) * net.totalPower xStar.1 ≤
      (ηStar - η k) * net.totalPower (x (k + 1)).1 := by
    simp only [dinkelbachMaxObj_apply] at h1 h2 h3
    linarith
  exact le_of_mul_le_mul_left hdiff (sub_pos.mpr hlt)

end IsEEAlgorithmSeq

/-- Uniform Crouzeix–Ferland–Schaible linear contraction factor for Algorithm 1:
$\rho = 1 - (3 P_{\min} + \omega) / (P_{\max} + \omega)$. -/
noncomputable def eeContractionFactor {J : ℕ} (net : SemiISaCNetwork J) : ℝ :=
  1 - (3 * powMin net + net.circuitPower) / (net.pMax + net.circuitPower)

/-- Definitional unfolding of `eeContractionFactor`. -/
lemma eeContractionFactor_def {J : ℕ} (net : SemiISaCNetwork J) :
    eeContractionFactor net =
      1 - (3 * powMin net + net.circuitPower) / (net.pMax + net.circuitPower) := by
  rw [eeContractionFactor]

/-- Whenever `feasibleSet net` is nonempty under `IsPhysical`, `HasPosGains`, and positive QoS
thresholds, the contraction factor satisfies `0 ≤ eeContractionFactor net < 1`. -/
theorem eeContractionFactor_bounds {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    (hne : (feasibleSet net).Nonempty) :
    0 ≤ eeContractionFactor net ∧ eeContractionFactor net < 1 := by
  obtain ⟨y, hy⟩ := hne
  have hlo := totalPower_ge_lowerBound hnet hg hy
  have hhi := totalPower_le_upperBound hy
  have hBmin_pos : 0 < 3 * powMin net + net.circuitPower :=
    lowerPowerBound_pos hnet hg hr hc
  have hBmax_pos : 0 < net.pMax + net.circuitPower := by linarith
  have hratio_le : (3 * powMin net + net.circuitPower) / (net.pMax + net.circuitPower) ≤ 1 :=
    (div_le_one hBmax_pos).2 (by linarith)
  have hratio_pos : 0 < (3 * powMin net + net.circuitPower) / (net.pMax + net.circuitPower) :=
    div_pos hBmin_pos hBmax_pos
  rw [eeContractionFactor_def]
  exact ⟨by linarith, by linarith⟩

namespace IsEEAlgorithmSeq

/-- **One-step Crouzeix–Ferland–Schaible linear convergence inequality** (`crouzeix1985algorithm`,
`Writeup.tex:313`): for optimal `(xStar, ηStar)`,
$\eta^\star - \eta_{k+1} \le \rho (\eta^\star - \eta_k)$ at every step $k$. -/
theorem one_step_linear_rate {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ} (hseq : IsEEAlgorithmSeq net x η)
    {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hxStar : xStar ∈ feasibleSet net)
    (hmaxEE : IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2)
      (feasibleSet net) xStar) (k : ℕ) :
    net.energyEfficiency xStar.1 xStar.2 - η (k + 1) ≤
      eeContractionFactor net * (net.energyEfficiency xStar.1 xStar.2 - η k) := by
  set ηStar := net.energyEfficiency xStar.1 xStar.2
  have hxk_mem : x (k + 1) ∈ feasibleSet net :=
    ((isEEAlgorithmSeq_iff net x η).1 hseq |>.2 k).1
  have hBmin_pos : 0 < 3 * powMin net + net.circuitPower :=
    lowerPowerBound_pos hnet hg hr hc
  have hBmin_le : 3 * powMin net + net.circuitPower ≤ net.totalPower xStar.1 :=
    totalPower_ge_lowerBound hnet hg hxStar
  have hBk_pos : 0 < net.totalPower (x (k + 1)).1 :=
    totalPower_pos_of_mem_feasibleSet hnet hxk_mem
  have hBk_le : net.totalPower (x (k + 1)).1 ≤ net.pMax + net.circuitPower :=
    totalPower_le_upperBound hxk_mem
  have hBmax_pos : 0 < net.pMax + net.circuitPower := by linarith
  have hdiv_le :
      (3 * powMin net + net.circuitPower) / (net.pMax + net.circuitPower) ≤
        net.totalPower xStar.1 / net.totalPower (x (k + 1)).1 :=
    div_le_div₀ (le_of_lt hBmin_pos |>.trans hBmin_le) hBmin_le hBk_pos hBk_le
  have hfac_le :
      1 - net.totalPower xStar.1 / net.totalPower (x (k + 1)).1 ≤ eeContractionFactor net := by
    rw [eeContractionFactor_def]; linarith
  have hgreat : IsGreatest
      ((fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2) ''
        feasibleSet net) ηStar :=
    ⟨⟨xStar, hxStar, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmaxEE hy⟩
  have herr_nn : 0 ≤ ηStar - η k :=
    sub_nonneg.mpr (hseq.le_of_isGreatest hnet ⟨xStar, hxStar⟩ hgreat k)
  have hstep := hseq.iter_sub_le_mul_one_sub_div hnet hxStar k
  exact hstep.trans (by
    rw [mul_comm (eeContractionFactor net) _]
    exact mul_le_mul_of_nonneg_left hfac_le herr_nn)

/-- **Global geometric linear convergence of Algorithm 1** (`crouzeix1985algorithm`,
`Writeup.tex:313`): $\eta^\star - \eta_k \le \rho^k \eta^\star$ for all $k \in \mathbb{N}$ with
contraction factor $0 \le \rho < 1$. -/
theorem linear_convergence_pow {J : ℕ} {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    (hg : net.HasPosGains) (hr : 0 < net.qosRadar) (hc : 0 < net.qosComm)
    {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ} (hseq : IsEEAlgorithmSeq net x η)
    {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hxStar : xStar ∈ feasibleSet net)
    (hmaxEE : IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2)
      (feasibleSet net) xStar) (k : ℕ) :
    net.energyEfficiency xStar.1 xStar.2 - η k ≤
      eeContractionFactor net ^ k * net.energyEfficiency xStar.1 xStar.2 := by
  have hρ_nn : 0 ≤ eeContractionFactor net :=
    (eeContractionFactor_bounds hnet hg hr hc ⟨xStar, hxStar⟩).1
  induction k with
  | zero =>
    rw [(isEEAlgorithmSeq_iff net x η).1 hseq |>.1, sub_zero, pow_zero, one_mul]
  | succ m ih =>
    calc net.energyEfficiency xStar.1 xStar.2 - η (m + 1)
        ≤ eeContractionFactor net * (net.energyEfficiency xStar.1 xStar.2 - η m) :=
          hseq.one_step_linear_rate hnet hg hr hc hxStar hmaxEE m
      _ ≤ eeContractionFactor net *
            (eeContractionFactor net ^ m * net.energyEfficiency xStar.1 xStar.2) :=
          mul_le_mul_of_nonneg_left ih hρ_nn
      _ = eeContractionFactor net ^ (m + 1) * net.energyEfficiency xStar.1 xStar.2 := by
          rw [pow_succ']; ring

/-- Quantitative optimality gap controlled by parametric residual:
$\eta^\star - \eta_k \le F(\eta_k) / (3 P_{\min} + \omega)$. -/
theorem opt_sub_le_dinkelbachMaxVal_div {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hxStar : xStar ∈ feasibleSet net)
    (hmaxEE : IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2)
      (feasibleSet net) xStar) (k : ℕ) :
    net.energyEfficiency xStar.1 xStar.2 - η k ≤
      dinkelbachMaxVal net (η k) / (3 * powMin net + net.circuitPower) := by
  set ηStar := net.energyEfficiency xStar.1 xStar.2
  have hBmin_pos : 0 < 3 * powMin net + net.circuitPower :=
    lowerPowerBound_pos hnet hg hr hc
  have hBstar_pos : 0 < net.totalPower xStar.1 :=
    totalPower_pos_of_mem_feasibleSet hnet hxStar
  have hBstar_ge : 3 * powMin net + net.circuitPower ≤ net.totalPower xStar.1 :=
    totalPower_ge_lowerBound hnet hg hxStar
  have hgreat : IsGreatest
      ((fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2) ''
        feasibleSet net) ηStar :=
    ⟨⟨xStar, hxStar, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmaxEE hy⟩
  have herr_nn : 0 ≤ ηStar - η k :=
    sub_nonneg.mpr (hseq.le_of_isGreatest hnet ⟨xStar, hxStar⟩ hgreat k)
  have hF_ge : dinkelbachMaxObj net (η k) xStar ≤ dinkelbachMaxVal net (η k) := by
    have hb := (isGreatest_dinkelbachMaxVal hnet hg hr hc ⟨xStar, hxStar⟩ (η k)).2
    exact hb ⟨xStar, hxStar, rfl⟩
  have hobj : dinkelbachMaxObj net (η k) xStar = (ηStar - η k) * net.totalPower xStar.1 := by
    rw [dinkelbachMaxObj_apply, show ηStar = net.aggregateUtility xStar.1 xStar.2 /
      net.totalPower xStar.1 by rw [show ηStar = net.energyEfficiency xStar.1 xStar.2 from rfl,
      energyEfficiency_def]]
    rw [sub_mul, div_mul_cancel₀ _ hBstar_pos.ne']
  have hprod : (ηStar - η k) * (3 * powMin net + net.circuitPower) ≤
      dinkelbachMaxVal net (η k) := by
    calc (ηStar - η k) * (3 * powMin net + net.circuitPower)
        ≤ (ηStar - η k) * net.totalPower xStar.1 :=
          mul_le_mul_of_nonneg_left hBstar_ge herr_nn
      _ = dinkelbachMaxObj net (η k) xStar := hobj.symm
      _ ≤ dinkelbachMaxVal net (η k) := hF_ge
  exact (le_div_iff₀ hBmin_pos).2 hprod

/-- **Finite `δ`-termination of Algorithm 1** (`Writeup.tex:282`): for every stopping tolerance
`δ > 0`, Algorithm 1 terminates in finitely many iterations with `dinkelbachMaxVal net (η K) ≤ δ`
and guaranteed optimality gap `ηStar - η K ≤ δ / (3 * powMin net + net.circuitPower)`. -/
theorem exists_delta_termination_with_gap {J : ℕ} {net : SemiISaCNetwork J}
    (hnet : net.IsPhysical) (hg : net.HasPosGains) (hr : 0 < net.qosRadar)
    (hc : 0 < net.qosComm) {x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {η : ℕ → ℝ}
    (hseq : IsEEAlgorithmSeq net x η) {xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hxStar : xStar ∈ feasibleSet net)
    (hmaxEE : IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ net.energyEfficiency y.1 y.2)
      (feasibleSet net) xStar)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, dinkelbachMaxVal net (η K) ≤ δ ∧
      net.energyEfficiency xStar.1 xStar.2 - η K ≤
        δ / (3 * powMin net + net.circuitPower) := by
  obtain ⟨ηStar, _, _, _, _, htend_val⟩ :=
    hseq.exists_isGreatest_and_tendsto hnet hg hr hc ⟨xStar, hxStar⟩
  have hBmin_pos : 0 < 3 * powMin net + net.circuitPower :=
    lowerPowerBound_pos hnet hg hr hc
  have hev : ∀ᶠ k in atTop, dinkelbachMaxVal net (η k) ≤ δ := by
    have hlt : ∀ᶠ k in atTop, dinkelbachMaxVal net (η k) < δ := htend_val (Iio_mem_nhds hδ)
    exact hlt.mono fun _ hk ↦ le_of_lt hk
  obtain ⟨K, hK⟩ := hev.exists_forall_of_atTop
  have hK_le : dinkelbachMaxVal net (η K) ≤ δ := hK K le_rfl
  exact ⟨K, hK_le, (hseq.opt_sub_le_dinkelbachMaxVal_div hnet hg hr hc hxStar hmaxEE K).trans
    (div_le_div_of_nonneg_right hK_le hBmin_pos.le)⟩

/-- Unconditional (`0`-binder) non-degenerate joint-hypothesis witness for Algorithm 1 on Section IV
`benchmarkNetwork`, instantiating `IsEEAlgorithmSeq`, global EE attainment, contraction bounds,
global convergence, and geometric linear convergence simultaneously. -/
theorem benchmarkNetwork_exists_isEEAlgorithmSeq_and_opt :
    ∃ (x : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (η : ℕ → ℝ)
      (xStar : (Fin 3 → ℝ) × (Fin 3 → ℝ)),
      x 0 = (benchP, benchTau) ∧
      IsEEAlgorithmSeq benchmarkNetwork x η ∧
      xStar ∈ feasibleSet benchmarkNetwork ∧
      IsMaxOn (fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ benchmarkNetwork.energyEfficiency y.1 y.2)
        (feasibleSet benchmarkNetwork) xStar ∧
      0 ≤ eeContractionFactor benchmarkNetwork ∧ eeContractionFactor benchmarkNetwork < 1 ∧
      Tendsto η atTop (𝓝 (benchmarkNetwork.energyEfficiency xStar.1 xStar.2)) ∧
      ∀ k : ℕ, benchmarkNetwork.energyEfficiency xStar.1 xStar.2 - η k ≤
        eeContractionFactor benchmarkNetwork ^ k *
          benchmarkNetwork.energyEfficiency xStar.1 xStar.2 := by
  have hphys := benchmarkNetwork_isPhysical.1
  have hg := benchmarkNetwork_isPhysical.2
  have hr : 0 < benchmarkNetwork.qosRadar := by dsimp [benchmarkNetwork]; norm_num
  have hc : 0 < benchmarkNetwork.qosComm := by dsimp [benchmarkNetwork]; norm_num
  have hne := benchmarkNetwork_feasibleSet_nonempty
  obtain ⟨x, η, hx0, hseq⟩ := exists_isEEAlgorithmSeq hphys hg hr hc hne (benchP, benchTau)
  obtain ⟨xStar, hxStar, hmaxEE⟩ := exists_isMaxOn_energyEfficiency hphys hg hr hc hne
  obtain ⟨hρ_nn, hρ_lt⟩ := eeContractionFactor_bounds hphys hg hr hc hne
  obtain ⟨ηStar, _, hgreat, _, htend, _⟩ :=
    hseq.exists_isGreatest_and_tendsto hphys hg hr hc hne
  have hEE_eq : ηStar = benchmarkNetwork.energyEfficiency xStar.1 xStar.2 := by
    have hgreat_opt : IsGreatest
        ((fun y : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ benchmarkNetwork.energyEfficiency y.1 y.2) ''
          feasibleSet benchmarkNetwork) (benchmarkNetwork.energyEfficiency xStar.1 xStar.2) :=
      ⟨⟨xStar, hxStar, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmaxEE hy⟩
    exact hgreat.unique hgreat_opt
  rw [hEE_eq] at htend
  exact ⟨x, η, xStar, hx0, hseq, hxStar, hmaxEE, hρ_nn, hρ_lt, htend,
    fun k ↦ hseq.linear_convergence_pow hphys hg hr hc hxStar hmaxEE k⟩

end IsEEAlgorithmSeq

end Algorithm1

end Papers.arxiv_2404_18187
