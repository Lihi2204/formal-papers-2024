module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Affar, Hugh Medal, "A Successive
   Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
   Decision-Dependent Probability Distributions", arXiv:2409.08385 (v1),
   https://arxiv.org/abs/2409.08385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.Potential
public import Papers.arxiv_2409_08385.Algorithm
public import TauCeti.Combinatorics.Network.MinimumCut.Basic
public import TauCeti.Combinatorics.Network.ShortestAugmentation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Maximum Flow Interdiction, Penalized Recourse, and Contest Laws (`arXiv:2409.08385`)

Formalization of the general network-flow recourse theory of Section 8.1 and the contest-probability
and worked-example calculations of Sections 1.1 and 7 of Samuel Affar and Hugh Medal,
*A Successive Refinement Algorithm for Tri-Level Stochastic Defender-Attacker Problems with
Decision-Dependent Probability Distributions* (`arXiv:2409.08385v1`), built on `TauCeti`'s canonical
directed-network flow carriers (`TauCeti.Assignment`, `TauCeti.Flow`, `TauCeti.arrowSum`,
`TauCeti.TerminalCut.pairMinimumValue`) and `PaperLib`'s discrete Stokes coboundary identity
(`TauCeti.assignmentCost_potentialDiff`):

- **Stochastic maximum-flow recourse (`maxFlowRecourse`)**: ordinary `s`–`t` flows on `Q` with arc
  capacities `cap e * ξ ⟨v, w, e⟩`, proved equal to the minimum `s`–`t` cut capacity
  (`maxFlowRecourse_eq_minCut`) and hence concave on `{ξ | ∀ a, 0 ≤ ξ a}`
  (`concaveOn_maxFlowRecourse`).
- **Cormican–Morton–Wood penalized maximum-flow recourse (`penalizedMaxFlowRecourse`)**: convex on
  `Set.univ` (`convexOn_penalizedMaxFlowRecourse`) and equal to `maxFlowRecourse` at every binary
  availability vector `ξ ∈ {0, 1}^A` (`penalizedMaxFlowRecourse_eq_maxFlowRecourse_of_binary`).
- **Dualized penalized max-flow subproblem and tree formulations**: single-cell potential/cut dual
  feasibility (`MaxFlowDualFeasible`) and weak duality (`maxFlowDual_weak_duality`), tree-epigraph
  attacker minimization (`treeMaxFlowAttackerFeasible`,
  `treeMaxFlowAttackerFeasible.expectedMaxFlow_ge`) and defender maximization
  (`treeMaxFlowDefenderFeasible`, `MaxFlowStandardDualFeasible`,
  `maxFlowStandardDual_weak_duality`,
  `treeMaxFlowDefenderFeasible.partitionBound_maxFlow_le_treeEpiEval`,
  `treeMaxFlowDefenderFeasible.le_partitionBound_maxFlow`).
- **Contest success probability law**: contest survival law (`contestSuccessProb`,
  `contestStateProb`, `contestStateProb_nonneg`, `contestStateProb_sum_eq_one`,
  `contestSuccessProb_binary_cases`).

## Main declarations

- `Papers.arxiv_2409_08385.scaledCap`, `Papers.arxiv_2409_08385.maxFlowRecourse`,
  `Papers.arxiv_2409_08385.maxFlowRecourse_eq_minCut`,
  `Papers.arxiv_2409_08385.concaveOn_maxFlowRecourse`.
- `Papers.arxiv_2409_08385.penalizedMaxFlowRecourse`,
  `Papers.arxiv_2409_08385.convexOn_penalizedMaxFlowRecourse`,
  `Papers.arxiv_2409_08385.maxFlowRecourse_le_penalizedMaxFlowRecourse_of_binary`,
  `Papers.arxiv_2409_08385.penalizedMaxFlowRecourse_eq_maxFlowRecourse_of_binary`.
- `Papers.arxiv_2409_08385.MaxFlowDualFeasible`,
  `Papers.arxiv_2409_08385.maxFlowDual_weak_duality`,
  `Papers.arxiv_2409_08385.treeMaxFlowAttackerFeasible`,
  `Papers.arxiv_2409_08385.treeMaxFlowAttackerFeasible.expectedMaxFlow_ge`,
  `Papers.arxiv_2409_08385.treeMaxFlowDefenderFeasible`,
  `Papers.arxiv_2409_08385.MaxFlowStandardDualFeasible`,
  `Papers.arxiv_2409_08385.maxFlowStandardDual_weak_duality`,
  `Papers.arxiv_2409_08385.treeMaxFlowDefenderFeasible.partitionBound_maxFlow_le_treeEpiEval`,
  `Papers.arxiv_2409_08385.treeMaxFlowDefenderFeasible.le_partitionBound_maxFlow`.
- `Papers.arxiv_2409_08385.contestSuccessProb`,
  `Papers.arxiv_2409_08385.contestStateProb`,
  `Papers.arxiv_2409_08385.contestSuccessProb_mem_Icc`,
  `Papers.arxiv_2409_08385.contestStateProb_nonneg`,
  `Papers.arxiv_2409_08385.contestStateProb_sum_eq_one`,
  `Papers.arxiv_2409_08385.contestSuccessProb_binary_cases`.

## Source correspondence

- `main.tex` (`arXiv:2409.08385v1`):
  - Section 7 (`\label{sec:example}`, `(23)` `\eqref{state-prob-fn}`): `contestSuccessProb`,
    `contestStateProb`, `contestStateProb_nonneg`, `contestStateProb_sum_eq_one`,
    `contestSuccessProb_binary_cases`.
  - Section 8.1:
    - `(24)` `\eqref{mod:max-flow-recourse}`: `scaledCap`, `maxFlowRecourse`,
      `maxFlowRecourse_eq_minCut`, `concaveOn_maxFlowRecourse`.
    - `(26)`–`(27)` `\eqref{mod:pen-based-max-flow-recourse}`,
      `\eqref{mod:mean-pen-based-max-flow-recourse}`: `penalizedMaxFlowRecourse`,
      `convexOn_penalizedMaxFlowRecourse`,
      `maxFlowRecourse_le_penalizedMaxFlowRecourse_of_binary`,
      `penalizedMaxFlowRecourse_eq_maxFlowRecourse_of_binary`.
    - `(28)`–`(29)` `\eqref{mod:max-prob-epi}`, `\eqref{mod:epi-defender-benders-example}`:
      `MaxFlowDualFeasible`, `maxFlowDual_weak_duality`, `treeMaxFlowAttackerFeasible`,
      `treeMaxFlowAttackerFeasible.expectedMaxFlow_ge`, `treeMaxFlowDefenderFeasible`,
      `MaxFlowStandardDualFeasible`, `maxFlowStandardDual_weak_duality`,
      `treeMaxFlowDefenderFeasible.partitionBound_maxFlow_le_treeEpiEval`,
      `treeMaxFlowDefenderFeasible.le_partitionBound_maxFlow`.

## Formalization Notes

See `README.md#formalization-notes`, `Papers.arxiv_2409_08385.SeriesNetwork`, and
`Papers.arxiv_2409_08385.SeriesGame` for Section 8.1 equations `(24b)`, `(26b)`, `(27b)`, and
`(28)`–`(29)`.
-/

@[expose] public section

namespace Papers.arxiv_2409_08385

open scoped BigOperators
open TauCeti Optimization

/-! ### 1. Maximum-flow recourse and Cormican–Morton–Wood penalized convex surrogate -/

section MaxFlowRecourse

/-- Scaled arc capacity assignment `e ↦ cap e * ξ ⟨v, w, e⟩` on arrow family `Q`. -/
def scaledCap {V : Type*} {Q : V → V → Type*}
    (cap : Assignment Q ℝ) (ξ : (Σ v w, Q v w) → ℝ) : Assignment Q ℝ :=
  fun v w e ↦ cap e * ξ ⟨v, w, e⟩

lemma scaledCap_def {V : Type*} {Q : V → V → Type*}
    (cap : Assignment Q ℝ) (ξ : (Σ v w, Q v w) → ℝ) :
    scaledCap cap ξ = fun v w e ↦ cap e * ξ ⟨v, w, e⟩ := rfl

@[simp, grind =] lemma scaledCap_apply {V : Type*} {Q : V → V → Type*}
    (cap : Assignment Q ℝ) (ξ : (Σ v w, Q v w) → ℝ)
    {v w : V} (e : Q v w) : scaledCap cap ξ e = cap e * ξ ⟨v, w, e⟩ := rfl

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ v w, Fintype (Q v w)]

/-- Maximum `s`–`t` flow value on arrow family `Q` with nominal capacities `cap` under capacity
multiplier vector `ξ : (Σ v w, Q v w) → ℝ`. -/
noncomputable def maxFlowRecourse (cap : Assignment Q ℝ) (s t : V)
    (ξ : (Σ v w, Q v w) → ℝ) : ℝ :=
  sSup ((fun f : Flow (scaledCap cap ξ) s t ↦ f.toBoundedFlow.val) '' Set.univ)

lemma maxFlowRecourse_def (cap : Assignment Q ℝ) (s t : V) (ξ : (Σ v w, Q v w) → ℝ) :
    maxFlowRecourse cap s t ξ =
      sSup ((fun f : Flow (scaledCap cap ξ) s t ↦ f.toBoundedFlow.val) '' Set.univ) := rfl

@[simp, grind =] lemma maxFlowRecourse_apply (cap : Assignment Q ℝ) (s t : V)
    (ξ : (Σ v w, Q v w) → ℝ) :
    maxFlowRecourse cap s t ξ =
      sSup ((fun f : Flow (scaledCap cap ξ) s t ↦ f.toBoundedFlow.val) '' Set.univ) := rfl

/-- For `s ≠ t`, nonnegative nominal capacities `cap`, and nonnegative multipliers `ξ ≥ 0`,
`maxFlowRecourse cap s t ξ` equals the minimum `s`–`t` cut capacity
`TerminalCut.pairMinimumValue (fun S ↦ arrowSum (scaledCap cap ξ) S Sᶜ) s t`. -/
theorem maxFlowRecourse_eq_minCut [DecidableEq V] {cap : Assignment Q ℝ}
    (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t) {ξ : (Σ v w, Q v w) → ℝ} (hξ : ∀ a, 0 ≤ ξ a) :
    maxFlowRecourse cap s t ξ =
      TerminalCut.pairMinimumValue (fun S ↦ arrowSum (scaledCap cap ξ) S Sᶜ) s t := by
  have hsc : 0 ≤ scaledCap cap ξ := fun v w e ↦ mul_nonneg (hcap v w e) (hξ ⟨v, w, e⟩)
  obtain ⟨f, S, hsS, htS, hval⟩ := Flow.exists_val_eq_arrowSum (cap := scaledCap cap ξ) hst hsc
  have hmax : Flow.IsMaximum f := by
    rw [Flow.isMaximum_iff]
    intro g
    calc
      g.toBoundedFlow.val ≤ arrowSum (scaledCap cap ξ) S Sᶜ := g.val_le_arrowSum hsS htS
      _ = f.toBoundedFlow.val := hval.symm
  have hgreat :
      IsGreatest ((fun g : Flow (scaledCap cap ξ) s t ↦ g.toBoundedFlow.val) '' Set.univ)
        f.toBoundedFlow.val :=
    ⟨⟨f, Set.mem_univ f, rfl⟩, by rintro _ ⟨g, _, rfl⟩; exact Flow.isMaximum_iff.mp hmax g⟩
  rw [maxFlowRecourse_apply, hgreat.csSup_eq, hval]
  have hmin : TerminalCut.IsMinimum (fun T ↦ arrowSum (scaledCap cap ξ) T Tᶜ) {s} {t} S := by
    rw [TerminalCut.isMinimum_singleton_iff]
    refine ⟨hsS, htS, fun T hsT htT ↦ ?_⟩
    rw [← hval]
    exact f.val_le_arrowSum hsT htT
  exact hmin.pairMinimumValue_eq.symm

/-- **Concavity of maximum-flow recourse**: because `maxFlowRecourse cap s t ξ` is the minimum of
linear `s`–`t` cut capacities, `maxFlowRecourse` is concave on `{ξ | ∀ a, 0 ≤ ξ a}`. -/
theorem concaveOn_maxFlowRecourse {cap : Assignment Q ℝ} (hcap : 0 ≤ cap)
    {s t : V} (hst : s ≠ t) :
    ConcaveOn ℝ {ξ : (Σ v w, Q v w) → ℝ | ∀ a, 0 ≤ ξ a} (maxFlowRecourse cap s t) := by
  classical
  have hConv : Convex ℝ {ξ : (Σ v w, Q v w) → ℝ | ∀ a, 0 ≤ ξ a} := by
    intro ξ₁ h₁ ξ₂ h₂ a b ha hb _ a0
    exact add_nonneg (mul_nonneg ha (h₁ a0)) (mul_nonneg hb (h₂ a0))
  refine ⟨hConv, fun ξ₁ h₁ ξ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hcomb : ∀ a0, 0 ≤ (a • ξ₁ + b • ξ₂) a0 := hConv h₁ h₂ ha hb hab
  rw [maxFlowRecourse_eq_minCut hcap hst h₁, maxFlowRecourse_eq_minCut hcap hst h₂,
    maxFlowRecourse_eq_minCut hcap hst hcomb]
  let fcomb : Finset V → ℝ := fun S ↦ arrowSum (scaledCap cap (a • ξ₁ + b • ξ₂)) S Sᶜ
  obtain ⟨S, hS⟩ := TerminalCut.exists_minimum fcomb (Finset.disjoint_singleton.mpr hst)
  have hS_eq : TerminalCut.pairMinimumValue fcomb s t = fcomb S := hS.pairMinimumValue_eq
  change a • TerminalCut.pairMinimumValue (fun T ↦ arrowSum (scaledCap cap ξ₁) T Tᶜ) s t +
      b • TerminalCut.pairMinimumValue (fun T ↦ arrowSum (scaledCap cap ξ₂) T Tᶜ) s t ≤
      TerminalCut.pairMinimumValue fcomb s t
  rw [hS_eq]
  have hcut_eq : fcomb S =
      a * arrowSum (scaledCap cap ξ₁) S Sᶜ + b * arrowSum (scaledCap cap ξ₂) S Sᶜ := by
    simp only [fcomb, arrowSum_def, scaledCap_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    congr 1 <;>
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have h1 : TerminalCut.pairMinimumValue (fun T ↦ arrowSum (scaledCap cap ξ₁) T Tᶜ) s t ≤
      arrowSum (scaledCap cap ξ₁) S Sᶜ :=
    TerminalCut.pairMinimumValue_le _ (TerminalCut.isAdmissible_singleton.mp hS.admissible).1
      (TerminalCut.isAdmissible_singleton.mp hS.admissible).2
  have h2 : TerminalCut.pairMinimumValue (fun T ↦ arrowSum (scaledCap cap ξ₂) T Tᶜ) s t ≤
      arrowSum (scaledCap cap ξ₂) S Sᶜ :=
    TerminalCut.pairMinimumValue_le _ (TerminalCut.isAdmissible_singleton.mp hS.admissible).1
      (TerminalCut.isAdmissible_singleton.mp hS.admissible).2
  have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  simpa [smul_eq_mul] using hmul.trans_eq hcut_eq.symm

/-- Cormican–Morton–Wood penalized maximum-flow recourse
`sup_{f : Flow cap s t} (f.toBoundedFlow.val - ∑ v w e, (1 - ξ ⟨v, w, e⟩) * f.toFun e)`. -/
noncomputable def penalizedMaxFlowRecourse (cap : Assignment Q ℝ) (s t : V)
    (ξ : (Σ v w, Q v w) → ℝ) : ℝ :=
  sSup ((fun f : Flow cap s t ↦
    f.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e) ''
      Set.univ)

lemma penalizedMaxFlowRecourse_def (cap : Assignment Q ℝ) (s t : V) (ξ : (Σ v w, Q v w) → ℝ) :
    penalizedMaxFlowRecourse cap s t ξ = sSup ((fun f : Flow cap s t ↦
      f.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e) ''
        Set.univ) := rfl

@[simp, grind =] lemma penalizedMaxFlowRecourse_apply (cap : Assignment Q ℝ) (s t : V)
    (ξ : (Σ v w, Q v w) → ℝ) :
    penalizedMaxFlowRecourse cap s t ξ = sSup ((fun f : Flow cap s t ↦
      f.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e) ''
        Set.univ) := rfl

/-- Boundedness above of the penalized max-flow objective on `Flow cap s t` whenever `s ≠ t`. -/
theorem penalizedMaxFlowObj_bddAbove {cap : Assignment Q ℝ}
    {s t : V} (hst : s ≠ t) (ξ : (Σ v w, Q v w) → ℝ) :
    BddAbove ((fun f : Flow cap s t ↦
      f.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e) ''
        Set.univ) := by
  classical
  let B : ℝ := arrowSum cap {s} {s}ᶜ +
    ∑ v : V, ∑ w : V, ∑ e : Q v w, |1 - ξ ⟨v, w, e⟩| * cap e
  refine ⟨B, ?_⟩
  rintro _ ⟨f, _, rfl⟩
  have hval : f.toBoundedFlow.val ≤ arrowSum cap {s} {s}ᶜ :=
    f.val_le_arrowSum (Finset.mem_singleton_self s) (Finset.mem_singleton.not.mpr hst.symm)
  have hsum : -(∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e) ≤
      ∑ v : V, ∑ w : V, ∑ e : Q v w, |1 - ξ ⟨v, w, e⟩| * cap e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have h0 : 0 ≤ f.toFun e := f.nonneg e
    have hle : f.toFun e ≤ cap e := f.toBoundedFlow.mem_Icc.2 v w e
    calc
      -((1 - ξ ⟨v, w, e⟩) * f.toFun e) ≤ |(1 - ξ ⟨v, w, e⟩) * f.toFun e| := neg_le_abs _
      _ = |1 - ξ ⟨v, w, e⟩| * |f.toFun e| := abs_mul _ _
      _ = |1 - ξ ⟨v, w, e⟩| * f.toFun e := by rw [abs_of_nonneg h0]
      _ ≤ |1 - ξ ⟨v, w, e⟩| * cap e := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  linarith

/-- **Convexity of `penalizedMaxFlowRecourse`**: as a pointwise supremum of affine functions of `ξ`,
`penalizedMaxFlowRecourse cap s t` is convex on `Set.univ`. -/
theorem convexOn_penalizedMaxFlowRecourse {cap : Assignment Q ℝ} (hcap : 0 ≤ cap)
    {s t : V} (hst : s ≠ t) :
    ConvexOn ℝ Set.univ (penalizedMaxFlowRecourse cap s t) := by
  refine ⟨convex_univ, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
  have hNe : ((fun f : Flow cap s t ↦
      f.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w,
        (1 - (a • ξ₁ + b • ξ₂) ⟨v, w, e⟩) * f.toFun e) '' Set.univ).Nonempty :=
    ⟨_, Flow.zero hcap, Set.mem_univ _, rfl⟩
  refine csSup_le hNe ?_
  rintro _ ⟨f, _, rfl⟩
  have h1 : f.toBoundedFlow.val -
      ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ₁ ⟨v, w, e⟩) * f.toFun e ≤
      penalizedMaxFlowRecourse cap s t ξ₁ :=
    le_csSup (penalizedMaxFlowObj_bddAbove hst ξ₁) ⟨f, Set.mem_univ f, rfl⟩
  have h2 : f.toBoundedFlow.val -
      ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ₂ ⟨v, w, e⟩) * f.toFun e ≤
      penalizedMaxFlowRecourse cap s t ξ₂ :=
    le_csSup (penalizedMaxFlowObj_bddAbove hst ξ₂) ⟨f, Set.mem_univ f, rfl⟩
  have hcoeff : ∀ (v w : V) (e : Q v w),
      (1 - (a • ξ₁ + b • ξ₂) ⟨v, w, e⟩) * f.toFun e =
        a * ((1 - ξ₁ ⟨v, w, e⟩) * f.toFun e) + b * ((1 - ξ₂ ⟨v, w, e⟩) * f.toFun e) := by
    intro v w e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      (1 - (a * ξ₁ ⟨v, w, e⟩ + b * ξ₂ ⟨v, w, e⟩)) * f.toFun e
        = ((a + b) - (a * ξ₁ ⟨v, w, e⟩ + b * ξ₂ ⟨v, w, e⟩)) * f.toFun e := by rw [hab]
      _ = a * ((1 - ξ₁ ⟨v, w, e⟩) * f.toFun e) + b * ((1 - ξ₂ ⟨v, w, e⟩) * f.toFun e) := by ring
  have hsum_split :
      (∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - (a • ξ₁ + b • ξ₂) ⟨v, w, e⟩) * f.toFun e) =
        a * (∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ₁ ⟨v, w, e⟩) * f.toFun e) +
          b * (∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ₂ ⟨v, w, e⟩) * f.toFun e) := by
    have hcongr :
        (∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - (a • ξ₁ + b • ξ₂) ⟨v, w, e⟩) * f.toFun e) =
          ∑ v : V, ∑ w : V, ∑ e : Q v w,
            (a * ((1 - ξ₁ ⟨v, w, e⟩) * f.toFun e) +
              b * ((1 - ξ₂ ⟨v, w, e⟩) * f.toFun e)) :=
      Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦
        Finset.sum_congr rfl fun e _ ↦ hcoeff v w e
    rw [hcongr]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hval_split : f.toBoundedFlow.val = a * f.toBoundedFlow.val + b * f.toBoundedFlow.val := by
    calc
      f.toBoundedFlow.val = (a + b) * f.toBoundedFlow.val := by rw [hab, one_mul]
      _ = a * f.toBoundedFlow.val + b * f.toBoundedFlow.val := by ring
  have hlin : f.toBoundedFlow.val -
        ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - (a • ξ₁ + b • ξ₂) ⟨v, w, e⟩) * f.toFun e =
      a * (f.toBoundedFlow.val -
          ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ₁ ⟨v, w, e⟩) * f.toFun e) +
        b * (f.toBoundedFlow.val -
          ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ₂ ⟨v, w, e⟩) * f.toFun e) := by
    rw [hsum_split]
    nth_rw 1 [hval_split]
    ring
  have hmul := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  simpa [smul_eq_mul] using hlin.le.trans hmul

/-- On binary availability vectors `ξ ∈ {0, 1}^A`, `maxFlowRecourse ≤ penalizedMaxFlowRecourse`
because every `scaledCap cap ξ`-feasible flow vanishes on failed arcs (`ξ = 0`) and incurs zero
penalty on available arcs (`ξ = 1`). -/
theorem maxFlowRecourse_le_penalizedMaxFlowRecourse_of_binary
    {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t)
    {ξ : (Σ v w, Q v w) → ℝ} (hbin : ∀ a, ξ a = 0 ∨ ξ a = 1) :
    maxFlowRecourse cap s t ξ ≤ penalizedMaxFlowRecourse cap s t ξ := by
  have hξ0 : ∀ a, 0 ≤ ξ a := fun a ↦ by rcases hbin a with h | h <;> linarith
  have hξ1 : ∀ a, ξ a ≤ 1 := fun a ↦ by rcases hbin a with h | h <;> linarith
  have hsc : 0 ≤ scaledCap cap ξ := fun v w e ↦ mul_nonneg (hcap v w e) (hξ0 ⟨v, w, e⟩)
  have hNe : ((fun f : Flow (scaledCap cap ξ) s t ↦ f.toBoundedFlow.val) '' Set.univ).Nonempty :=
    ⟨_, Flow.zero hsc, Set.mem_univ _, rfl⟩
  refine csSup_le hNe ?_
  rintro _ ⟨f, _, rfl⟩
  have hle_cap : f.toFun ≤ cap := fun v w e ↦ by
    have hf := f.toBoundedFlow.mem_Icc.2 v w e
    rw [scaledCap_apply] at hf
    exact hf.trans (mul_le_of_le_one_right (hcap v w e) (hξ1 ⟨v, w, e⟩))
  let f' : Flow cap s t :=
    ⟨⟨f.toFun, ⟨fun v w e ↦ f.nonneg e, hle_cap⟩, f.conserve⟩, f.excessAt_sink_nonneg⟩
  have hzero_pen : ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f'.toFun e = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun w _ ↦
      Finset.sum_eq_zero fun e _ ↦ ?_
    rcases hbin ⟨v, w, e⟩ with h0 | h1
    · have hf0 : f.toFun e = 0 := by
        have hf := f.toBoundedFlow.mem_Icc.2 v w e
        rw [scaledCap_apply, h0, mul_zero] at hf
        exact le_antisymm hf (f.nonneg e)
      change (1 - ξ ⟨v, w, e⟩) * f.toFun e = 0
      rw [hf0, mul_zero]
    · rw [h1, sub_self, zero_mul]
  have hval_eq : f.toBoundedFlow.val = f'.toBoundedFlow.val := by
    simp only [BoundedFlow.val_def]
    rfl
  have heq : f.toBoundedFlow.val =
      f'.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f'.toFun e := by
    rw [hzero_pen, sub_zero, hval_eq]
  change f.toBoundedFlow.val ≤ penalizedMaxFlowRecourse cap s t ξ
  rw [heq]
  exact le_csSup (penalizedMaxFlowObj_bddAbove hst ξ) ⟨f', Set.mem_univ f', rfl⟩

/-- **Exact equivalence on binary realizations `ξ ∈ {0, 1}^A`**:
`penalizedMaxFlowRecourse cap s t ξ = maxFlowRecourse cap s t ξ` whenever `ξ ∈ {0, 1}^A`. -/
theorem penalizedMaxFlowRecourse_eq_maxFlowRecourse_of_binary
    {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t)
    {ξ : (Σ v w, Q v w) → ℝ} (hbin : ∀ a, ξ a = 0 ∨ ξ a = 1) :
    penalizedMaxFlowRecourse cap s t ξ = maxFlowRecourse cap s t ξ := by
  classical
  refine le_antisymm ?_ (maxFlowRecourse_le_penalizedMaxFlowRecourse_of_binary hcap hst hbin)
  have hξ0 : ∀ a, 0 ≤ ξ a := fun a ↦ by rcases hbin a with h | h <;> linarith
  rw [maxFlowRecourse_eq_minCut hcap hst hξ0]
  obtain ⟨S, hS⟩ := TerminalCut.exists_minimum
    (fun T ↦ arrowSum (scaledCap cap ξ) T Tᶜ) (Finset.disjoint_singleton.mpr hst)
  have hS_eq : TerminalCut.pairMinimumValue (fun T ↦ arrowSum (scaledCap cap ξ) T Tᶜ) s t =
      arrowSum (scaledCap cap ξ) S Sᶜ := hS.pairMinimumValue_eq
  rw [hS_eq]
  obtain ⟨hsS, htS⟩ := TerminalCut.isAdmissible_singleton.mp hS.admissible
  have hNe : ((fun f : Flow cap s t ↦
      f.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e) ''
        Set.univ).Nonempty := ⟨_, Flow.zero hcap, Set.mem_univ _, rfl⟩
  refine csSup_le hNe ?_
  rintro _ ⟨f, _, rfl⟩
  have hval : f.toBoundedFlow.val = arrowSum f.toFun S Sᶜ - arrowSum f.toFun Sᶜ S :=
    f.val_eq_arrowSum_sub hsS htS
  have hback : 0 ≤ arrowSum f.toFun Sᶜ S := by
    rw [arrowSum_def]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun e _ ↦
      f.nonneg e
  have hcut : arrowSum f.toFun S Sᶜ ≤
      arrowSum (scaledCap cap ξ) S Sᶜ +
        ∑ v ∈ S, ∑ w ∈ Sᶜ, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e := by
    rw [arrowSum_def, arrowSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rcases hbin ⟨v, w, e⟩ with h0 | h1
    · rw [scaledCap_apply, h0, mul_zero, sub_zero, one_mul, zero_add]
    · rw [scaledCap_apply, h1, mul_one, sub_self, zero_mul, add_zero]
      exact f.toBoundedFlow.mem_Icc.2 v w e
  have hpen_sub :
      ∑ v ∈ S, ∑ w ∈ Sᶜ, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e ≤
        ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e := by
    have hnonneg : ∀ v w (e : Q v w), 0 ≤ (1 - ξ ⟨v, w, e⟩) * f.toFun e := fun v w e ↦ by
      rcases hbin ⟨v, w, e⟩ with h0 | h1
      · rw [h0, sub_zero, one_mul]; exact f.nonneg e
      · rw [h1, sub_self, zero_mul]
    calc
      ∑ v ∈ S, ∑ w ∈ Sᶜ, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e
        ≤ ∑ v ∈ S, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ)
            fun w _ _ ↦ Finset.sum_nonneg fun e _ ↦ hnonneg v w e
      _ ≤ ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξ ⟨v, w, e⟩) * f.toFun e :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun v _ _ ↦ Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun e _ ↦ hnonneg v w e
  linarith

/-! ### 2. Penalized max-flow dual and tree-epigraph formulations -/

/-- Dual feasibility for `penalizedMaxFlowRecourse` with node potentials `α : V → ℝ` (`α s = 0`,
`α t = 1`) and arc duals `β : Assignment Q ℝ` (`β ≥ 0`) at expected availability `ξbar`:
`0 ≤ α v - α w + β e + (1 - ξbar ⟨v, w, e⟩)` for every arc `e : Q v w`. -/
def MaxFlowDualFeasible (V : Type*) (Q : V → V → Type*) (s t : V)
    (ξbar : (Σ v w, Q v w) → ℝ) (α : V → ℝ) (β : Assignment Q ℝ) : Prop :=
  α s = 0 ∧ α t = 1 ∧ (∀ v w (e : Q v w), 0 ≤ β e) ∧
    ∀ v w (e : Q v w), 0 ≤ α v - α w + β e + (1 - ξbar ⟨v, w, e⟩)

lemma maxFlowDualFeasible_def (V : Type*) (Q : V → V → Type*) (s t : V)
    (ξbar : (Σ v w, Q v w) → ℝ) (α : V → ℝ) (β : Assignment Q ℝ) :
    MaxFlowDualFeasible V Q s t ξbar α β =
      (α s = 0 ∧ α t = 1 ∧ (∀ v w (e : Q v w), 0 ≤ β e) ∧
        ∀ v w (e : Q v w), 0 ≤ α v - α w + β e + (1 - ξbar ⟨v, w, e⟩)) := rfl

@[simp, grind =] lemma maxFlowDualFeasible_iff {V : Type*} {Q : V → V → Type*} {s t : V}
    {ξbar : (Σ v w, Q v w) → ℝ} {α : V → ℝ} {β : Assignment Q ℝ} :
    MaxFlowDualFeasible V Q s t ξbar α β ↔
      α s = 0 ∧ α t = 1 ∧ (∀ v w (e : Q v w), 0 ≤ β e) ∧
        ∀ v w (e : Q v w), 0 ≤ α v - α w + β e + (1 - ξbar ⟨v, w, e⟩) := .rfl

/-- **Weak LP duality for penalized max-flow**: for any dual feasible `(α, β)` at `ξbar`,
`penalizedMaxFlowRecourse cap s t ξbar ≤ ∑ v, ∑ w, ∑ e : Q v w, cap e * β e`. -/
theorem maxFlowDual_weak_duality {cap : Assignment Q ℝ} (hcap : 0 ≤ cap)
    {s t : V} {ξbar : (Σ v w, Q v w) → ℝ} {α : V → ℝ} {β : Assignment Q ℝ}
    (hDual : MaxFlowDualFeasible V Q s t ξbar α β) :
    penalizedMaxFlowRecourse cap s t ξbar ≤
      ∑ v : V, ∑ w : V, ∑ e : Q v w, cap e * β e := by
  classical
  have hNe : ((fun f : Flow cap s t ↦
      f.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξbar ⟨v, w, e⟩) * f.toFun e) ''
        Set.univ).Nonempty := ⟨_, Flow.zero hcap, Set.mem_univ _, rfl⟩
  refine csSup_le hNe ?_
  rintro _ ⟨f, _, rfl⟩
  have hstokes : assignmentCost (potentialDiff α) f.toFun = f.toBoundedFlow.val := by
    rw [assignmentCost_potentialDiff]
    have hterm : ∀ v : V, excessAt f.toFun v • α v = if v = t then f.toBoundedFlow.val else 0 :=
      fun v ↦ by
        by_cases hvt : v = t
        · subst hvt
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hDual.2.1, smul_eq_mul, mul_one,
            BoundedFlow.val_def]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvt]
          by_cases hvs : v = s
          · subst hvs
            rw [hDual.1, smul_eq_mul, mul_zero]
          · rw [f.conserve v hvs hvt, zero_smul]
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
    simp
  have hcost : assignmentCost (potentialDiff α) f.toFun =
      ∑ u : V, ∑ w : V, ∑ e : Q u w, (α w - α u) * f.toFun e := by
    simp only [assignmentCost_def, potentialDiff_apply, smul_eq_mul, mul_comm (f.toFun _)]
  have hsub_le : ∑ u : V, ∑ w : V, ∑ e : Q u w, (α w - α u) * f.toFun e -
      ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξbar ⟨v, w, e⟩) * f.toFun e ≤
      ∑ v : V, ∑ w : V, ∑ e : Q v w, cap e * β e := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hdual_e := hDual.2.2.2 u w e
    have hdiff : α w - α u - (1 - ξbar ⟨u, w, e⟩) ≤ β e := by linarith
    have h1 : ((α w - α u) - (1 - ξbar ⟨u, w, e⟩)) * f.toFun e ≤ β e * f.toFun e :=
      mul_le_mul_of_nonneg_right hdiff (f.nonneg e)
    have h2 : β e * f.toFun e ≤ cap e * β e := by
      rw [mul_comm (cap e) (β e)]
      exact mul_le_mul_of_nonneg_left (f.toBoundedFlow.mem_Icc.2 u w e) (hDual.2.2.1 u w e)
    linarith [h1, h2]
  have hrewrite :
      (f.toBoundedFlow.val - ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξbar ⟨v, w, e⟩) * f.toFun e) =
        ∑ u : V, ∑ w : V, ∑ e : Q u w, (α w - α u) * f.toFun e -
          ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξbar ⟨v, w, e⟩) * f.toFun e := by
    rw [← hcost, hstokes]
  change f.toBoundedFlow.val -
      ∑ v : V, ∑ w : V, ∑ e : Q v w, (1 - ξbar ⟨v, w, e⟩) * f.toFun e ≤
      ∑ v : V, ∑ w : V, ∑ e : Q v w, cap e * β e
  rw [hrewrite]
  exact hsub_le

/-- Tree-epigraph attacker minimization feasibility for stochastic max-flow interdiction on a
partition tree `T`: at each leaf `Δ`, `(α Δ, β Δ)` is dual-feasible for `penalizedMaxFlowRecourse`
at `cellMean (p att) Δ`, `∑ cap * β Δ ≤ leafVal Δ`, and
`PartTree.treeEpiEval (p att) leafVal T ≤ θ₀`. -/
def treeMaxFlowAttackerFeasible {Att : Type*}
    (cap : Assignment Q ℝ) (s t : V) (Vset : Set Att)
    (p : Att → ((Σ v w, Q v w) → ℝ) → ℝ)
    (T : PartTree ((Σ v w, Q v w) → ℝ))
    (att : Att) (θ₀ : ℝ)
    (leafVal : Finset ((Σ v w, Q v w) → ℝ) → ℝ)
    (α : Finset ((Σ v w, Q v w) → ℝ) → V → ℝ)
    (β : Finset ((Σ v w, Q v w) → ℝ) → Assignment Q ℝ) : Prop :=
  att ∈ Vset ∧
  (∀ Δ ∈ T.leavesList,
    MaxFlowDualFeasible V Q s t (cellMean (p att) Δ) (α Δ) (β Δ) ∧
      (∑ u : V, ∑ w : V, ∑ e : Q u w, cap e * β Δ e) ≤ leafVal Δ) ∧
  PartTree.treeEpiEval (p att) leafVal T ≤ θ₀

lemma treeMaxFlowAttackerFeasible_def {Att : Type*}
    (cap : Assignment Q ℝ) (s t : V) (Vset : Set Att)
    (p : Att → ((Σ v w, Q v w) → ℝ) → ℝ)
    (T : PartTree ((Σ v w, Q v w) → ℝ))
    (att : Att) (θ₀ : ℝ)
    (leafVal : Finset ((Σ v w, Q v w) → ℝ) → ℝ)
    (α : Finset ((Σ v w, Q v w) → ℝ) → V → ℝ)
    (β : Finset ((Σ v w, Q v w) → ℝ) → Assignment Q ℝ) :
    treeMaxFlowAttackerFeasible cap s t Vset p T att θ₀ leafVal α β =
      (att ∈ Vset ∧
      (∀ Δ ∈ T.leavesList,
        MaxFlowDualFeasible V Q s t (cellMean (p att) Δ) (α Δ) (β Δ) ∧
          (∑ u : V, ∑ w : V, ∑ e : Q u w, cap e * β Δ e) ≤ leafVal Δ) ∧
      PartTree.treeEpiEval (p att) leafVal T ≤ θ₀) := rfl

@[simp, grind =] lemma treeMaxFlowAttackerFeasible_iff {Att : Type*}
    {cap : Assignment Q ℝ} {s t : V} {Vset : Set Att}
    {p : Att → ((Σ v w, Q v w) → ℝ) → ℝ}
    {T : PartTree ((Σ v w, Q v w) → ℝ)}
    {att : Att} {θ₀ : ℝ}
    {leafVal : Finset ((Σ v w, Q v w) → ℝ) → ℝ}
    {α : Finset ((Σ v w, Q v w) → ℝ) → V → ℝ}
    {β : Finset ((Σ v w, Q v w) → ℝ) → Assignment Q ℝ} :
    treeMaxFlowAttackerFeasible cap s t Vset p T att θ₀ leafVal α β ↔
      att ∈ Vset ∧
      (∀ Δ ∈ T.leavesList,
        MaxFlowDualFeasible V Q s t (cellMean (p att) Δ) (α Δ) (β Δ) ∧
          (∑ u : V, ∑ w : V, ∑ e : Q u w, cap e * β Δ e) ≤ leafVal Δ) ∧
      PartTree.treeEpiEval (p att) leafVal T ≤ θ₀ := .rfl

/-- Every feasible point of `treeMaxFlowAttackerFeasible` upper-bounds the partition-aggregated
`penalizedMaxFlowRecourse` across `T`, which itself lower-bounds the expected `maxFlowRecourse` on
binary `Ξ`. -/
theorem treeMaxFlowAttackerFeasible.expectedMaxFlow_ge
    [DecidableEq ((Σ v w, Q v w) → ℝ)] {Att : Type*}
    {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t)
    {Ξ : Finset ((Σ v w, Q v w) → ℝ)} (hbin : ∀ ξ ∈ Ξ, ∀ a, ξ a = 0 ∨ ξ a = 1)
    {Vset : Set Att} {p : Att → ((Σ v w, Q v w) → ℝ) → ℝ}
    (hp : ∀ att ∈ Vset, IsFiniteProbDist Ξ (p att))
    {T : PartTree ((Σ v w, Q v w) → ℝ)} (hT : T.IsPartitionTree) (hRoot : T.rootCell = Ξ)
    {att : Att} {θ₀ : ℝ}
    {leafVal : Finset ((Σ v w, Q v w) → ℝ) → ℝ}
    {α : Finset ((Σ v w, Q v w) → ℝ) → V → ℝ}
    {β : Finset ((Σ v w, Q v w) → ℝ) → Assignment Q ℝ}
    (hFeas : treeMaxFlowAttackerFeasible cap s t Vset p T att θ₀ leafVal α β) :
    partitionBound (p att) (penalizedMaxFlowRecourse cap s t)
        ((T.toPartition hT).copy hRoot) ≤ θ₀ ∧
      partitionBound (p att) (penalizedMaxFlowRecourse cap s t)
        ((T.toPartition hT).copy hRoot) ≤
        finiteExpect Ξ (p att) (maxFlowRecourse cap s t) := by
  have hpA := hp att hFeas.1
  have hleaf : ∀ Δ ∈ T.leavesList,
      penalizedMaxFlowRecourse cap s t (cellMean (p att) Δ) ≤ leafVal Δ := fun Δ hΔ ↦
    (maxFlowDual_weak_duality hcap (hFeas.2.1 Δ hΔ).1).trans (hFeas.2.1 Δ hΔ).2
  have hmono := PartTree.treeEpiEval_mono hpA hT (hRoot ▸ le_rfl) hleaf
  rw [PartTree.treeEpiEval_eq_sum_leaves hpA
    (fun Δ ↦ penalizedMaxFlowRecourse cap s t (cellMean (p att) Δ)) T hT hRoot] at hmono
  have h1 : partitionBound (p att) (penalizedMaxFlowRecourse cap s t)
      ((T.toPartition hT).copy hRoot) ≤ θ₀ := by
    rw [partitionBound_apply, Finpartition.copy_parts]
    exact hmono.trans hFeas.2.2
  have h2 : partitionBound (p att) (penalizedMaxFlowRecourse cap s t)
      ((T.toPartition hT).copy hRoot) ≤
      finiteExpect Ξ (p att) (maxFlowRecourse cap s t) := by
    have hcongr : finiteExpect Ξ (p att) (penalizedMaxFlowRecourse cap s t) =
        finiteExpect Ξ (p att) (maxFlowRecourse cap s t) :=
      finiteExpect_congr fun ξ hξ ↦
        penalizedMaxFlowRecourse_eq_maxFlowRecourse_of_binary hcap hst (hbin ξ hξ)
    rw [← hcongr]
    exact partitionBound_le_finiteExpect (convexOn_penalizedMaxFlowRecourse hcap hst)
      (Set.subset_univ _) hpA _
  exact ⟨h1, h2⟩

/-- Standard dual feasibility `(α, β)` for `maxFlowRecourse cap s t ξ`: `α s = 0`, `α t = 1`,
`β ≥ 0`, and `α w - α v ≤ β e` on every directed arc `e : Q v w`. -/
def MaxFlowStandardDualFeasible (V : Type*) (Q : V → V → Type*) (s t : V)
    (α : V → ℝ) (β : Assignment Q ℝ) : Prop :=
  α s = 0 ∧ α t = 1 ∧ (∀ v w (e : Q v w), 0 ≤ β e) ∧
    ∀ v w (e : Q v w), 0 ≤ α v - α w + β e

lemma maxFlowStandardDualFeasible_def (V : Type*) (Q : V → V → Type*) (s t : V)
    (α : V → ℝ) (β : Assignment Q ℝ) :
    MaxFlowStandardDualFeasible V Q s t α β =
      (α s = 0 ∧ α t = 1 ∧ (∀ v w (e : Q v w), 0 ≤ β e) ∧
        ∀ v w (e : Q v w), 0 ≤ α v - α w + β e) := rfl

@[simp, grind =] lemma maxFlowStandardDualFeasible_iff {V : Type*} {Q : V → V → Type*} {s t : V}
    {α : V → ℝ} {β : Assignment Q ℝ} :
    MaxFlowStandardDualFeasible V Q s t α β ↔
      α s = 0 ∧ α t = 1 ∧ (∀ v w (e : Q v w), 0 ≤ β e) ∧
        ∀ v w (e : Q v w), 0 ≤ α v - α w + β e := .rfl

/-- Weak LP duality for standard `maxFlowRecourse`: if `(α, β)` satisfies
`MaxFlowStandardDualFeasible` and `scaledCap cap ξ ≥ 0`, then
`maxFlowRecourse cap s t ξ ≤ ∑ v, ∑ w, ∑ e, scaledCap cap ξ e * β e`. -/
theorem maxFlowStandardDual_weak_duality {cap : Assignment Q ℝ} {ξ : (Σ v w, Q v w) → ℝ}
    (hcapξ : 0 ≤ scaledCap cap ξ) {s t : V} {α : V → ℝ} {β : Assignment Q ℝ}
    (hDual : MaxFlowStandardDualFeasible V Q s t α β) :
    maxFlowRecourse cap s t ξ ≤ ∑ v : V, ∑ w : V, ∑ e : Q v w, scaledCap cap ξ e * β e := by
  classical
  rw [maxFlowRecourse_apply]
  have hNe :
      ((fun f : Flow (scaledCap cap ξ) s t ↦ f.toBoundedFlow.val) '' Set.univ).Nonempty :=
    ⟨_, Flow.zero hcapξ, Set.mem_univ _, rfl⟩
  refine csSup_le hNe ?_
  rintro _ ⟨f, _, rfl⟩
  have hstokes : assignmentCost (potentialDiff α) f.toFun = f.toBoundedFlow.val := by
    rw [assignmentCost_potentialDiff]
    have hterm : ∀ v : V, excessAt f.toFun v • α v = if v = t then f.toBoundedFlow.val else 0 :=
      fun v ↦ by
        by_cases hvt : v = t
        · subst hvt
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hDual.2.1, smul_eq_mul, mul_one,
            BoundedFlow.val_def]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvt]
          by_cases hvs : v = s
          · subst hvs
            rw [hDual.1, smul_eq_mul, mul_zero]
          · rw [f.conserve v hvs hvt, zero_smul]
    rw [Finset.sum_congr rfl fun v _ ↦ hterm v]
    simp
  have hcost : assignmentCost (potentialDiff α) f.toFun =
      ∑ u : V, ∑ w : V, ∑ e : Q u w, (α w - α u) * f.toFun e := by
    simp only [assignmentCost_def, potentialDiff_apply, smul_eq_mul, mul_comm (f.toFun _)]
  dsimp only
  rw [← hstokes, hcost]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun e _ ↦ ?_
  have h1 : (α w - α u) * f.toFun e ≤ β e * f.toFun e :=
    mul_le_mul_of_nonneg_right (by linarith [hDual.2.2.2 u w e]) (f.nonneg e)
  have h2 : β e * f.toFun e ≤ scaledCap cap ξ e * β e := by
    rw [mul_comm (scaledCap cap ξ e) (β e)]
    exact mul_le_mul_of_nonneg_left (f.toBoundedFlow.mem_Icc.2 u w e) (hDual.2.2.1 u w e)
  exact h1.trans h2

/-- Defender maximization tree-epigraph feasibility for stochastic max-flow hardening: for finite
attacker plan family `Vfin`, each leaf cut `(αhat Δ att, βhat Δ att)` is standard max-flow dual
feasible and `θ₀` is upper-bounded for each `att ∈ Vfin` by the recursive tree evaluation of
scaled cut capacities `∑ u, ∑ w, ∑ e, scaledCap cap (cellMean (p x att) Δ) e * βhat Δ att e`. -/
def treeMaxFlowDefenderFeasible {Def Att : Type*}
    (cap : Assignment Q ℝ) (s t : V) (Xset : Set Def)
    (p : Def → Att → ((Σ v w, Q v w) → ℝ) → ℝ)
    (T : PartTree ((Σ v w, Q v w) → ℝ)) (Vfin : Finset Att)
    (αhat : Finset ((Σ v w, Q v w) → ℝ) → Att → V → ℝ)
    (βhat : Finset ((Σ v w, Q v w) → ℝ) → Att → Assignment Q ℝ)
    (x : Def) (θ₀ : ℝ) : Prop :=
  x ∈ Xset ∧
  (∀ att ∈ Vfin, ∀ Δ ∈ T.leavesList,
    MaxFlowStandardDualFeasible V Q s t (αhat Δ att) (βhat Δ att)) ∧
  ∀ att ∈ Vfin,
    θ₀ ≤ PartTree.treeEpiEval (p x att)
      (fun Δ ↦ ∑ u : V, ∑ w : V, ∑ e : Q u w,
        scaledCap cap (cellMean (p x att) Δ) e * βhat Δ att e) T

lemma treeMaxFlowDefenderFeasible_def {Def Att : Type*}
    (cap : Assignment Q ℝ) (s t : V) (Xset : Set Def)
    (p : Def → Att → ((Σ v w, Q v w) → ℝ) → ℝ)
    (T : PartTree ((Σ v w, Q v w) → ℝ)) (Vfin : Finset Att)
    (αhat : Finset ((Σ v w, Q v w) → ℝ) → Att → V → ℝ)
    (βhat : Finset ((Σ v w, Q v w) → ℝ) → Att → Assignment Q ℝ)
    (x : Def) (θ₀ : ℝ) :
    treeMaxFlowDefenderFeasible cap s t Xset p T Vfin αhat βhat x θ₀ =
      (x ∈ Xset ∧
        (∀ att ∈ Vfin, ∀ Δ ∈ T.leavesList,
          MaxFlowStandardDualFeasible V Q s t (αhat Δ att) (βhat Δ att)) ∧
        ∀ att ∈ Vfin,
          θ₀ ≤ PartTree.treeEpiEval (p x att)
            (fun Δ ↦ ∑ u : V, ∑ w : V, ∑ e : Q u w,
              scaledCap cap (cellMean (p x att) Δ) e * βhat Δ att e) T) := rfl

@[simp, grind =] lemma treeMaxFlowDefenderFeasible_iff {Def Att : Type*}
    {cap : Assignment Q ℝ} {s t : V} {Xset : Set Def}
    {p : Def → Att → ((Σ v w, Q v w) → ℝ) → ℝ}
    {T : PartTree ((Σ v w, Q v w) → ℝ)} {Vfin : Finset Att}
    {αhat : Finset ((Σ v w, Q v w) → ℝ) → Att → V → ℝ}
    {βhat : Finset ((Σ v w, Q v w) → ℝ) → Att → Assignment Q ℝ}
    {x : Def} {θ₀ : ℝ} :
    treeMaxFlowDefenderFeasible cap s t Xset p T Vfin αhat βhat x θ₀ ↔
      x ∈ Xset ∧
      (∀ att ∈ Vfin, ∀ Δ ∈ T.leavesList,
        MaxFlowStandardDualFeasible V Q s t (αhat Δ att) (βhat Δ att)) ∧
      ∀ att ∈ Vfin,
        θ₀ ≤ PartTree.treeEpiEval (p x att)
          (fun Δ ↦ ∑ u : V, ∑ w : V, ∑ e : Q u w,
            scaledCap cap (cellMean (p x att) Δ) e * βhat Δ att e) T := .rfl

/-- **Master upper-relaxation validity for max-flow Benders tree**: for any feasible point
`(x, θ₀)` of `treeMaxFlowDefenderFeasible`, weak duality on every leaf `(αhat Δ att, βhat Δ att)`
ensures that the concave partition bound `partitionBound (p x att) (maxFlowRecourse cap s t)` is
at most the tree-epigraph cut evaluation `treeEpiEval`. -/
theorem treeMaxFlowDefenderFeasible.partitionBound_maxFlow_le_treeEpiEval
    [DecidableEq ((Σ v w, Q v w) → ℝ)] {Def Att : Type*}
    {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) {s t : V}
    {Ξ : Finset ((Σ v w, Q v w) → ℝ)} (hΞ : ∀ ξ ∈ Ξ, ∀ a, 0 ≤ ξ a)
    {Xset : Set Def} {p : Def → Att → ((Σ v w, Q v w) → ℝ) → ℝ}
    {T : PartTree ((Σ v w, Q v w) → ℝ)} (hT : T.IsPartitionTree) (hRoot : T.rootCell = Ξ)
    {Vfin : Finset Att} (hp : ∀ x ∈ Xset, ∀ att ∈ Vfin, IsFiniteProbDist Ξ (p x att))
    {αhat : Finset ((Σ v w, Q v w) → ℝ) → Att → V → ℝ}
    {βhat : Finset ((Σ v w, Q v w) → ℝ) → Att → Assignment Q ℝ}
    {x : Def} {θ₀ : ℝ}
    (hFeas : treeMaxFlowDefenderFeasible cap s t Xset p T Vfin αhat βhat x θ₀) :
    ∀ att ∈ Vfin,
      partitionBound (p x att) (maxFlowRecourse cap s t) ((T.toPartition hT).copy hRoot) ≤
        PartTree.treeEpiEval (p x att)
          (fun Δ ↦ ∑ u : V, ∑ w : V, ∑ e : Q u w,
            scaledCap cap (cellMean (p x att) Δ) e * βhat Δ att e) T := by
  intro att hatt
  have hpXA := hp x hFeas.1 att hatt
  have hleaf : ∀ Δ ∈ T.leavesList,
      maxFlowRecourse cap s t (cellMean (p x att) Δ) ≤
        ∑ u : V, ∑ w : V, ∑ e : Q u w,
          scaledCap cap (cellMean (p x att) Δ) e * βhat Δ att e := by
    intro Δ hΔ
    have hΔsub : Δ ⊆ Ξ :=
      hRoot ▸ PartTree.subset_rootCell_of_mem_leavesList hT hΔ
    have hmean_nn : ∀ a, 0 ≤ cellMean (p x att) Δ a := by
      intro a
      rcases (cellProb_nonneg hpXA hΔsub).eq_or_lt with h0 | hpos
      · rw [cellMean_apply, ← h0, inv_zero, zero_smul, Pi.zero_apply]
      · rw [cellMean_apply, Pi.smul_apply, smul_eq_mul]
        refine mul_nonneg (inv_nonneg.mpr hpos.le) ?_
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun ξ hξ ↦ mul_nonneg (hpXA.nonneg (hΔsub hξ)) (hΞ ξ (hΔsub hξ) a)
    have hsc : 0 ≤ scaledCap cap (cellMean (p x att) Δ) := fun v w e ↦
      mul_nonneg (hcap v w e) (hmean_nn ⟨v, w, e⟩)
    exact maxFlowStandardDual_weak_duality hsc (hFeas.2.1 att hatt Δ hΔ)
  have hmono := PartTree.treeEpiEval_mono hpXA hT (hRoot ▸ le_rfl) hleaf
  rw [PartTree.treeEpiEval_eq_sum_leaves hpXA
    (fun Δ ↦ maxFlowRecourse cap s t (cellMean (p x att) Δ)) T hT hRoot] at hmono
  rw [partitionBound_apply, Finpartition.copy_parts]
  exact hmono

/-- When the cut multipliers `βhat Δ att` are optimal (tight) standard max-flow dual solutions at
each leaf mean `cellMean (p x att) Δ`, any `treeMaxFlowDefenderFeasible` point `(x, θ₀)` satisfies
`θ₀ ≤ partitionBound (p x att) (maxFlowRecourse cap s t) ((T.toPartition hT).copy hRoot)` for every
`att ∈ Vfin`, which upper-bounds `finiteExpect Ξ (p x att) (maxFlowRecourse cap s t)` by concavity
of `maxFlowRecourse`. -/
theorem treeMaxFlowDefenderFeasible.le_partitionBound_maxFlow
    [DecidableEq ((Σ v w, Q v w) → ℝ)] {Def Att : Type*}
    {cap : Assignment Q ℝ} (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t)
    {Ξ : Finset ((Σ v w, Q v w) → ℝ)} (hΞ : ∀ ξ ∈ Ξ, ∀ a, 0 ≤ ξ a)
    {Xset : Set Def} {p : Def → Att → ((Σ v w, Q v w) → ℝ) → ℝ}
    {T : PartTree ((Σ v w, Q v w) → ℝ)} (hT : T.IsPartitionTree) (hRoot : T.rootCell = Ξ)
    {Vfin : Finset Att} (hp : ∀ x ∈ Xset, ∀ att ∈ Vfin, IsFiniteProbDist Ξ (p x att))
    {αhat : Finset ((Σ v w, Q v w) → ℝ) → Att → V → ℝ}
    {βhat : Finset ((Σ v w, Q v w) → ℝ) → Att → Assignment Q ℝ}
    {x : Def} {θ₀ : ℝ}
    (hFeas : treeMaxFlowDefenderFeasible cap s t Xset p T Vfin αhat βhat x θ₀)
    (hTight : ∀ att ∈ Vfin, ∀ Δ ∈ T.leavesList,
      ∑ u : V, ∑ w : V, ∑ e : Q u w,
        scaledCap cap (cellMean (p x att) Δ) e * βhat Δ att e ≤
        maxFlowRecourse cap s t (cellMean (p x att) Δ)) :
    ∀ att ∈ Vfin,
      θ₀ ≤ partitionBound (p x att) (maxFlowRecourse cap s t)
          ((T.toPartition hT).copy hRoot) ∧
        finiteExpect Ξ (p x att) (maxFlowRecourse cap s t) ≤
          partitionBound (p x att) (maxFlowRecourse cap s t)
            ((T.toPartition hT).copy hRoot) := by
  intro att hatt
  have hpXA := hp x hFeas.1 att hatt
  have h1 : θ₀ ≤ partitionBound (p x att) (maxFlowRecourse cap s t)
      ((T.toPartition hT).copy hRoot) := by
    have hmono := PartTree.treeEpiEval_mono hpXA hT (hRoot ▸ le_rfl) (hTight att hatt)
    rw [PartTree.treeEpiEval_eq_sum_leaves hpXA
      (fun Δ ↦ maxFlowRecourse cap s t (cellMean (p x att) Δ)) T hT hRoot] at hmono
    rw [partitionBound_apply, Finpartition.copy_parts]
    exact (hFeas.2.2 att hatt).trans hmono
  have h2 : finiteExpect Ξ (p x att) (maxFlowRecourse cap s t) ≤
      partitionBound (p x att) (maxFlowRecourse cap s t)
        ((T.toPartition hT).copy hRoot) :=
    finiteExpect_le_partitionBound_of_concaveOn (concaveOn_maxFlowRecourse hcap hst)
      (fun ξ hξ a ↦ hΞ ξ hξ a) hpXA _
  exact ⟨h1, h2⟩

end MaxFlowRecourse

/-! ### 3. Contest success probabilities and numerical checks -/

section ContestAndExamples

/-- Contest success survival probability: `1` if `ℓ' = 0`, `0` if `ℓ = 0` and `ℓ' ≠ 0`, and
`ℓ / (ℓ + ℓ')` otherwise. -/
noncomputable def contestSuccessProb (ℓ ℓ' : ℝ) : ℝ :=
  if ℓ' = 0 then 1 else if ℓ = 0 then 0 else ℓ / (ℓ + ℓ')

lemma contestSuccessProb_def (ℓ ℓ' : ℝ) :
    contestSuccessProb ℓ ℓ' = if ℓ' = 0 then 1 else if ℓ = 0 then 0 else ℓ / (ℓ + ℓ') := rfl

@[simp, grind =] lemma contestSuccessProb_apply (ℓ ℓ' : ℝ) :
    contestSuccessProb ℓ ℓ' = if ℓ' = 0 then 1 else if ℓ = 0 then 0 else ℓ / (ℓ + ℓ') := rfl

/-- Binary component state probability for outcome `ω ∈ Fin 2` (`1` = available, `0` = failed)
under defense level `ℓ` and attack level `ℓ'`. -/
noncomputable def contestStateProb (ω : Fin 2) (ℓ ℓ' : ℝ) : ℝ :=
  if ω = 1 then contestSuccessProb ℓ ℓ' else 1 - contestSuccessProb ℓ ℓ'

lemma contestStateProb_def (ω : Fin 2) (ℓ ℓ' : ℝ) :
    contestStateProb ω ℓ ℓ' =
      if ω = 1 then contestSuccessProb ℓ ℓ' else 1 - contestSuccessProb ℓ ℓ' := rfl

@[simp, grind =] lemma contestStateProb_apply (ω : Fin 2) (ℓ ℓ' : ℝ) :
    contestStateProb ω ℓ ℓ' =
      if ω = 1 then contestSuccessProb ℓ ℓ' else 1 - contestSuccessProb ℓ ℓ' := rfl

/-- `contestSuccessProb ℓ ℓ'` lies in `[0, 1]` whenever `0 ≤ ℓ` and `0 ≤ ℓ'`. -/
theorem contestSuccessProb_mem_Icc {ℓ ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') :
    contestSuccessProb ℓ ℓ' ∈ Set.Icc 0 1 := by
  rw [contestSuccessProb_apply]
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < ℓ + ℓ' := by
      rcases hℓ'.eq_or_lt with h0 | hlt
      · exact absurd h0.symm h1
      · linarith
    exact ⟨div_nonneg hℓ hpos.le, (div_le_one hpos).mpr (by linarith)⟩

/-- `contestStateProb ω ℓ ℓ'` is nonnegative for all `ω : Fin 2` when `0 ≤ ℓ` and `0 ≤ ℓ'`. -/
theorem contestStateProb_nonneg {ℓ ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') (ω : Fin 2) :
    0 ≤ contestStateProb ω ℓ ℓ' := by
  have hmem := contestSuccessProb_mem_Icc hℓ hℓ'
  fin_cases ω
  · change 0 ≤ if (0 : Fin 2) = 1 then contestSuccessProb ℓ ℓ' else 1 - contestSuccessProb ℓ ℓ'
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]
    linarith [hmem.2]
  · change 0 ≤ if (1 : Fin 2) = 1 then contestSuccessProb ℓ ℓ' else 1 - contestSuccessProb ℓ ℓ'
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    exact hmem.1

/-- `contestStateProb` sums to `1` over `Fin 2`. -/
theorem contestStateProb_sum_eq_one (ℓ ℓ' : ℝ) :
    ∑ ω : Fin 2, contestStateProb ω ℓ ℓ' = 1 := by
  rw [Fin.sum_univ_two]
  simp [contestStateProb_apply]

/-- Evaluation of `contestSuccessProb` on all four binary `(0/1, 0/1)` defense/attack allocation
pairs (contested `1/2`, unattacked `1`, and undefended-attacked `0`). -/
theorem contestSuccessProb_binary_cases :
    contestSuccessProb 1 1 = (1 / 2 : ℝ) ∧
      contestSuccessProb 1 0 = 1 ∧
      contestSuccessProb 0 1 = 0 ∧
      contestSuccessProb 0 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [contestSuccessProb_apply]
  norm_num

end ContestAndExamples

end Papers.arxiv_2409_08385
