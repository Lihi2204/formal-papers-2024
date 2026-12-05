module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingjie Shao, Wei-Kun Chen, Cheng-Yang Yu,
   Ya-Feng Liu, Wing-Kin Ma, "One-Bit MIMO Detection: From Global Maximum-Likelihood Detector to
   Amplitude Retrieval Approach", arXiv:2407.11079 (v1), https://arxiv.org/abs/2407.11079.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_11079/README.md.
-/

public import Papers.arxiv_2407_11079.MLDetection
import Mathlib.Topology.Order.Compact

/-!
# Global Branch-and-Bound Algorithm with Delayed Cuts for One-Bit MIMO ML Detection

This module formalizes Section III-C and the active-constraint analysis of Section V of Mingjie
Shao, Wei-Kun Chen, Cheng-Yang Yu, Ya-Feng Liu, and Wing-Kin Ma, *"One-Bit MIMO Detection: From
Global Maximum-Likelihood Detector to Amplitude Retrieval Approach"* (`arXiv:2407.11079v1`), under
standard Lean axioms:

* **Branch subproblems and LP relaxations**: variable-fixed binary subproblems (`IsBranchFixed`,
  `IsBranchMILPOptimal`), box LP relaxations over $[-1, 1]^N$ (`IsBranchLPOptimal`), and LP
  attainment on every consistent antenna-covering node (`exists_isBranchLPOptimal`).
* **Global branch-and-bound correctness**: LP lower bounds, incumbent pruning, binary tight
  subproblem optimality, delayed cut progress, fractional-coordinate branching with strict decrease
  of `unfixedVars`, and the global worklist invariant `BranchWorklistInvariant`.
* **Quantized ZF initialization and active constraint ratio**: `quantizedZFSeed`,
  `activeConstraintRatio`, the $M = 2, N = 1$ discrepancy check on the LP objective summation
  index, and a non-degenerate $M = 2, N = 2$ strict-subset witness.

## Main declarations

* `Papers.arxiv_2407_11079.IsBranchFixed`, `Papers.arxiv_2407_11079.IsBranchMILPOptimal`,
  `Papers.arxiv_2407_11079.IsBranchLPOptimal`,
  `Papers.arxiv_2407_11079.exists_isBranchLPOptimal`.
* `Papers.arxiv_2407_11079.branchLP_prune_of_incumbent`,
  `Papers.arxiv_2407_11079.isBranchMILPOptimal_of_isBranchLPOptimal`,
  `Papers.arxiv_2407_11079.not_mem_and_card_lt_of_isBranchLPFeasible_lt`,
  `Papers.arxiv_2407_11079.isBranchMILPFeasible_iff_insert_or_insert`,
  `Papers.arxiv_2407_11079.unfixedVars`, `Papers.arxiv_2407_11079.BranchWorklistInvariant`,
  `Papers.arxiv_2407_11079.isML3Optimal_and_isMLOptimal_of_branchWorklistInvariant_empty`,
  `Papers.arxiv_2407_11079.branchAndBoundSolve`,
  `Papers.arxiv_2407_11079.branchAndBoundSolve_spec`.
* `Papers.arxiv_2407_11079.quantizedZFSeed`, `Papers.arxiv_2407_11079.activeConstraintRatio`,
  `Papers.arxiv_2407_11079.activeConstraintRatio_quantizedZFSeed`,
  `Papers.arxiv_2407_11079.errata_branchLPObj_sum_N_ne_epigraphObj`,
  `Papers.arxiv_2407_11079.exists_strict_subset_bnb_witness`.

## Source correspondence

`arXiv:2407.11079v1` (`maindraftarxiv.tex`): Section III-C and Section V (line 1313 and
`\label{fig:active_cons}`).

## Formalization Notes

* In Section III-C (lines 842 and 868 of `maindraftarxiv.tex`), the branch LP objective value is
  written $f_{\mathsf{LP}} = \sum_{i=1}^N [\bm w_{\mathsf{LP}}]_i$ with upper index $N$ instead of
  $M$, whereas $\bm w_{\mathsf{LP}} \in \mathbb{R}^M$ and problems `\eqref{eq:ML2}`,
  `\eqref{eq:ML3}`, `\eqref{eq:ML3r}`, and `\eqref{eq:rel2}` all minimize $\sum_{i=1}^M w_i$.
  Theorem `errata_branchLPObj_sum_N_ne_epigraphObj` verifies on an explicit $M = 2, N = 1$ branch
  LP optimal solution that summing only over the first $N = 1$ coordinate strictly underestimates
  `epigraphObj wLP = mlObjective H r 1 xLP`.
-/

public section

namespace Papers.arxiv_2407_11079

/-! ### 1. Branch-and-bound subproblems and LP relaxations -/

/-- Variable-fixing predicate for a branch node `(Fpos, Fneg)`: `x_j = 1` for `j ∈ Fpos` and
`x_j = -1` for `j ∈ Fneg`. -/
def IsBranchFixed {N : ℕ} (Fpos Fneg : Finset (Fin N)) (x : Fin N → ℝ) : Prop :=
  (∀ j ∈ Fpos, x j = 1) ∧ (∀ j ∈ Fneg, x j = -1)

theorem isBranchFixed_iff {N : ℕ} {Fpos Fneg : Finset (Fin N)} {x : Fin N → ℝ} :
    IsBranchFixed Fpos Fneg x ↔ (∀ j ∈ Fpos, x j = 1) ∧ (∀ j ∈ Fneg, x j = -1) := by rfl

@[simp]
theorem isBranchFixed_empty {N : ℕ} (x : Fin N → ℝ) :
    IsBranchFixed (∅ : Finset (Fin N)) (∅ : Finset (Fin N)) x :=
  isBranchFixed_iff.mpr ⟨fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩

/-- Any nonempty branch-fixed locus requires `Disjoint Fpos Fneg`. -/
theorem disjoint_of_isBranchFixed {N : ℕ} {Fpos Fneg : Finset (Fin N)} {x : Fin N → ℝ}
    (hFix : IsBranchFixed Fpos Fneg x) : Disjoint Fpos Fneg := by
  obtain ⟨hpos, hneg⟩ := isBranchFixed_iff.mp hFix
  exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by linarith [hpos j hj1, hneg j hj2]

/-- Whenever `Disjoint Fpos Fneg`, setting `x_j = 1` on `Fpos` and `-1` elsewhere produces a
binary vector satisfying `IsBranchFixed Fpos Fneg`. -/
theorem exists_isBinaryVec_isBranchFixed_of_disjoint {N : ℕ} {Fpos Fneg : Finset (Fin N)}
    (hDisj : Disjoint Fpos Fneg) :
    ∃ x : Fin N → ℝ, IsBinaryVec x ∧ IsBranchFixed Fpos Fneg x := by
  classical
  let x : Fin N → ℝ := fun j ↦ if j ∈ Fpos then 1 else -1
  refine ⟨x, isBinaryVec_iff.mpr fun j ↦ ?_, isBranchFixed_iff.mpr
    ⟨fun j hj ↦ by simp [x, hj], fun j hj ↦ by simp [x, Finset.disjoint_right.mp hDisj hj]⟩⟩
  dsimp [x]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Feasibility predicate for the branch MILP subproblem defined by `(Fpos, Fneg)`. -/
def IsBranchMILPFeasible {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (Fpos Fneg : Finset (Fin N)) (x : Fin N → ℝ) (w : Fin M → ℝ) : Prop :=
  IsML3Feasible H r σ x w ∧ IsBranchFixed Fpos Fneg x

theorem isBranchMILPFeasible_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {Fpos Fneg : Finset (Fin N)} {x : Fin N → ℝ} {w : Fin M → ℝ} :
    IsBranchMILPFeasible H r σ Fpos Fneg x w ↔
      IsML3Feasible H r σ x w ∧ IsBranchFixed Fpos Fneg x := by rfl

/-- At the root node `(∅, ∅)`, branch MILP feasibility coincides with global MILP feasibility. -/
theorem isBranchMILPFeasible_empty_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {x : Fin N → ℝ} {w : Fin M → ℝ} :
    IsBranchMILPFeasible H r σ ∅ ∅ x w ↔ IsML3Feasible H r σ x w := by
  simp [isBranchMILPFeasible_iff]

/-- Optimality predicate for the branch MILP subproblem defined by `(Fpos, Fneg)`. -/
def IsBranchMILPOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (Fpos Fneg : Finset (Fin N)) (xStar : Fin N → ℝ) (wStar : Fin M → ℝ) : Prop :=
  IsBranchMILPFeasible H r σ Fpos Fneg xStar wStar ∧ ∀ (x : Fin N → ℝ) (w : Fin M → ℝ),
    IsBranchMILPFeasible H r σ Fpos Fneg x w → epigraphObj wStar ≤ epigraphObj w

theorem isBranchMILPOptimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {Fpos Fneg : Finset (Fin N)} {xStar : Fin N → ℝ} {wStar : Fin M → ℝ} :
    IsBranchMILPOptimal H r σ Fpos Fneg xStar wStar ↔
      IsBranchMILPFeasible H r σ Fpos Fneg xStar wStar ∧ ∀ (x : Fin N → ℝ) (w : Fin M → ℝ),
        IsBranchMILPFeasible H r σ Fpos Fneg x w → epigraphObj wStar ≤ epigraphObj w := by rfl

/-- Feasibility predicate for the branch LP relaxation over `[-1, 1]^N` with active cuts `S` and
fixings `(Fpos, Fneg)`. -/
def IsBranchLPFeasible {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (S : Finset (Fin M × (Fin N → ℝ))) (Fpos Fneg : Finset (Fin N))
    (x : Fin N → ℝ) (w : Fin M → ℝ) : Prop :=
  IsBoxVec x ∧ IsBranchFixed Fpos Fneg x ∧ ∀ p ∈ S, mlTermLinearApprox H r σ p.1 p.2 x ≤ w p.1

theorem isBranchLPFeasible_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))} {Fpos Fneg : Finset (Fin N)}
    {x : Fin N → ℝ} {w : Fin M → ℝ} : IsBranchLPFeasible H r σ S Fpos Fneg x w ↔
      IsBoxVec x ∧ IsBranchFixed Fpos Fneg x ∧
        ∀ p ∈ S, mlTermLinearApprox H r σ p.1 p.2 x ≤ w p.1 := by rfl

/-- Optimality predicate for the branch LP relaxation defined by `(Fpos, Fneg, S)`. -/
def IsBranchLPOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (S : Finset (Fin M × (Fin N → ℝ))) (Fpos Fneg : Finset (Fin N))
    (xLP : Fin N → ℝ) (wLP : Fin M → ℝ) : Prop :=
  IsBranchLPFeasible H r σ S Fpos Fneg xLP wLP ∧ ∀ (x : Fin N → ℝ) (w : Fin M → ℝ),
    IsBranchLPFeasible H r σ S Fpos Fneg x w → epigraphObj wLP ≤ epigraphObj w

theorem isBranchLPOptimal_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))} {Fpos Fneg : Finset (Fin N)}
    {xLP : Fin N → ℝ} {wLP : Fin M → ℝ} : IsBranchLPOptimal H r σ S Fpos Fneg xLP wLP ↔
      IsBranchLPFeasible H r σ S Fpos Fneg xLP wLP ∧ ∀ (x : Fin N → ℝ) (w : Fin M → ℝ),
        IsBranchLPFeasible H r σ S Fpos Fneg x w → epigraphObj wLP ≤ epigraphObj w := by rfl

/-- Every feasible solution of the branch MILP subproblem is feasible for its LP relaxation over
any `S ⊆ mlConstraintIndexFinset M N`. -/
theorem isBranchLPFeasible_of_isBranchMILPFeasible {M N : ℕ}
    {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ} {σ : ℝ}
    {S : Finset (Fin M × (Fin N → ℝ))} (hS : S ⊆ mlConstraintIndexFinset M N)
    {Fpos Fneg : Finset (Fin N)} {x : Fin N → ℝ} {w : Fin M → ℝ}
    (h : IsBranchMILPFeasible H r σ Fpos Fneg x w) : IsBranchLPFeasible H r σ S Fpos Fneg x w := by
  obtain ⟨hML3, hFix⟩ := isBranchMILPFeasible_iff.mp h
  obtain ⟨hxBin, hw⟩ :=
    isRelaxedMILPFeasible_iff.mp (isRelaxedMILPFeasible_of_isML3Feasible hS hML3)
  exact isBranchLPFeasible_iff.mpr ⟨hxBin.isBoxVec, hFix, hw⟩

private theorem isCompact_branchFixedBox {N : ℕ} (Fpos Fneg : Finset (Fin N)) :
    IsCompact {x : Fin N → ℝ | IsBoxVec x ∧ IsBranchFixed Fpos Fneg x} := by
  have hBoxCompact : IsCompact (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hSub : {x : Fin N → ℝ | IsBoxVec x ∧ IsBranchFixed Fpos Fneg x} ⊆
      Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1 :=
    fun x hx j _ ↦ isBoxVec_iff.mp hx.1 j
  have hClosedBox : IsClosed {x : Fin N → ℝ | IsBoxVec x} := by
    have heq : {x : Fin N → ℝ | IsBoxVec x} =
        ⋂ j : Fin N, (fun x : Fin N → ℝ ↦ x j) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext x; simp [isBoxVec_iff]
    rw [heq]; exact isClosed_iInter fun j ↦ isClosed_Icc.preimage (continuous_apply j)
  have hClosedFix : IsClosed {x : Fin N → ℝ | IsBranchFixed Fpos Fneg x} := by
    have heq : {x : Fin N → ℝ | IsBranchFixed Fpos Fneg x} =
        (⋂ j ∈ Fpos, {x : Fin N → ℝ | x j = 1}) ∩ (⋂ j ∈ Fneg, {x : Fin N → ℝ | x j = -1}) := by
      ext x; simp [isBranchFixed_iff]
    rw [heq]
    exact (isClosed_biInter fun j _ ↦ isClosed_eq (continuous_apply j) continuous_const).inter
      (isClosed_biInter fun j _ ↦ isClosed_eq (continuous_apply j) continuous_const)
  exact hBoxCompact.of_isClosed_subset (hClosedBox.inter hClosedFix) hSub

/-- Attainment of an optimal solution `(xLP, wLP)` for the branch LP relaxation whenever
`Disjoint Fpos Fneg` and `CoversAllAntennas S`. -/
theorem exists_isBranchLPOptimal {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) {S : Finset (Fin M × (Fin N → ℝ))}
    {Fpos Fneg : Finset (Fin N)} (hDisj : Disjoint Fpos Fneg) (hCov : CoversAllAntennas S) :
    ∃ (xLP : Fin N → ℝ) (wLP : Fin M → ℝ), IsBranchLPOptimal H r σ S Fpos Fneg xLP wLP := by
  let K : Set (Fin N → ℝ) := {x : Fin N → ℝ | IsBoxVec x ∧ IsBranchFixed Fpos Fneg x}
  obtain ⟨x₀, hx₀Bin, hx₀Fix⟩ := exists_isBinaryVec_isBranchFixed_of_disjoint hDisj
  obtain ⟨xLP, hxLP, hMin⟩ := (isCompact_branchFixedBox Fpos Fneg).exists_isMinOn
    ⟨x₀, hx₀Bin.isBoxVec, hx₀Fix⟩ (continuous_epigraphObj_tightCutSlack H r σ hCov).continuousOn
  refine ⟨xLP, tightCutSlack H r σ S hCov xLP, isBranchLPOptimal_iff.mpr
    ⟨isBranchLPFeasible_iff.mpr ⟨hxLP.1, hxLP.2,
      fun p hp ↦ mlTermLinearApprox_le_tightCutSlack H r σ hCov xLP hp⟩, fun x w hFeas ↦ ?_⟩⟩
  obtain ⟨hBox, hFix, hw⟩ := isBranchLPFeasible_iff.mp hFeas
  exact (hMin ⟨hBox, hFix⟩).trans (epigraphObj_tightCutSlack_le hCov hw)

/-! ### 2. Branch-and-bound cases and global worklist invariant -/

/-- Lower-bound relaxation theorem: `epigraphObj wLP` lower-bounds `epigraphObj w` for every
branch-MILP feasible solution `(x, w)`. -/
theorem epigraphObj_le_of_isBranchLPOptimal {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    (hS : S ⊆ mlConstraintIndexFinset M N) {Fpos Fneg : Finset (Fin N)}
    {xLP : Fin N → ℝ} {wLP : Fin M → ℝ} (hLP : IsBranchLPOptimal H r σ S Fpos Fneg xLP wLP)
    {x : Fin N → ℝ} {w : Fin M → ℝ} (hMILP : IsBranchMILPFeasible H r σ Fpos Fneg x w) :
    epigraphObj wLP ≤ epigraphObj w :=
  (isBranchLPOptimal_iff.mp hLP).2 x w (isBranchLPFeasible_of_isBranchMILPFeasible hS hMILP)

/-- Branch-and-bound pruning soundness against a globally feasible incumbent `(xCheck, wCheck)`:
if `epigraphObj wCheck ≤ epigraphObj wLP`, then `epigraphObj wCheck` upper-bounds `mlMinVal H r σ`
and beats or matches every feasible solution `(x, w)` of the branch MILP subproblem. -/
theorem branchLP_prune_of_incumbent {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ} {S : Finset (Fin M × (Fin N → ℝ))}
    (hS : S ⊆ mlConstraintIndexFinset M N) {Fpos Fneg : Finset (Fin N)}
    {xLP : Fin N → ℝ} {wLP : Fin M → ℝ} (hLP : IsBranchLPOptimal H r σ S Fpos Fneg xLP wLP)
    {xCheck : Fin N → ℝ} {wCheck : Fin M → ℝ} (hInc : IsML3Feasible H r σ xCheck wCheck)
    (hPrune : epigraphObj wCheck ≤ epigraphObj wLP)
    {x : Fin N → ℝ} {w : Fin M → ℝ} (hMILP : IsBranchMILPFeasible H r σ Fpos Fneg x w) :
    mlMinVal H r σ ≤ epigraphObj wCheck ∧ epigraphObj wCheck ≤ epigraphObj w :=
  ⟨mlMinVal_le_epigraphObj_of_isML3Feasible hInc,
   hPrune.trans (epigraphObj_le_of_isBranchLPOptimal hS hLP hMILP)⟩

/-- Subproblem optimality when `(xLP, wLP)` is binary and satisfies `∀ i, g_i(xLP) ≤ wLP_i`. -/
theorem isBranchMILPOptimal_of_isBranchLPOptimal {M N : ℕ}
    {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ} {σ : ℝ}
    {S : Finset (Fin M × (Fin N → ℝ))} (hS : S ⊆ mlConstraintIndexFinset M N)
    {Fpos Fneg : Finset (Fin N)} {xLP : Fin N → ℝ} {wLP : Fin M → ℝ}
    (hLP : IsBranchLPOptimal H r σ S Fpos Fneg xLP wLP) (hBin : IsBinaryVec xLP)
    (hTight : ∀ i : Fin M, mlTermLoss H r σ i xLP ≤ wLP i) :
    IsBranchMILPOptimal H r σ Fpos Fneg xLP wLP := by
  have hML3 : IsML3Feasible H r σ xLP wLP :=
    isML2Feasible_iff_isML3Feasible.mp (isML2Feasible_iff.mpr ⟨hBin, hTight⟩)
  have hFix := (isBranchLPFeasible_iff.mp (isBranchLPOptimal_iff.mp hLP).1).2.1
  exact isBranchMILPOptimal_iff.mpr ⟨isBranchMILPFeasible_iff.mpr ⟨hML3, hFix⟩,
    fun _ _ hMILP ↦ epigraphObj_le_of_isBranchLPOptimal hS hLP hMILP⟩

/-- Cutting-plane progress when a binary LP-feasible solution violates `g_i(xLP) ≤ wLP_i`. -/
theorem not_mem_and_card_lt_of_isBranchLPFeasible_lt {M N : ℕ}
    {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ} {σ : ℝ}
    {S : Finset (Fin M × (Fin N → ℝ))} (hS : S ⊆ mlConstraintIndexFinset M N)
    {Fpos Fneg : Finset (Fin N)} {xLP : Fin N → ℝ} {wLP : Fin M → ℝ}
    (hLP : IsBranchLPFeasible H r σ S Fpos Fneg xLP wLP)
    (hBin : IsBinaryVec xLP) {i : Fin M} (hViol : wLP i < mlTermLoss H r σ i xLP) :
    (i, xLP) ∉ S ∧ S.card < (delayedConstraintStep H r σ S xLP wLP).card ∧
      delayedConstraintStep H r σ S xLP wLP ⊆ mlConstraintIndexFinset M N := by
  have hRel := isRelaxedMILPFeasible_iff.mpr ⟨hBin, (isBranchLPFeasible_iff.mp hLP).2.2⟩
  exact ⟨not_mem_of_lt_mlTermLoss hRel hViol, card_lt_card_delayedConstraintStep hS hRel hViol⟩

/-- Every non-binary vector in `[-1, 1]^N` has a strictly fractional coordinate `-1 < xLP j < 1`. -/
theorem exists_strict_box_coord_of_isBoxVec_not_isBinaryVec {N : ℕ} {xLP : Fin N → ℝ}
    (hBox : IsBoxVec xLP) (hNotBin : ¬ IsBinaryVec xLP) :
    ∃ j : Fin N, -1 < xLP j ∧ xLP j < 1 := by
  by_contra! hall
  refine hNotBin (isBinaryVec_iff.mpr fun j ↦ ?_)
  have hmem := isBoxVec_iff.mp hBox j
  exact (lt_or_eq_of_le hmem.1).elim (fun hgt ↦ Or.inr (le_antisymm hmem.2 (hall j hgt)))
    (fun heq ↦ Or.inl heq.symm)

/-- A strictly fractional coordinate `-1 < xLP j < 1` of a branch-fixed vector cannot belong to
`Fpos` or `Fneg`. -/
theorem not_mem_branchFixed_of_strict_box_coord {N : ℕ} {Fpos Fneg : Finset (Fin N)}
    {xLP : Fin N → ℝ} {j : Fin N} (hFix : IsBranchFixed Fpos Fneg xLP)
    (hgt : -1 < xLP j) (hlt : xLP j < 1) : j ∉ Fpos ∧ j ∉ Fneg := by
  obtain ⟨hpos, hneg⟩ := isBranchFixed_iff.mp hFix
  exact ⟨fun hp ↦ by linarith [hpos j hp], fun hn ↦ by linarith [hneg j hn]⟩

/-- Branching partition soundness on binary vectors. -/
theorem isBranchFixed_iff_insert_or_insert {N : ℕ} (Fpos Fneg : Finset (Fin N))
    (j : Fin N) [DecidableEq (Fin N)] {x : Fin N → ℝ} (hx : IsBinaryVec x) :
    IsBranchFixed Fpos Fneg x ↔
      IsBranchFixed (insert j Fpos) Fneg x ∨ IsBranchFixed Fpos (insert j Fneg) x := by
  simp only [isBranchFixed_iff]
  refine ⟨fun ⟨hpos, hneg⟩ ↦ (isBinaryVec_iff.mp hx j).elim
      (fun hjm ↦ Or.inr ⟨hpos, fun k hk ↦ (Finset.mem_insert.mp hk).elim (· ▸ hjm) (hneg k)⟩)
      (fun hjp ↦ Or.inl ⟨fun k hk ↦ (Finset.mem_insert.mp hk).elim (· ▸ hjp) (hpos k), hneg⟩),
    ?_⟩
  rintro (⟨hpos, hneg⟩ | ⟨hpos, hneg⟩)
  · exact ⟨fun k hk ↦ hpos k (Finset.mem_insert_of_mem hk), hneg⟩
  · exact ⟨hpos, fun k hk ↦ hneg k (Finset.mem_insert_of_mem hk)⟩

/-- Branching on coordinate `j` partitions the branch-MILP feasible set into the `+1` and `-1`
child subproblems. -/
theorem isBranchMILPFeasible_iff_insert_or_insert {M N : ℕ}
    (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (σ : ℝ)
    (Fpos Fneg : Finset (Fin N)) (j : Fin N) [DecidableEq (Fin N)]
    (x : Fin N → ℝ) (w : Fin M → ℝ) :
    IsBranchMILPFeasible H r σ Fpos Fneg x w ↔
      IsBranchMILPFeasible H r σ (insert j Fpos) Fneg x w ∨
        IsBranchMILPFeasible H r σ Fpos (insert j Fneg) x w := by
  simp only [isBranchMILPFeasible_iff]
  constructor
  · rintro ⟨hML3, hFix⟩
    exact ((isBranchFixed_iff_insert_or_insert Fpos Fneg j (isML3Feasible_iff.mp hML3).1).mp
      hFix).imp (⟨hML3, ·⟩) (⟨hML3, ·⟩)
  · rintro (⟨hML3, h1⟩ | ⟨hML3, h2⟩)
    · exact ⟨hML3, (isBranchFixed_iff_insert_or_insert Fpos Fneg j
        (isML3Feasible_iff.mp hML3).1).mpr (Or.inl h1)⟩
    · exact ⟨hML3, (isBranchFixed_iff_insert_or_insert Fpos Fneg j
        (isML3Feasible_iff.mp hML3).1).mpr (Or.inr h2)⟩

/-- Set `Finset.univ \ (Fpos ∪ Fneg)` of unfixed decision coordinates at a branch node. -/
noncomputable def unfixedVars {N : ℕ} (Fpos Fneg : Finset (Fin N)) : Finset (Fin N) := by
  classical exact Finset.univ \ (Fpos ∪ Fneg)

@[simp]
theorem mem_unfixedVars_iff {N : ℕ} {Fpos Fneg : Finset (Fin N)} {j : Fin N} :
    j ∈ unfixedVars Fpos Fneg ↔ j ∉ Fpos ∧ j ∉ Fneg := by
  classical simp [unfixedVars, not_or]

/-- Fixing an unfixed coordinate `j` to `+1` strictly decreases the number of unfixed variables. -/
theorem card_unfixedVars_insert_left_lt {N : ℕ} {Fpos Fneg : Finset (Fin N)} {j : Fin N}
    [DecidableEq (Fin N)] (hjPos : j ∉ Fpos) (hjNeg : j ∉ Fneg) :
    (unfixedVars (insert j Fpos) Fneg).card < (unfixedVars Fpos Fneg).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
  · obtain ⟨hkPos, hkNeg⟩ := mem_unfixedVars_iff.mp hk
    exact mem_unfixedVars_iff.mpr ⟨fun h ↦ hkPos (Finset.mem_insert_of_mem h), hkNeg⟩
  · have hjMem : j ∈ unfixedVars Fpos Fneg := mem_unfixedVars_iff.mpr ⟨hjPos, hjNeg⟩
    exact (mem_unfixedVars_iff.mp (heq ▸ hjMem)).1 (Finset.mem_insert_self j Fpos)

/-- Fixing an unfixed coordinate `j` to `-1` strictly decreases the number of unfixed variables. -/
theorem card_unfixedVars_insert_right_lt {N : ℕ} {Fpos Fneg : Finset (Fin N)} {j : Fin N}
    [DecidableEq (Fin N)] (hjPos : j ∉ Fpos) (hjNeg : j ∉ Fneg) :
    (unfixedVars Fpos (insert j Fneg)).card < (unfixedVars Fpos Fneg).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩)
  · obtain ⟨hkPos, hkNeg⟩ := mem_unfixedVars_iff.mp hk
    exact mem_unfixedVars_iff.mpr ⟨hkPos, fun h ↦ hkNeg (Finset.mem_insert_of_mem h)⟩
  · have hjMem : j ∈ unfixedVars Fpos Fneg := mem_unfixedVars_iff.mpr ⟨hjPos, hjNeg⟩
    exact (mem_unfixedVars_iff.mp (heq ▸ hjMem)).2 (Finset.mem_insert_self j Fneg)

/-- Global worklist invariant for the branch-and-bound solver: every unprocessed node in `P` has
disjoint fixings and an antenna-covering cut subset `S ⊆ C`, any incumbent is globally
MILP-feasible, and every globally MILP-feasible pair `(x, w)` is either beaten/matched by
`incumbent` or belongs to some unprocessed subproblem in `P`. -/
def BranchWorklistInvariant {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ) (σ : ℝ)
    (P : Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ))))
    (incumbent : Option ((Fin N → ℝ) × (Fin M → ℝ))) : Prop :=
  (∀ node ∈ P, Disjoint node.1 node.2.1 ∧
    node.2.2 ⊆ mlConstraintIndexFinset M N ∧ CoversAllAntennas node.2.2) ∧
  (∀ p ∈ incumbent, IsML3Feasible H r σ p.1 p.2) ∧
  ∀ (x : Fin N → ℝ) (w : Fin M → ℝ), IsML3Feasible H r σ x w →
    (∃ p ∈ incumbent, epigraphObj p.2 ≤ epigraphObj w) ∨
      ∃ node ∈ P, IsBranchMILPFeasible H r σ node.1 node.2.1 x w

theorem branchWorklistInvariant_iff {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {P : Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))}
    {incumbent : Option ((Fin N → ℝ) × (Fin M → ℝ))} :
    BranchWorklistInvariant H r σ P incumbent ↔
      (∀ node ∈ P, Disjoint node.1 node.2.1 ∧
        node.2.2 ⊆ mlConstraintIndexFinset M N ∧ CoversAllAntennas node.2.2) ∧
      (∀ p ∈ incumbent, IsML3Feasible H r σ p.1 p.2) ∧
      ∀ (x : Fin N → ℝ) (w : Fin M → ℝ), IsML3Feasible H r σ x w →
        (∃ p ∈ incumbent, epigraphObj p.2 ≤ epigraphObj w) ∨
          ∃ node ∈ P, IsBranchMILPFeasible H r σ node.1 node.2.1 x w := by rfl

/-- Initialization `P = {(∅, ∅, S₀)}`, `incumbent = none` satisfies `BranchWorklistInvariant`. -/
theorem branchWorklistInvariant_init {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) {S₀ : Finset (Fin M × (Fin N → ℝ))}
    (hS₀ : S₀ ⊆ mlConstraintIndexFinset M N) (hCov₀ : CoversAllAntennas S₀) :
    BranchWorklistInvariant H r σ {(∅, ∅, S₀)} none := by
  rw [branchWorklistInvariant_iff]
  refine ⟨fun node hmem ↦ ?_, fun _ hmem ↦ by simp at hmem, fun x w hFeas ↦ Or.inr
    ⟨(∅, ∅, S₀), Finset.mem_singleton_self _, isBranchMILPFeasible_empty_iff.mpr hFeas⟩⟩
  rw [Finset.mem_singleton] at hmem; subst hmem
  exact ⟨Finset.disjoint_empty_left _, hS₀, hCov₀⟩

/-- Pruning `(Fpos, Fneg, S) ∈ P` when `epigraphObj wCheck ≤ epigraphObj wLP` preserves
`BranchWorklistInvariant`. -/
theorem branchWorklistInvariant_prune {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ}
    {σ : ℝ} {P : Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))}
    [DecidableEq (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))]
    {xCheck : Fin N → ℝ} {wCheck : Fin M → ℝ}
    (hInv : BranchWorklistInvariant H r σ P (some (xCheck, wCheck)))
    {Fpos Fneg : Finset (Fin N)} {S : Finset (Fin M × (Fin N → ℝ))} (hNode : (Fpos, Fneg, S) ∈ P)
    {xLP : Fin N → ℝ} {wLP : Fin M → ℝ} (hLP : IsBranchLPOptimal H r σ S Fpos Fneg xLP wLP)
    (hPrune : epigraphObj wCheck ≤ epigraphObj wLP) :
    BranchWorklistInvariant H r σ (P.erase (Fpos, Fneg, S)) (some (xCheck, wCheck)) := by
  obtain ⟨hNodes, hInc, hCover⟩ := branchWorklistInvariant_iff.mp hInv
  refine branchWorklistInvariant_iff.mpr
    ⟨fun node hm ↦ hNodes node (Finset.mem_of_mem_erase hm), hInc, fun x w hFeas ↦ ?_⟩
  rcases hCover x w hFeas with hBeat | ⟨node, hm, hMILP⟩
  · exact Or.inl hBeat
  · by_cases hEq : node = (Fpos, Fneg, S)
    · subst hEq
      exact Or.inl ⟨(xCheck, wCheck), Option.mem_def.mpr rfl,
        hPrune.trans (epigraphObj_le_of_isBranchLPOptimal (hNodes _ hNode).2.1 hLP hMILP)⟩
    · exact Or.inr ⟨node, Finset.mem_erase.mpr ⟨hEq, hm⟩, hMILP⟩

/-- Updating the incumbent to `(xLP, wLP)` and removing `(Fpos, Fneg, S)` at a binary tight LP
optimum improving `incumbent` preserves `BranchWorklistInvariant`. -/
theorem branchWorklistInvariant_update_incumbent {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ}
    {P : Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))}
    [DecidableEq (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))]
    {incumbent : Option ((Fin N → ℝ) × (Fin M → ℝ))}
    (hInv : BranchWorklistInvariant H r σ P incumbent)
    {Fpos Fneg : Finset (Fin N)} {S : Finset (Fin M × (Fin N → ℝ))} (hNode : (Fpos, Fneg, S) ∈ P)
    {xLP : Fin N → ℝ} {wLP : Fin M → ℝ} (hLP : IsBranchLPOptimal H r σ S Fpos Fneg xLP wLP)
    (hBin : IsBinaryVec xLP) (hTight : ∀ i : Fin M, mlTermLoss H r σ i xLP ≤ wLP i)
    (hImprove : ∀ p ∈ incumbent, epigraphObj wLP ≤ epigraphObj p.2) :
    BranchWorklistInvariant H r σ (P.erase (Fpos, Fneg, S)) (some (xLP, wLP)) := by
  obtain ⟨hNodes, _, hCover⟩ := branchWorklistInvariant_iff.mp hInv
  have hSubOpt := isBranchMILPOptimal_of_isBranchLPOptimal (hNodes _ hNode).2.1 hLP hBin hTight
  have hML3LP := (isBranchMILPFeasible_iff.mp (isBranchMILPOptimal_iff.mp hSubOpt).1).1
  refine branchWorklistInvariant_iff.mpr
    ⟨fun node hm ↦ hNodes node (Finset.mem_of_mem_erase hm),
     fun p hp ↦ by rw [Option.mem_def, Option.some.injEq] at hp; subst hp; exact hML3LP,
     fun x w hFeas ↦ ?_⟩
  rcases hCover x w hFeas with ⟨p, hp, hle⟩ | ⟨node, hm, hMILP⟩
  · exact Or.inl ⟨(xLP, wLP), Option.mem_def.mpr rfl, (hImprove p hp).trans hle⟩
  · by_cases hEq : node = (Fpos, Fneg, S)
    · subst hEq
      exact Or.inl ⟨(xLP, wLP), Option.mem_def.mpr rfl,
        (isBranchMILPOptimal_iff.mp hSubOpt).2 x w hMILP⟩
    · exact Or.inr ⟨node, Finset.mem_erase.mpr ⟨hEq, hm⟩, hMILP⟩

/-- Tightening active cuts via `delayedConstraintStep` at a binary cut-violating LP solution
preserves `BranchWorklistInvariant`. -/
theorem branchWorklistInvariant_add_cuts {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ}
    {P : Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))}
    [DecidableEq (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))]
    {incumbent : Option ((Fin N → ℝ) × (Fin M → ℝ))}
    (hInv : BranchWorklistInvariant H r σ P incumbent)
    {Fpos Fneg : Finset (Fin N)} {S : Finset (Fin M × (Fin N → ℝ))} (hNode : (Fpos, Fneg, S) ∈ P)
    {xLP : Fin N → ℝ} {wLP : Fin M → ℝ} (hLP : IsBranchLPFeasible H r σ S Fpos Fneg xLP wLP)
    (hBin : IsBinaryVec xLP) {i : Fin M} (hViol : wLP i < mlTermLoss H r σ i xLP) :
    BranchWorklistInvariant H r σ
      (insert (Fpos, Fneg, delayedConstraintStep H r σ S xLP wLP) (P.erase (Fpos, Fneg, S)))
      incumbent := by
  obtain ⟨hNodes, hInc, hCover⟩ := branchWorklistInvariant_iff.mp hInv
  obtain ⟨hDisj, hS, hCov⟩ := hNodes _ hNode
  have hStep := not_mem_and_card_lt_of_isBranchLPFeasible_lt hS hLP hBin hViol
  refine branchWorklistInvariant_iff.mpr ⟨fun node hm ↦ ?_, hInc, fun x w hFeas ↦ ?_⟩
  · rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact ⟨hDisj, hStep.2.2, coversAllAntennas_delayedConstraintStep hCov xLP wLP⟩
    · exact hNodes node (Finset.mem_of_mem_erase hm')
  · rcases hCover x w hFeas with hBeat | ⟨node, hm, hMILP⟩
    · exact Or.inl hBeat
    · by_cases hEq : node = (Fpos, Fneg, S)
      · subst hEq
        exact Or.inr ⟨(Fpos, Fneg, delayedConstraintStep H r σ S xLP wLP),
          Finset.mem_insert_self _ _, hMILP⟩
      · exact Or.inr ⟨node, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, hm⟩), hMILP⟩

/-- Branching on a strictly fractional coordinate `-1 < xLP j < 1` into `(insert j Fpos, Fneg, S)`
and `(Fpos, insert j Fneg, S)` preserves `BranchWorklistInvariant`. -/
theorem branchWorklistInvariant_branch {M N : ℕ} {H : Matrix (Fin M) (Fin N) ℝ}
    {r : Fin M → ℝ} {σ : ℝ}
    {P : Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))}
    [DecidableEq (Fin N)]
    [DecidableEq (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))]
    {incumbent : Option ((Fin N → ℝ) × (Fin M → ℝ))}
    (hInv : BranchWorklistInvariant H r σ P incumbent)
    {Fpos Fneg : Finset (Fin N)} {S : Finset (Fin M × (Fin N → ℝ))} (hNode : (Fpos, Fneg, S) ∈ P)
    {xLP : Fin N → ℝ} {wLP : Fin M → ℝ} (hLP : IsBranchLPFeasible H r σ S Fpos Fneg xLP wLP)
    {j : Fin N} (hgt : -1 < xLP j) (hlt : xLP j < 1) :
    BranchWorklistInvariant H r σ
      (insert (insert j Fpos, Fneg, S)
        (insert (Fpos, insert j Fneg, S) (P.erase (Fpos, Fneg, S)))) incumbent := by
  obtain ⟨hNodes, hInc, hCover⟩ := branchWorklistInvariant_iff.mp hInv
  obtain ⟨hDisj, hS, hCov⟩ := hNodes _ hNode
  obtain ⟨hjPos, hjNeg⟩ :=
    not_mem_branchFixed_of_strict_box_coord (isBranchLPFeasible_iff.mp hLP).2.1 hgt hlt
  refine branchWorklistInvariant_iff.mpr ⟨fun node hm ↦ ?_, hInc, fun x w hFeas ↦ ?_⟩
  · rcases Finset.mem_insert.mp hm with rfl | hm1
    · exact ⟨Finset.disjoint_insert_left.mpr ⟨hjNeg, hDisj⟩, hS, hCov⟩
    · rcases Finset.mem_insert.mp hm1 with rfl | hm2
      · exact ⟨Finset.disjoint_insert_right.mpr ⟨hjPos, hDisj⟩, hS, hCov⟩
      · exact hNodes node (Finset.mem_of_mem_erase hm2)
  · rcases hCover x w hFeas with hBeat | ⟨node, hm, hMILP⟩
    · exact Or.inl hBeat
    · by_cases hEq : node = (Fpos, Fneg, S)
      · subst hEq
        rcases (isBranchMILPFeasible_iff_insert_or_insert H r σ Fpos Fneg j x w).mp hMILP
          with hL | hR
        · exact Or.inr ⟨(insert j Fpos, Fneg, S), Finset.mem_insert_self _ _, hL⟩
        · exact Or.inr ⟨(Fpos, insert j Fneg, S),
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hR⟩
      · exact Or.inr ⟨node, Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, hm⟩)), hMILP⟩

/-- Global optimality upon termination (`P = ∅`): `(xCheck, wCheck)` is globally MILP-optimal and
`xCheck` is globally ML-optimal. -/
theorem isML3Optimal_and_isMLOptimal_of_branchWorklistInvariant_empty {M N : ℕ}
    {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ} {σ : ℝ}
    {xCheck : Fin N → ℝ} {wCheck : Fin M → ℝ}
    (hInv : BranchWorklistInvariant H r σ ∅ (some (xCheck, wCheck))) :
    IsML3Optimal H r σ xCheck wCheck ∧ IsMLOptimal H r σ xCheck := by
  obtain ⟨_, hInc, hCover⟩ := branchWorklistInvariant_iff.mp hInv
  have hFeasCheck := hInc (xCheck, wCheck) (Option.mem_def.mpr rfl)
  have hML3Opt : IsML3Optimal H r σ xCheck wCheck :=
    isML3Optimal_iff.mpr ⟨hFeasCheck, fun x w hFeas ↦ by
      rcases hCover x w hFeas with ⟨p, hp, hle⟩ | ⟨_, hm, _⟩
      · rw [Option.mem_def, Option.some.injEq] at hp; subst hp; exact hle
      · exact False.elim (Finset.notMem_empty _ hm)⟩
  exact ⟨hML3Opt, (isML3Optimal_iff_isMLOptimal.mp hML3Opt).1⟩

/-- Nonemptiness and global optimality upon termination (`P = ∅`): `incumbent` cannot remain
`none`, and its stored solution is globally MILP-optimal and ML-optimal. -/
theorem exists_optimal_of_branchWorklistInvariant_empty {M N : ℕ}
    {H : Matrix (Fin M) (Fin N) ℝ} {r : Fin M → ℝ} {σ : ℝ}
    {incumbent : Option ((Fin N → ℝ) × (Fin M → ℝ))}
    (hInv : BranchWorklistInvariant H r σ ∅ incumbent) :
    ∃ (xCheck : Fin N → ℝ) (wCheck : Fin M → ℝ), incumbent = some (xCheck, wCheck) ∧
      IsML3Optimal H r σ xCheck wCheck ∧ IsMLOptimal H r σ xCheck := by
  obtain ⟨xStar, wStar, hStar, _⟩ := exists_isML3Optimal H r σ
  have hCover := (branchWorklistInvariant_iff.mp hInv).2.2 xStar wStar (isML3Optimal_iff.mp hStar).1
  cases incumbent with
  | none =>
    rcases hCover with ⟨_, hp, _⟩ | ⟨_, hm, _⟩
    · simp at hp
    · exact False.elim (Finset.notMem_empty _ hm)
  | some p =>
    exact ⟨p.1, p.2, rfl, isML3Optimal_and_isMLOptimal_of_branchWorklistInvariant_empty hInv⟩

/-- Node termination potential `3 ^ u * (M * 2 ^ N + 1 - |S|)` for a branch subproblem. -/
noncomputable def bnbNodePotential (M N : ℕ)
    (n : Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ))) : ℕ :=
  3 ^ (unfixedVars n.1 n.2.1).card * (M * 2 ^ N + 1 - n.2.2.card)

/-- Worklist termination potential `∑ n ∈ P, bnbNodePotential M N n`. -/
noncomputable def bnbWorklistPotential (M N : ℕ)
    (P : Finset (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))) : ℕ :=
  ∑ n ∈ P, bnbNodePotential M N n

private theorem sum_insert_le {α : Type*} [DecidableEq α] (f : α → ℕ) (a : α) (s : Finset α) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x :=
  if h : a ∈ s then by rw [Finset.insert_eq_of_mem h]; omega else by rw [Finset.sum_insert h]

theorem bnbWorklistPotential_erase_lt {M N : ℕ}
    [DecidableEq (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))]
    {P : Finset _} {node} (hNode : node ∈ P) (hS : node.2.2 ⊆ mlConstraintIndexFinset M N) :
    bnbWorklistPotential M N (P.erase node) < bnbWorklistPotential M N P := by
  have := (Finset.card_le_card hS).trans_eq (card_mlConstraintIndexFinset M N)
  have : 0 < bnbNodePotential M N node := Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have := Finset.sum_erase_add P (bnbNodePotential M N) hNode; dsimp [bnbWorklistPotential]; omega

theorem bnbWorklistPotential_add_cuts_lt {M N : ℕ}
    [DecidableEq (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))]
    {P : Finset _} {Fpos Fneg : Finset (Fin N)} {S S' : Finset (Fin M × (Fin N → ℝ))}
    (hNode : (Fpos, Fneg, S) ∈ P) (hLt : S.card < S'.card)
    (hS' : S' ⊆ mlConstraintIndexFinset M N) :
    bnbWorklistPotential M N (insert (Fpos, Fneg, S') (P.erase (Fpos, Fneg, S))) <
      bnbWorklistPotential M N P := by
  have := (Finset.card_le_card hS').trans_eq (card_mlConstraintIndexFinset M N)
  have : bnbNodePotential M N (Fpos, Fneg, S') < bnbNodePotential M N (Fpos, Fneg, S) :=
    Nat.mul_lt_mul_of_pos_left (by dsimp; omega) (pow_pos (by decide) _)
  have := sum_insert_le (bnbNodePotential M N) (Fpos, Fneg, S') (P.erase (Fpos, Fneg, S))
  have := Finset.sum_erase_add P (bnbNodePotential M N) hNode; dsimp [bnbWorklistPotential]; omega

theorem bnbWorklistPotential_branch_lt {M N : ℕ} [DecidableEq (Fin N)]
    [DecidableEq (Finset (Fin N) × Finset (Fin N) × Finset (Fin M × (Fin N → ℝ)))]
    {P : Finset _} {Fpos Fneg : Finset (Fin N)} {S : Finset (Fin M × (Fin N → ℝ))}
    (hNode : (Fpos, Fneg, S) ∈ P) (hS : S ⊆ mlConstraintIndexFinset M N)
    {j : Fin N} (hjPos : j ∉ Fpos) (hjNeg : j ∉ Fneg) :
    bnbWorklistPotential M N (insert (insert j Fpos, Fneg, S) (insert (Fpos, insert j Fneg, S)
      (P.erase (Fpos, Fneg, S)))) < bnbWorklistPotential M N P := by
  have h1 := Nat.pow_le_pow_right (by omega : 0 < 3) (card_unfixedVars_insert_left_lt hjPos hjNeg)
  have h2 := Nat.pow_le_pow_right (by omega : 0 < 3) (card_unfixedVars_insert_right_lt hjPos hjNeg)
  have := pow_pos (by decide : 0 < 3) (unfixedVars Fpos Fneg).card; rw [pow_succ] at h1 h2
  have := (Finset.card_le_card hS).trans_eq (card_mlConstraintIndexFinset M N)
  have hm : bnbNodePotential M N (insert j Fpos, Fneg, S) +
      bnbNodePotential M N (Fpos, insert j Fneg, S) < bnbNodePotential M N (Fpos, Fneg, S) := by
    dsimp [bnbNodePotential]; rw [← Nat.add_mul]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have := sum_insert_le (bnbNodePotential M N) (insert j Fpos, Fneg, S)
    (insert (Fpos, insert j Fneg, S) (P.erase (Fpos, Fneg, S)))
  have := sum_insert_le (bnbNodePotential M N) (Fpos, insert j Fneg, S) (P.erase (Fpos, Fneg, S))
  have := Finset.sum_erase_add P (bnbNodePotential M N) hNode; dsimp [bnbWorklistPotential]; omega

private noncomputable def branchAndBoundSolveAux {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (σ : ℝ) (fuel : ℕ) {P : Finset _} {inc}
    (hInv : BranchWorklistInvariant H r σ P inc) (hFuel : bnbWorklistPotential M N P ≤ fuel) :
    { res // ∃ x w, res = some (x, w) ∧ IsML3Optimal H r σ x w ∧ IsMLOptimal H r σ x } := by
  classical exact if hE : P = ∅ then
    ⟨inc, by subst hE; exact exists_optimal_of_branchWorklistInvariant_empty hInv⟩
  else
    let hNE := Finset.nonempty_iff_ne_empty.mpr hE; let n := hNE.choose
    have hn := hNE.choose_spec; have hPr := (branchWorklistInvariant_iff.mp hInv).1 n hn
    match fuel, hFuel with
    | 0, hFuel => False.elim <| by have := bnbWorklistPotential_erase_lt hn hPr.2.1; omega
    | m + 1, hFuel => by
      let go {P'} {inc' : Option _} (hI : BranchWorklistInvariant H r σ P' inc')
          (hLt : bnbWorklistPotential M N P' < bnbWorklistPotential M N P) :=
        branchAndBoundSolveAux H r σ m hI (Nat.le_of_lt_succ (hLt.trans_le hFuel))
      let hEx := exists_isBranchLPOptimal H r σ hPr.1 hPr.2.2
      let x := hEx.choose; let w := hEx.choose_spec.choose
      have hLP := hEx.choose_spec.choose_spec; have hF := (isBranchLPOptimal_iff.mp hLP).1
      if hPrune : ∃ p ∈ inc, epigraphObj p.2 ≤ epigraphObj w then
        exact go (P' := P.erase n) (inc' := inc) (by
            obtain ⟨⟨_, _⟩, hp, hle⟩ := hPrune; obtain rfl := Option.mem_def.mp hp
            exact branchWorklistInvariant_prune hInv hn hLP hle)
          (bnbWorklistPotential_erase_lt hn hPr.2.1)
      else if hBin : IsBinaryVec x then
        if hT : ∀ i, mlTermLoss H r σ i x ≤ w i then
          exact go (branchWorklistInvariant_update_incumbent hInv hn hLP hBin hT fun p hp ↦
            le_of_not_gt fun h ↦ hPrune ⟨p, hp, h.le⟩) (bnbWorklistPotential_erase_lt hn hPr.2.1)
        else
          have hi := (by push Not at hT; exact hT : ∃ i, w i < mlTermLoss H r σ i x).choose_spec
          have hSt := not_mem_and_card_lt_of_isBranchLPFeasible_lt hPr.2.1 hF hBin hi
          exact go (branchWorklistInvariant_add_cuts hInv hn hF hBin hi)
            (bnbWorklistPotential_add_cuts_lt hn hSt.2.1 hSt.2.2)
      else
        have hj := (exists_strict_box_coord_of_isBoxVec_not_isBinaryVec hF.1 hBin).choose_spec
        have hnt := not_mem_branchFixed_of_strict_box_coord hF.2.1 hj.1 hj.2
        exact go (branchWorklistInvariant_branch hInv hn hF hj.1 hj.2)
          (bnbWorklistPotential_branch_lt hn hPr.2.1 hnt.1 hnt.2)

/-- Global branch-and-bound solver (Algorithm 2) initialized at `P = {(∅, ∅, S₀)}`. -/
noncomputable def branchAndBoundSolve {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) (S₀ : Finset (Fin M × (Fin N → ℝ))) : Option ((Fin N → ℝ) × (Fin M → ℝ)) := by
  classical exact if h : S₀ ⊆ mlConstraintIndexFinset M N ∧ CoversAllAntennas S₀ then
    (branchAndBoundSolveAux H r σ (bnbWorklistPotential M N {(∅, ∅, S₀)})
      (branchWorklistInvariant_init H r σ h.1 h.2) le_rfl).1 else none

/-- Finite termination and global optimality of `branchAndBoundSolve`. -/
theorem branchAndBoundSolve_spec {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ) (r : Fin M → ℝ)
    (σ : ℝ) {S₀ : Finset (Fin M × (Fin N → ℝ))} (hS₀ : S₀ ⊆ mlConstraintIndexFinset M N)
    (hCov₀ : CoversAllAntennas S₀) : ∃ x w, branchAndBoundSolve H r σ S₀ = some (x, w) ∧
      IsML3Optimal H r σ x w ∧ IsMLOptimal H r σ x := by
  classical rw [branchAndBoundSolve]; split_ifs with h
  · exact (branchAndBoundSolveAux H r σ _ (branchWorklistInvariant_init H r σ h.1 h.2) le_rfl).2
  · exact False.elim (h ⟨hS₀, hCov₀⟩)

/-! ### 3. Quantized ZF seed, active constraint ratio, errata check, and strict-subset witness -/

/-- Initial active cut seed `{(i, xHat) | i : Fin M}` induced by a candidate vector `xHat`. -/
noncomputable def quantizedZFSeed {M N : ℕ} (xHat : Fin N → ℝ) :
    Finset (Fin M × (Fin N → ℝ)) :=
  Finset.univ.map ⟨fun i : Fin M ↦ (i, xHat), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩

theorem quantizedZFSeed_def {M N : ℕ} (xHat : Fin N → ℝ) :
    quantizedZFSeed (M := M) xHat =
      Finset.univ.map ⟨fun i : Fin M ↦ (i, xHat), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩ := by rfl

@[simp]
theorem mem_quantizedZFSeed_iff {M N : ℕ} {xHat : Fin N → ℝ} {p : Fin M × (Fin N → ℝ)} :
    p ∈ quantizedZFSeed (M := M) xHat ↔ p.2 = xHat := by
  rw [quantizedZFSeed_def, Finset.mem_map]
  exact ⟨fun ⟨_, _, hEq⟩ ↦ hEq ▸ rfl, fun hp2 ↦ ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp2.symm⟩⟩

/-- `quantizedZFSeed xHat` covers every receive antenna `i : Fin M`. -/
theorem coversAllAntennas_quantizedZFSeed {M N : ℕ} (xHat : Fin N → ℝ) :
    CoversAllAntennas (quantizedZFSeed (M := M) xHat) :=
  coversAllAntennas_iff.mpr fun _ ↦ ⟨xHat, mem_quantizedZFSeed_iff.mpr rfl⟩

/-- Whenever `IsBinaryVec xHat`, `quantizedZFSeed xHat ⊆ mlConstraintIndexFinset M N`. -/
theorem quantizedZFSeed_subset_mlConstraintIndexFinset {M N : ℕ} {xHat : Fin N → ℝ}
    (hxHat : IsBinaryVec xHat) : quantizedZFSeed (M := M) xHat ⊆ mlConstraintIndexFinset M N :=
  fun _ hp ↦ mem_mlConstraintIndexFinset_iff.mpr ((mem_quantizedZFSeed_iff.mp hp).symm ▸ hxHat)

/-- The cardinality of `quantizedZFSeed xHat` equals `M`. -/
theorem card_quantizedZFSeed (M : ℕ) {N : ℕ} (xHat : Fin N → ℝ) :
    (quantizedZFSeed (M := M) xHat).card = M := by
  rw [quantizedZFSeed_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Active constraint ratio `|S| / |C|` relative to `mlConstraintIndexFinset M N`. -/
noncomputable def activeConstraintRatio {M N : ℕ} (S : Finset (Fin M × (Fin N → ℝ))) : ℝ :=
  (S.card : ℝ) / ((mlConstraintIndexFinset M N).card : ℝ)

theorem activeConstraintRatio_def {M N : ℕ} (S : Finset (Fin M × (Fin N → ℝ))) :
    activeConstraintRatio S = (S.card : ℝ) / ((mlConstraintIndexFinset M N).card : ℝ) := by rfl

/-- Explicit formula `|S| / (M * 2 ^ N)` for `activeConstraintRatio S`. -/
theorem activeConstraintRatio_eq_div {M N : ℕ} (S : Finset (Fin M × (Fin N → ℝ))) :
    activeConstraintRatio S = (S.card : ℝ) / ((M : ℝ) * 2 ^ N) := by
  rw [activeConstraintRatio_def, card_mlConstraintIndexFinset, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- `activeConstraintRatio` is always nonnegative. -/
theorem activeConstraintRatio_nonneg {M N : ℕ} (S : Finset (Fin M × (Fin N → ℝ))) :
    0 ≤ activeConstraintRatio S := by rw [activeConstraintRatio_def]; positivity

/-- For any `S ⊆ mlConstraintIndexFinset M N`, `activeConstraintRatio S ≤ 1`. -/
theorem activeConstraintRatio_le_one {M N : ℕ} {S : Finset (Fin M × (Fin N → ℝ))}
    (hS : S ⊆ mlConstraintIndexFinset M N) : activeConstraintRatio S ≤ 1 := by
  rw [activeConstraintRatio_def]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hS)) (Nat.cast_nonneg _)

/-- For `0 < M`, the quantized ZF seed has active constraint ratio `1 / 2 ^ N`. -/
theorem activeConstraintRatio_quantizedZFSeed {M N : ℕ} (hM : 0 < M) (xHat : Fin N → ℝ) :
    activeConstraintRatio (quantizedZFSeed (M := M) xHat) = 1 / (2 ^ N : ℝ) := by
  rw [activeConstraintRatio_eq_div, card_quantizedZFSeed]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hMne]

private theorem isBranchLPOptimal_quantizedZFSeed_ones {M N : ℕ} (H : Matrix (Fin M) (Fin N) ℝ)
    (r : Fin M → ℝ) (hNonneg : ∀ (i : Fin M) (j : Fin N), 0 ≤ signedRow H r i j) :
    let xLP : Fin N → ℝ := fun _ ↦ 1
    IsBranchLPOptimal H r 1 (quantizedZFSeed xLP) ∅ ∅ xLP (fun i ↦ mlTermLoss H r 1 i xLP) := by
  intro xLP
  have hxLPBin : IsBinaryVec xLP := isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl
  refine isBranchLPOptimal_iff.mpr ⟨isBranchLPFeasible_iff.mpr ⟨hxLPBin.isBoxVec,
    isBranchFixed_empty xLP, fun p hp ↦ ?_⟩, fun x w hFeas ↦ ?_⟩
  · rw [mem_quantizedZFSeed_iff.mp hp, mlTermLinearApprox_self]
  · obtain ⟨hBox, _, hw⟩ := isBranchLPFeasible_iff.mp hFeas
    rw [epigraphObj_def, epigraphObj_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcut : mlTermLinearApprox H r 1 i xLP x ≤ w i :=
      hw (i, xLP) (mem_quantizedZFSeed_iff.mpr rfl)
    rw [mlTermLinearApprox_def, dotProduct_mlTermGrad_sub] at hcut
    have hdot_le :
        dotProduct (signedRow H r i) x / 1 - dotProduct (signedRow H r i) xLP / 1 ≤ 0 := by
      rw [div_one, div_one, sub_nonpos, dotProduct, dotProduct]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (isBoxVec_iff.mp hBox j).2 (hNonneg i j)
    have hnonneg := mul_nonneg_of_nonpos_of_nonpos
      (negLogStdNormalCdfDeriv_neg (dotProduct (signedRow H r i) xLP / 1)).le hdot_le; linarith

/-- Concrete `M = 2, N = 1` counterexample to summing the branch LP objective over `1..N` instead
of `1..M`: at the branch LP optimum `(xLP, wLP)` for `H = !![1; 1]`, `r = ![1, 1]`, `σ = 1`, `wLP 0`
strictly underestimates `epigraphObj wLP = mlObjective H r 1 xLP`. -/
theorem errata_branchLPObj_sum_N_ne_epigraphObj :
    let H : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let r : Fin 2 → ℝ := fun _ ↦ 1
    let xLP : Fin 1 → ℝ := fun _ ↦ 1
    let wLP : Fin 2 → ℝ := fun i ↦ mlTermLoss H r 1 i xLP
    let S : Finset (Fin 2 × (Fin 1 → ℝ)) := quantizedZFSeed xLP
    IsBinaryVec r ∧ S ⊆ mlConstraintIndexFinset 2 1 ∧ CoversAllAntennas S ∧
      IsBranchLPOptimal H r 1 S ∅ ∅ xLP wLP ∧ epigraphObj wLP = mlObjective H r 1 xLP ∧
      (∑ j : Fin 1, wLP ⟨j.val, by omega⟩) < epigraphObj wLP := by
  intro H r xLP wLP S
  have hrBin : IsBinaryVec r := isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl
  have hxLPBin : IsBinaryVec xLP := isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl
  have hLPOpt : IsBranchLPOptimal H r 1 S ∅ ∅ xLP wLP :=
    isBranchLPOptimal_quantizedZFSeed_ones H r fun i j ↦ by simp [H, r]
  have hStrict : (∑ j : Fin 1, wLP ⟨j.val, by omega⟩) < epigraphObj wLP := by
    rw [Fin.sum_univ_one, epigraphObj_def, Fin.sum_univ_two]
    have hpos : 0 < wLP 1 := mlTermLoss_pos H r 1 1 xLP
    change wLP 0 < wLP 0 + wLP 1; linarith
  exact ⟨hrBin, quantizedZFSeed_subset_mlConstraintIndexFinset hxLPBin,
    coversAllAntennas_quantizedZFSeed xLP, hLPOpt, by rw [epigraphObj_def, mlObjective_def],
    hStrict⟩

/-- Non-degenerate `M = 2, N = 2, σ = 1` strict-subset witness with `S₀ = quantizedZFSeed ![1, 1]`
verifying `S₀ ⊂ mlConstraintIndexFinset 2 2`, `activeConstraintRatio S₀ = 1 / 4`, and joint
satisfiability of `IsMLOptimal`, `IsML3Optimal`, `IsRelaxedMILPOptimal` on `S₀`,
`delayedConstraintSolve`, `IsBranchLPOptimal`, and `branchAndBoundSolve` on `S₀`. -/
theorem exists_strict_subset_bnb_witness :
    let xHat : Fin 2 → ℝ := fun _ ↦ 1
    let S₀ : Finset (Fin 2 × (Fin 2 → ℝ)) := quantizedZFSeed xHat
    S₀ ⊂ mlConstraintIndexFinset 2 2 ∧ activeConstraintRatio S₀ = 1 / 4 ∧
      ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (r : Fin 2 → ℝ) (wHat : Fin 2 → ℝ)
        (hCov : CoversAllAntennas S₀),
        IsBinaryVec r ∧ IsMLOptimal H r 1 xHat ∧ IsML3Optimal H r 1 xHat wHat ∧
          IsRelaxedMILPOptimal H r 1 S₀ xHat wHat ∧ IsBranchLPOptimal H r 1 S₀ ∅ ∅ xHat wHat ∧
          IsMLOptimal H r 1 (delayedConstraintSolve H r 1 S₀ hCov).1 ∧
          ∃ xStar wStar, branchAndBoundSolve H r 1 S₀ = some (xStar, wStar) ∧
            IsML3Optimal H r 1 xStar wStar ∧ IsMLOptimal H r 1 xStar := by
  intro xHat S₀
  have hxHatBin : IsBinaryVec xHat := isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl
  have hSub : S₀ ⊆ mlConstraintIndexFinset 2 2 :=
    quantizedZFSeed_subset_mlConstraintIndexFinset hxHatBin
  have hSSub : S₀ ⊂ mlConstraintIndexFinset 2 2 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hSub, fun hEq ↦ ?_⟩
    have hcard := congrArg Finset.card hEq
    rw [card_quantizedZFSeed, card_mlConstraintIndexFinset] at hcard; norm_num at hcard
  have hRatio : activeConstraintRatio S₀ = 1 / 4 := by
    rw [activeConstraintRatio_quantizedZFSeed (by decide) xHat]; norm_num
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let r : Fin 2 → ℝ := fun _ ↦ 1
  let wHat : Fin 2 → ℝ := fun i ↦ mlTermLoss H r 1 i xHat
  have hCov : CoversAllAntennas S₀ := coversAllAntennas_quantizedZFSeed xHat
  have hLPOpt : IsBranchLPOptimal H r 1 S₀ ∅ ∅ xHat wHat :=
    isBranchLPOptimal_quantizedZFSeed_ones H r fun i j ↦ by
      simp only [signedRow_apply, r, one_mul, H, Matrix.one_apply]
      split_ifs <;> norm_num
  have hRelOpt : IsRelaxedMILPOptimal H r 1 S₀ xHat wHat := by
    refine isRelaxedMILPOptimal_iff.mpr ⟨isRelaxedMILPFeasible_iff.mpr ⟨hxHatBin,
      (isBranchLPFeasible_iff.mp (isBranchLPOptimal_iff.mp hLPOpt).1).2.2⟩, fun x w hFeas ↦ ?_⟩
    obtain ⟨hxBin, hw⟩ := isRelaxedMILPFeasible_iff.mp hFeas
    exact (isBranchLPOptimal_iff.mp hLPOpt).2 x w
      (isBranchLPFeasible_iff.mpr ⟨hxBin.isBoxVec, isBranchFixed_empty x, hw⟩)
  have hML3Opt : IsML3Optimal H r 1 xHat wHat :=
    isML3Optimal_of_isRelaxedMILPOptimal hSub hRelOpt fun _ ↦ le_rfl
  exact ⟨hSSub, hRatio, H, r, wHat, hCov, isBinaryVec_iff.mpr fun _ ↦ Or.inr rfl,
    (isML3Optimal_iff_isMLOptimal.mp hML3Opt).1, hML3Opt, hRelOpt, hLPOpt,
    (delayedConstraintSolve_spec H r 1 hSub hCov).2, branchAndBoundSolve_spec H r 1 hSub hCov⟩

end Papers.arxiv_2407_11079
