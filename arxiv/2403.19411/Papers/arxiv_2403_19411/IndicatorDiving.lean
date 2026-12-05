module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Halbig, Alexander Hoen, Ambros
   Gleixner, Jakob Witzig, Dieter Weninger, "A diving heuristic for mixed-integer problems with
   unbounded semi-continuous variables", arXiv:2403.19411 (2024),
   https://arxiv.org/abs/2403.19411. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19411.Formulations

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indicator Diving Heuristic for Semi-Continuous Mixed-Integer Programs

Formalizes Section 3 (`section_algorithm.tex`) of Halbig, Hoen,
Gleixner, Witzig, and Weninger (`arXiv:2403.19411`):

1. **Branch-and-bound node bounds and candidate set (`NodeBounds`, `DivingCandidate`,
   `candidateSet`)**: models node-local lower/upper variable bounds, indicator fixing status
   (`NodeBounds.IsFixedInd`), node LP relaxation feasibility (`SemiContMIP.IsNodeLPRelaxFeasible`),
   and the exact four-part diving candidate set `K` from Algorithm 1 combining unfixed integer
   indicator variables whose indicator constraint `(z_j = 0 → y_j ≤ 0)` is violated together with
   fractional `x_i`, `y_i`, and `z_j` variables. Proves that `K = ∅` holds if and only if the
   fractional `x_i`, `y_i`, and `z_j` variables. Proves that `K = ∅` holds if and only if the
   current LP solution is already feasible for the indicator-constrained MIP
   (`candidateSet_eq_empty_iff_isIndFeasible`).
2. **Score, sigmoid scaling, rounding, and bound-value functions (`indScore`, `sigmoidScale`,
   `divingScore`, `indRound`, `indBound`, `divingRound`, `divingBound`)**: formalizes the
   indicator score formula `(7)`, order-preserving sigmoid scaling into `(-300, -100)` for
   non-indicator candidates, the three-tier priority hierarchy (violated semi-continuous
   indicators `> 0`, satisfied indicators `= -1`, other integer variables `< -1`), and the
   `0.5 * s_j` threshold rounding and bound rules `(8)`–`(9)`.
3. **Bound tightening, boundedness-independence, soundness, and root-node execution**: proves
   validity preservation under bound updates, permanent elimination of fixed indicator variables
   from `K`, strict monotone reduction of unfixed indicator count, invariance of candidate sets and
   scores under finite vs. infinite upper bounds `u_j = ⊤`, soundness of the recursive Indicator
   Diving algorithm (`runIndicatorDiving_sound`), and a complete root-node execution trace on
   `gapBenchmarkMIP` recovering the global MIP optimum `(![1], ![4], ![1])`.

## Main declarations

- **Node bounds & candidate set**: `Papers.arxiv_2403_19411.IsIntVal`,
  `Papers.arxiv_2403_19411.DivingCandidate`, `Papers.arxiv_2403_19411.NodeBounds`,
  `Papers.arxiv_2403_19411.NodeBounds.root`, `Papers.arxiv_2403_19411.NodeBounds.IsFixedInd`,
  `Papers.arxiv_2403_19411.NodeBounds.IsValid`,
  `Papers.arxiv_2403_19411.SemiContMIP.IsNodeLPRelaxFeasible`,
  `Papers.arxiv_2403_19411.candidateSet`,
  `Papers.arxiv_2403_19411.candidateSet_eq_empty_iff_isIndFeasible`.
- **Score, rounding & bound functions**: `Papers.arxiv_2403_19411.RoundingDir`,
  `Papers.arxiv_2403_19411.indScore`, `Papers.arxiv_2403_19411.sigmoidScale`,
  `Papers.arxiv_2403_19411.divingScore`,
  `Papers.arxiv_2403_19411.divingScore_intXVar_lt_indScore`,
  `Papers.arxiv_2403_19411.divingScore_violated_ind_gt_satisfied_ind`,
  `Papers.arxiv_2403_19411.indRound`, `Papers.arxiv_2403_19411.indBound`,
  `Papers.arxiv_2403_19411.divingRound`, `Papers.arxiv_2403_19411.divingBound`.
- **Bound updates, soundness & benchmark trace**:
  `Papers.arxiv_2403_19411.applyBoundUpdate`,
  `Papers.arxiv_2403_19411.applyOppositeBoundUpdate`,
  `Papers.arxiv_2403_19411.applyBoundUpdate_isValid`,
  `Papers.arxiv_2403_19411.boundedness_independence`,
  `Papers.arxiv_2403_19411.runIndicatorDiving`,
  `Papers.arxiv_2403_19411.runIndicatorDiving_sound`,
  `Papers.arxiv_2403_19411.gapBenchmarkMIP_indicatorDiving_finds_optimal`.

## Source correspondence

- `section_algorithm.tex`: `\label{sect:algorithm}`, Algorithm 1 (`\label{alg:semicontMIP}`,
  lines 44–84), indicator score `\eqref{eq:score:indicator}` (lines 92–99), sigmoid scaling
  (lines 100–106), and rounding/bound functions (lines 108–133).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix
open Optimization PaperLib.Optimization

namespace Papers.arxiv_2403_19411

/-! ### 1. Node Bounds, LP Relaxation, and Candidate Set -/

section CandidateSet

/-- Predicate asserting that a real scalar `r` equals an integer `(n : ℝ)` for some `n : ℤ`. -/
def IsIntVal (r : ℝ) : Prop :=
  ∃ n : ℤ, (n : ℝ) = r

lemma isIntVal_def (r : ℝ) : IsIntVal r = (∃ n : ℤ, (n : ℝ) = r) := rfl

@[simp, grind =]
lemma isIntVal_iff {r : ℝ} : IsIntVal r ↔ ∃ n : ℤ, (n : ℝ) = r := Iff.rfl

/-- Every binary scalar `z ∈ {0, 1}` is integer-valued. -/
theorem isIntVal_of_isBinary {z : ℝ} (hz : IsBinary z) : IsIntVal z := by
  rcases (isBinary_iff z).mp hz with rfl | rfl
  · exact ⟨0, Int.cast_zero⟩
  · exact ⟨1, Int.cast_one⟩

/-- Any integer scalar in `[0, 1]` is binary (`0` or `1`). -/
theorem isBinary_of_isIntVal_of_Icc {z : ℝ} (hz : IsIntVal z) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    IsBinary z := by
  rcases hz with ⟨n, rfl⟩
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast h0
  have hn1 : n ≤ 1 := by exact_mod_cast h1
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · simp
  · simp

/-- Tagged index of a candidate variable in Indicator Diving: a binary indicator variable `z_j`,
an integer general variable `x_i`, or a semi-integer variable `y_j`. -/
inductive DivingCandidate (η ν : ℕ) where
  | indVar (j : Fin ν)
  | intXVar (i : Fin η)
  | intYVar (j : Fin ν)
  deriving DecidableEq

/-- Branch-and-bound node variable bounds for `x : Fin η → ℝ`, `y : Fin ν → ℝ`, and binary
indicator variables `z : Fin ν → ℝ`. -/
@[ext] structure NodeBounds (η ν : ℕ) where
  /-- Extended lower bounds for `x`. -/
  lx : Fin η → WithBot ℝ
  /-- Extended upper bounds for `x`. -/
  ux : Fin η → WithTop ℝ
  /-- Extended lower bounds for `y`. -/
  ly : Fin ν → WithBot ℝ
  /-- Extended upper bounds for `y`. -/
  uy : Fin ν → WithTop ℝ
  /-- Lower bounds for the indicator variables `z`. -/
  lz : Fin ν → ℝ
  /-- Upper bounds for the indicator variables `z`. -/
  uz : Fin ν → ℝ

variable {m η ν : ℕ}

/-- Initial root-node variable bounds for `P : SemiContMIP m η ν`: `x` unbounded, `y ≤ P.u`, and
`z ∈ [0, 1]`. -/
def NodeBounds.root (P : SemiContMIP m η ν) : NodeBounds η ν where
  lx := fun _ ↦ ⊥
  ux := fun _ ↦ ⊤
  ly := fun _ ↦ ⊥
  uy := P.u
  lz := fun _ ↦ 0
  uz := fun _ ↦ 1

/-- Indicator variable `z_j` is fixed at node `B` when `B.lz j = B.uz j`. -/
def NodeBounds.IsFixedInd (B : NodeBounds η ν) (j : Fin ν) : Prop :=
  B.lz j = B.uz j

lemma NodeBounds.isFixedInd_def (B : NodeBounds η ν) (j : Fin ν) :
    B.IsFixedInd j = (B.lz j = B.uz j) := rfl

@[simp, grind =]
lemma NodeBounds.isFixedInd_iff {B : NodeBounds η ν} {j : Fin ν} :
    B.IsFixedInd j ↔ B.lz j = B.uz j := Iff.rfl

/-- At the root node, no indicator variable `z_j` is fixed (`0 ≠ 1`). -/
theorem NodeBounds.not_isFixedInd_root (P : SemiContMIP m η ν) (j : Fin ν) :
    ¬ (NodeBounds.root P).IsFixedInd j := by
  simp [NodeBounds.root, isFixedInd_iff]

/-- Node-bound consistency invariant: `0 ≤ lz ≤ uz ≤ 1`, `uy ≤ P.u`, and any fixed indicator
`lz j = uz j` is fixed to `{0, 1}` with `lz j = 0 → uy j ≤ 0`. -/
def NodeBounds.IsValid (P : SemiContMIP m η ν) (B : NodeBounds η ν) : Prop :=
  (∀ j, 0 ≤ B.lz j ∧ B.lz j ≤ B.uz j ∧ B.uz j ≤ 1) ∧
    (∀ j, B.uy j ≤ P.u j) ∧
    (∀ j, B.IsFixedInd j → IsBinary (B.lz j)) ∧
    (∀ j, B.IsFixedInd j → B.lz j = 0 → B.uy j ≤ ((0 : ℝ) : WithTop ℝ))

/-- The root bounds `NodeBounds.root P` are always valid. -/
theorem NodeBounds.root_isValid (P : SemiContMIP m η ν) : (NodeBounds.root P).IsValid P :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one, le_rfl⟩, fun _ ↦ le_rfl,
    fun j h ↦ absurd h (NodeBounds.not_isFixedInd_root P j),
    fun j h _ ↦ absurd h (NodeBounds.not_isFixedInd_root P j)⟩

/-- Feasibility of `(x, y, z)` for the node LP relaxation of `P` under bounds `B`. -/
def SemiContMIP.IsNodeLPRelaxFeasible (P : SemiContMIP m η ν) (B : NodeBounds η ν)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) : Prop :=
  P.IsIndLPRelaxFeasible x y z ∧
    (∀ i, B.lx i ≤ (x i : WithBot ℝ) ∧ (x i : WithTop ℝ) ≤ B.ux i) ∧
    (∀ j, B.ly j ≤ (y j : WithBot ℝ) ∧ (y j : WithTop ℝ) ≤ B.uy j) ∧
    (∀ j, B.lz j ≤ z j ∧ z j ≤ B.uz j)

/-- At `NodeBounds.root P`, node LP relaxation feasibility coincides with
`P.IsIndLPRelaxFeasible`. -/
theorem SemiContMIP.isNodeLPRelaxFeasible_root_iff (P : SemiContMIP m η ν)
    (x : Fin η → ℝ) (y z : Fin ν → ℝ) :
    P.IsNodeLPRelaxFeasible (NodeBounds.root P) x y z ↔ P.IsIndLPRelaxFeasible x y z := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ ↦ ⟨bot_le, le_top⟩,
    fun j ↦ ⟨bot_le, (satisfiesSemiContIndLPRelax_iff.mp (h.2 j)).2.2.2⟩,
    fun j ↦ ⟨(satisfiesSemiContIndLPRelax_iff.mp (h.2 j)).1,
      (satisfiesSemiContIndLPRelax_iff.mp (h.2 j)).2.1⟩⟩⟩

/-- Candidate set `K` in Algorithm 1: union of unfixed integer indicator variables violating
`z_j = 0 → y_j ≤ 0`, fractional `x_i` (`i ∈ P.intX`), fractional `y_j` (`j ∈ P.intY`), and
fractional indicator variables `z_j`. -/
def candidateSet (P : SemiContMIP m η ν) (B : NodeBounds η ν)
    (xHat : Fin η → ℝ) (yHat zHat : Fin ν → ℝ) : Set (DivingCandidate η ν) :=
  {κ | ∃ j : Fin ν, κ = .indVar j ∧ IsIntVal (zHat j) ∧ ¬ B.IsFixedInd j ∧
      ¬ (zHat j = 0 → yHat j ≤ 0)} ∪
    {κ | ∃ i : Fin η, κ = .intXVar i ∧ i ∈ P.intX ∧ ¬ IsIntVal (xHat i)} ∪
    {κ | ∃ j : Fin ν, κ = .intYVar j ∧ j ∈ P.intY ∧ ¬ IsIntVal (yHat j)} ∪
    {κ | ∃ j : Fin ν, κ = .indVar j ∧ ¬ IsIntVal (zHat j)}

lemma candidateSet_def (P : SemiContMIP m η ν) (B : NodeBounds η ν)
    (xHat : Fin η → ℝ) (yHat zHat : Fin ν → ℝ) :
    candidateSet P B xHat yHat zHat =
      {κ | ∃ j : Fin ν, κ = .indVar j ∧ IsIntVal (zHat j) ∧ ¬ B.IsFixedInd j ∧
          ¬ (zHat j = 0 → yHat j ≤ 0)} ∪
        {κ | ∃ i : Fin η, κ = .intXVar i ∧ i ∈ P.intX ∧ ¬ IsIntVal (xHat i)} ∪
        {κ | ∃ j : Fin ν, κ = .intYVar j ∧ j ∈ P.intY ∧ ¬ IsIntVal (yHat j)} ∪
        {κ | ∃ j : Fin ν, κ = .indVar j ∧ ¬ IsIntVal (zHat j)} := rfl

/-- Membership characterization for an indicator candidate `.indVar j` in `candidateSet`. -/
@[simp, grind =]
theorem mem_candidateSet_indVar_iff {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    {xHat : Fin η → ℝ} {yHat zHat : Fin ν → ℝ} {j : Fin ν} :
    DivingCandidate.indVar j ∈ candidateSet P B xHat yHat zHat ↔
      ¬ IsIntVal (zHat j) ∨ (¬ B.IsFixedInd j ∧ ¬ (zHat j = 0 → yHat j ≤ 0)) := by
  simp only [candidateSet_def, Set.mem_union, Set.mem_ofPred_eq, DivingCandidate.indVar.injEq,
    reduceCtorEq, false_and, exists_false, or_false]
  constructor
  · rintro ((⟨j', rfl, hint, hunf, hviol⟩) | ⟨j', rfl, hnint⟩)
    · exact Or.inr ⟨hunf, hviol⟩
    · exact Or.inl hnint
  · rintro (hnint | ⟨hunf, hviol⟩)
    · exact Or.inr ⟨j, rfl, hnint⟩
    · by_cases hint : IsIntVal (zHat j)
      · exact Or.inl ⟨j, rfl, hint, hunf, hviol⟩
      · exact Or.inr ⟨j, rfl, hint⟩

/-- Membership characterization for an integer `x` candidate `.intXVar i` in `candidateSet`. -/
@[simp, grind =]
theorem mem_candidateSet_intXVar_iff {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    {xHat : Fin η → ℝ} {yHat zHat : Fin ν → ℝ} {i : Fin η} :
    DivingCandidate.intXVar i ∈ candidateSet P B xHat yHat zHat ↔
      i ∈ P.intX ∧ ¬ IsIntVal (xHat i) := by
  simp [candidateSet_def]

/-- Membership characterization for a semi-integer `y` candidate `.intYVar j` in `candidateSet`. -/
@[simp, grind =]
theorem mem_candidateSet_intYVar_iff {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    {xHat : Fin η → ℝ} {yHat zHat : Fin ν → ℝ} {j : Fin ν} :
    DivingCandidate.intYVar j ∈ candidateSet P B xHat yHat zHat ↔
      j ∈ P.intY ∧ ¬ IsIntVal (yHat j) := by
  simp [candidateSet_def]

/-- Fundamental termination-feasibility equivalence for Algorithm 1: at any valid node LP solution
`(xHat, yHat, zHat)`, the candidate set `K` is empty if and only if `(xHat, yHat, zHat)` is
feasible for the indicator-constrained MIP `(6)`. -/
theorem candidateSet_eq_empty_iff_isIndFeasible {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    {xHat : Fin η → ℝ} {yHat zHat : Fin ν → ℝ}
    (hB : B.IsValid P) (hLP : P.IsNodeLPRelaxFeasible B xHat yHat zHat) :
    candidateSet P B xHat yHat zHat = ∅ ↔ P.IsIndFeasible xHat yHat zHat := by
  rw [Set.eq_empty_iff_forall_notMem, SemiContMIP.isIndFeasible_iff]
  constructor
  · intro hempty
    refine ⟨hLP.1.1, fun j ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hindNot := hempty (.indVar j)
      rw [mem_candidateSet_indVar_iff, not_or, not_not, not_and_or, not_not, not_not] at hindNot
      obtain ⟨hintZ, hfixOrImp⟩ := hindNot
      obtain ⟨hz0, hz1, hsz, hyu⟩ := satisfiesSemiContIndLPRelax_iff.mp (hLP.1.2 j)
      rw [satisfiesSemiContInd_iff]
      refine ⟨isBinary_of_isIntVal_of_Icc hintZ hz0 hz1, ?_, hsz, hyu⟩
      rcases hfixOrImp with hfix | himp
      · intro hz0_eq
        have hfix_val : B.lz j = 0 := by
          have hle1 : B.lz j ≤ 0 := hz0_eq ▸ (hLP.2.2.2 j).1
          have hle2 : 0 ≤ B.lz j := (hB.1 j).1
          linarith
        have huy0 : B.uy j ≤ ((0 : ℝ) : WithTop ℝ) := hB.2.2.2 j hfix hfix_val
        exact WithTop.coe_le_coe.mp ((hLP.2.2.1 j).2.trans huy0)
      · exact himp
    · have hxNot := hempty (.intXVar i)
      rw [mem_candidateSet_intXVar_iff, not_and_or, not_not] at hxNot
      exact hxNot.resolve_left (fun hni ↦ hni hi)
    · have hyNot := hempty (.intYVar j)
      rw [mem_candidateSet_intYVar_iff, not_and_or, not_not] at hyNot
      exact hyNot.resolve_left (fun hnj ↦ hnj hj)
  · rintro ⟨_, hind, hintX, hintY⟩ κ
    cases κ with
    | indVar j =>
      rw [mem_candidateSet_indVar_iff, not_or, not_not, not_and_or, not_not, not_not]
      obtain ⟨hzbin, himp, _, _⟩ := satisfiesSemiContInd_iff.mp (hind j)
      exact ⟨isIntVal_of_isBinary hzbin, Or.inr himp⟩
    | intXVar i =>
      rw [mem_candidateSet_intXVar_iff, not_and_or, not_not]
      by_cases hi : i ∈ P.intX
      · exact Or.inr (hintX i hi)
      · exact Or.inl hi
    | intYVar j =>
      rw [mem_candidateSet_intYVar_iff, not_and_or, not_not]
      by_cases hj : j ∈ P.intY
      · exact Or.inr (hintY j hj)
      · exact Or.inl hj

/-- At the root node, `candidateSet = ∅` on an LP solution characterizes `P.IsIndFeasible`. -/
theorem candidateSet_root_eq_empty_iff_isIndFeasible {P : SemiContMIP m η ν}
    {xHat : Fin η → ℝ} {yHat zHat : Fin ν → ℝ}
    (hLP : P.IsIndLPRelaxFeasible xHat yHat zHat) :
    candidateSet P (NodeBounds.root P) xHat yHat zHat = ∅ ↔
      P.IsIndFeasible xHat yHat zHat :=
  candidateSet_eq_empty_iff_isIndFeasible (NodeBounds.root_isValid P)
    ((P.isNodeLPRelaxFeasible_root_iff xHat yHat zHat).mpr hLP)

end CandidateSet

/-! ### 2. Score Function, Sigmoid Scaling, Rounding Direction, and Bound Value -/

section ScoreAndRounding

variable {m η ν : ℕ}

/-- Rounding direction returned by `σ : K → {up, down}` in Indicator Diving. -/
inductive RoundingDir where
  | up
  | down
  deriving DecidableEq

/-- Indicator diving score function `ψ(κ)` for an indicator candidate `z_j` (Eq. `(7)`):
`-1` if `yHat j ∈ {0} ∪ [s_j, u_j]`, and `100 * (s_j - yHat j) / s_j` otherwise. -/
noncomputable def indScore (s : Fin ν → ℝ) (u : Fin ν → WithTop ℝ)
    (yHat : Fin ν → ℝ) (j : Fin ν) : ℝ := by
  classical
  exact if yHat j ∈ semiContDomain (s j) (u j) then -1 else 100 * (s j - yHat j) / s j

lemma indScore_def (s : Fin ν → ℝ) (u : Fin ν → WithTop ℝ) (yHat : Fin ν → ℝ) (j : Fin ν) :
    indScore s u yHat j = by
      classical
      exact if yHat j ∈ semiContDomain (s j) (u j) then -1 else 100 * (s j - yHat j) / s j := by
  classical
  rfl

/-- When `yHat j` already belongs to `semiContDomain (s j) (u j)`, `indScore` equals `-1`. -/
@[simp]
theorem indScore_eq_neg_one_of_mem {s : Fin ν → ℝ} {u : Fin ν → WithTop ℝ}
    {yHat : Fin ν → ℝ} {j : Fin ν} (hy : yHat j ∈ semiContDomain (s j) (u j)) :
    indScore s u yHat j = -1 := by
  classical
  simp [indScore_def, hy]

/-- When `0 < s j` and `yHat j ∈ (0, s j)` lies strictly inside the prohibited gap, `indScore`
evaluates to `100 * (s j - yHat j) / s j` and lies strictly in `(0, 100)`. -/
theorem indScore_pos_of_Ioo {s : Fin ν → ℝ} {u : Fin ν → WithTop ℝ}
    {yHat : Fin ν → ℝ} {j : Fin ν} (hs : 0 < s j) (hy0 : 0 < yHat j) (hys : yHat j < s j) :
    indScore s u yHat j = 100 * (s j - yHat j) / s j ∧
      0 < indScore s u yHat j ∧ indScore s u yHat j < 100 := by
  classical
  have hnot : yHat j ∉ semiContDomain (s j) (u j) := not_mem_semiContDomain_of_Ioo hy0 hys
  have heq : indScore s u yHat j = 100 * (s j - yHat j) / s j := by simp [indScore_def, hnot]
  rw [heq]
  refine ⟨rfl, div_pos (mul_pos (by norm_num) (sub_pos.mpr hys)) hs, ?_⟩
  rw [div_lt_iff₀ hs]
  nlinarith

/-- On the prohibited gap `(0, s j)`, `indScore` is strictly decreasing in `yHat j`: values closer
to `0` (larger relative violation `(s_j - y_j) / s_j`) receive strictly higher scores. -/
theorem indScore_strictAnti_on_Ioo {s : Fin ν → ℝ} {u : Fin ν → WithTop ℝ}
    {y₁ y₂ : Fin ν → ℝ} {j : Fin ν} (hs : 0 < s j)
    (hy₁0 : 0 < y₁ j) (hy₁s : y₁ j < s j) (hy₂0 : 0 < y₂ j) (hy₂s : y₂ j < s j)
    (hlt : y₁ j < y₂ j) :
    indScore s u y₂ j < indScore s u y₁ j := by
  rw [(indScore_pos_of_Ioo hs hy₂0 hy₂s).1, (indScore_pos_of_Ioo hs hy₁0 hy₁s).1]
  exact div_lt_div_of_pos_right (by linarith) hs

/-- Order-preserving sigmoid scaling mapping `ℝ` onto `(-300, -100)` so all non-indicator
candidates receive scores strictly below `-1`. -/
noncomputable def sigmoidScale (t : ℝ) : ℝ :=
  -300 + 200 / (1 + Real.exp (-t))

lemma sigmoidScale_def (t : ℝ) : sigmoidScale t = -300 + 200 / (1 + Real.exp (-t)) := rfl

/-- `sigmoidScale t` always lies in the open interval `(-300, -100)`. -/
theorem sigmoidScale_mem_Ioo (t : ℝ) : sigmoidScale t ∈ Set.Ioo (-300) (-100) := by
  have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hden : 1 < 1 + Real.exp (-t) := by linarith
  have hden_pos : 0 < 1 + Real.exp (-t) := by linarith
  refine ⟨?_, ?_⟩
  · rw [sigmoidScale_def]
    have hpos : 0 < 200 / (1 + Real.exp (-t)) := div_pos (by norm_num) hden_pos
    linarith
  · rw [sigmoidScale_def]
    have hlt : 200 / (1 + Real.exp (-t)) < 200 := by
      rw [div_lt_iff₀ hden_pos]
      linarith
    linarith

/-- Every sigmoid-scaled score satisfies `sigmoidScale t < -1`. -/
theorem sigmoidScale_lt_neg_one (t : ℝ) : sigmoidScale t < -1 :=
  lt_trans (sigmoidScale_mem_Ioo t).2 (by norm_num)

/-- `sigmoidScale` is strictly monotone on `ℝ`, preserving the relative ordering of base diving
scores. -/
theorem strictMono_sigmoidScale : StrictMono sigmoidScale := by
  intro a b hab
  rw [sigmoidScale_def, sigmoidScale_def]
  have hexp : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  have hden_pos : 0 < 1 + Real.exp (-b) := by linarith [Real.exp_pos (-b)]
  have hdiv : 200 / (1 + Real.exp (-a)) < 200 / (1 + Real.exp (-b)) :=
    div_lt_div_of_pos_left (by norm_num) hden_pos (by linarith)
  linarith

/-- Combined Indicator Diving score function `ψ : DivingCandidate η ν → ℝ`: uses `indScore` on
indicator variables `.indVar j` and `sigmoidScale (baseScore κ)` on other integer variables. -/
noncomputable def divingScore (P : SemiContMIP m η ν) (yHat : Fin ν → ℝ)
    (baseScore : DivingCandidate η ν → ℝ) : DivingCandidate η ν → ℝ
  | .indVar j => indScore P.s P.u yHat j
  | κ => sigmoidScale (baseScore κ)

/-- Every indicator candidate at an LP-feasible point (`0 ≤ yHat j` and `yHat j ≤ u j`)
with `0 < P.s j` has score at least `-1`. -/
theorem neg_one_le_indScore {s : Fin ν → ℝ} {u : Fin ν → WithTop ℝ}
    {yHat : Fin ν → ℝ} {j : Fin ν}
    (hs : 0 < s j) (hy0 : 0 ≤ yHat j) (hyu : (yHat j : WithTop ℝ) ≤ u j) :
    -1 ≤ indScore s u yHat j := by
  by_cases hmem : yHat j ∈ semiContDomain (s j) (u j)
  · rw [indScore_eq_neg_one_of_mem hmem]
  · have hnot0 : yHat j ≠ 0 := fun h0 ↦ hmem (h0 ▸ zero_mem_semiContDomain (s j) (u j))
    have hy_pos : 0 < yHat j := lt_of_le_of_ne hy0 hnot0.symm
    have hys : yHat j < s j := by
      by_contra hge
      push Not at hge
      exact hmem (mem_semiContDomain_of_le hge hyu)
    exact le_trans (by norm_num) (indScore_pos_of_Ioo hs hy_pos hys).2.1.le

/-- Priority tier separation: any integer `x_i` candidate has strictly lower score than any
indicator candidate `z_j` at an LP-feasible point (`0 ≤ yHat j` and `yHat j ≤ P.u j`). -/
theorem divingScore_intXVar_lt_indScore (P : SemiContMIP m η ν) (yHat : Fin ν → ℝ)
    (baseScore : DivingCandidate η ν → ℝ) {j : Fin ν}
    (hs : 0 < P.s j) (hy0 : 0 ≤ yHat j) (hyu : (yHat j : WithTop ℝ) ≤ P.u j) (i : Fin η) :
    divingScore P yHat baseScore (.intXVar i) < divingScore P yHat baseScore (.indVar j) :=
  lt_of_lt_of_le (sigmoidScale_lt_neg_one _) (neg_one_le_indScore hs hy0 hyu)

/-- Priority tier separation: any semi-integer `y_{j'}` candidate has strictly lower score than any
indicator candidate `z_j` at an LP-feasible point (`0 ≤ yHat j` and `yHat j ≤ P.u j`). -/
theorem divingScore_intYVar_lt_indScore (P : SemiContMIP m η ν) (yHat : Fin ν → ℝ)
    (baseScore : DivingCandidate η ν → ℝ) {j : Fin ν}
    (hs : 0 < P.s j) (hy0 : 0 ≤ yHat j) (hyu : (yHat j : WithTop ℝ) ≤ P.u j) (j' : Fin ν) :
    divingScore P yHat baseScore (.intYVar j') < divingScore P yHat baseScore (.indVar j) :=
  lt_of_lt_of_le (sigmoidScale_lt_neg_one _) (neg_one_le_indScore hs hy0 hyu)

/-- Priority tier separation among indicators: an indicator `z_{j₁}` whose semi-continuous variable
lies in `(0, s_{j₁})` has strictly higher score than an indicator `z_{j₂}` whose variable already
lies in `semiContDomain (s_{j₂}) (u_{j₂})`. -/
theorem divingScore_violated_ind_gt_satisfied_ind (P : SemiContMIP m η ν) (yHat : Fin ν → ℝ)
    (baseScore : DivingCandidate η ν → ℝ) {j₁ j₂ : Fin ν}
    (hs₁ : 0 < P.s j₁) (hy₁0 : 0 < yHat j₁) (hy₁s : yHat j₁ < P.s j₁)
    (hy₂ : yHat j₂ ∈ semiContDomain (P.s j₂) (P.u j₂)) :
    divingScore P yHat baseScore (.indVar j₂) < divingScore P yHat baseScore (.indVar j₁) := by
  dsimp only [divingScore]
  rw [indScore_eq_neg_one_of_mem hy₂]
  exact lt_trans (by norm_num) (indScore_pos_of_Ioo hs₁ hy₁0 hy₁s).2.1

/-- Indicator rounding function `σ(κ)` (Eq. `(8)`): `.up` iff `yHat j ≥ 0.5 * s_j`. -/
noncomputable def indRound (s : Fin ν → ℝ) (yHat : Fin ν → ℝ) (j : Fin ν) : RoundingDir :=
  if (1 / 2 : ℝ) * s j ≤ yHat j then .up else .down

/-- Indicator bound-value function `β(κ)` (Eq. `(9)`): `1` iff `yHat j ≥ 0.5 * s_j`, else `0`. -/
noncomputable def indBound (s : Fin ν → ℝ) (yHat : Fin ν → ℝ) (j : Fin ν) : ℝ :=
  if (1 / 2 : ℝ) * s j ≤ yHat j then 1 else 0

@[simp]
theorem indBound_eq_one_iff {s : Fin ν → ℝ} {yHat : Fin ν → ℝ} {j : Fin ν} :
    indBound s yHat j = 1 ↔ (1 / 2 : ℝ) * s j ≤ yHat j := by
  simp [indBound]

@[simp]
theorem indBound_eq_zero_iff {s : Fin ν → ℝ} {yHat : Fin ν → ℝ} {j : Fin ν} :
    indBound s yHat j = 0 ↔ yHat j < (1 / 2 : ℝ) * s j := by
  simp [indBound]

/-- `indBound` always returns a binary scalar in `{0, 1}`. -/
theorem isBinary_indBound (s : Fin ν → ℝ) (yHat : Fin ν → ℝ) (j : Fin ν) :
    IsBinary (indBound s yHat j) := by
  dsimp only [indBound]
  split_ifs <;> [exact isBinary_one; exact isBinary_zero]

/-- Combined rounding direction `σ : DivingCandidate η ν → RoundingDir`. -/
noncomputable def divingRound (P : SemiContMIP m η ν) (yHat : Fin ν → ℝ)
    (baseRound : DivingCandidate η ν → RoundingDir) : DivingCandidate η ν → RoundingDir
  | .indVar j => indRound P.s yHat j
  | κ => baseRound κ

/-- Combined bound value `β : DivingCandidate η ν → ℝ` (Eq. `(9)` and lines 130–132). -/
noncomputable def divingBound (P : SemiContMIP m η ν) (xHat : Fin η → ℝ) (yHat : Fin ν → ℝ)
    (baseRound : DivingCandidate η ν → RoundingDir) : DivingCandidate η ν → ℝ
  | .indVar j => indBound P.s yHat j
  | .intXVar i =>
    match baseRound (.intXVar i) with
    | .up => (Int.ceil (xHat i) : ℝ)
    | .down => (Int.floor (xHat i) : ℝ)
  | .intYVar j =>
    match baseRound (.intYVar j) with
    | .up => (Int.ceil (yHat j) : ℝ)
    | .down => (Int.floor (yHat j) : ℝ)

end ScoreAndRounding

/-! ### 3. Bound Updates, Boundedness-Independence, Soundness, and Benchmark Trace -/

section AlgorithmExecution

variable {m η ν : ℕ}

/-- Fix indicator variable `z_j` to `1` (`round = .up`) and tighten `y_j ≥ s_j`. -/
def NodeBounds.fixIndUp (P : SemiContMIP m η ν) (B : NodeBounds η ν) (j : Fin ν) :
    NodeBounds η ν where
  lx := B.lx
  ux := B.ux
  ly := Function.update B.ly j (max (B.ly j) ((P.s j : ℝ) : WithBot ℝ))
  uy := B.uy
  lz := Function.update B.lz j 1
  uz := Function.update B.uz j 1

/-- Fix indicator variable `z_j` to `0` (`round = .down`) and enforce `y_j ≤ 0`. -/
def NodeBounds.fixIndDown (B : NodeBounds η ν) (j : Fin ν) : NodeBounds η ν where
  lx := B.lx
  ux := B.ux
  ly := B.ly
  uy := Function.update B.uy j (min (B.uy j) ((0 : ℝ) : WithTop ℝ))
  lz := Function.update B.lz j 0
  uz := Function.update B.uz j 0

/-- Apply the diving bound update for candidate `κ` according to `divingRound` and `divingBound`
(Algorithm 1, lines 66–72). -/
noncomputable def applyBoundUpdate (P : SemiContMIP m η ν) (B : NodeBounds η ν)
    (xHat : Fin η → ℝ) (yHat : Fin ν → ℝ)
    (baseRound : DivingCandidate η ν → RoundingDir) : DivingCandidate η ν → NodeBounds η ν
  | .indVar j =>
    match indRound P.s yHat j with
    | .up => B.fixIndUp P j
    | .down => B.fixIndDown j
  | .intXVar i =>
    match baseRound (.intXVar i) with
    | .up =>
      { B with lx := Function.update B.lx i (max (B.lx i) ((Int.ceil (xHat i) : ℝ) : WithBot ℝ)) }
    | .down =>
      { B with ux := Function.update B.ux i (min (B.ux i) ((Int.floor (xHat i) : ℝ) : WithTop ℝ)) }
  | .intYVar j =>
    match baseRound (.intYVar j) with
    | .up =>
      { B with ly := Function.update B.ly j (max (B.ly j) ((Int.ceil (yHat j) : ℝ) : WithBot ℝ)) }
    | .down =>
      { B with uy := Function.update B.uy j (min (B.uy j) ((Int.floor (yHat j) : ℝ) : WithTop ℝ)) }

/-- Opposite-direction bound update used when backtracking on an infeasible branch (line 86). -/
noncomputable def applyOppositeBoundUpdate (P : SemiContMIP m η ν) (B : NodeBounds η ν)
    (xHat : Fin η → ℝ) (yHat : Fin ν → ℝ)
    (baseRound : DivingCandidate η ν → RoundingDir) : DivingCandidate η ν → NodeBounds η ν
  | .indVar j =>
    match indRound P.s yHat j with
    | .up => B.fixIndDown j
    | .down => B.fixIndUp P j
  | .intXVar i =>
    match baseRound (.intXVar i) with
    | .up =>
      { B with ux := Function.update B.ux i (min (B.ux i) ((Int.floor (xHat i) : ℝ) : WithTop ℝ)) }
    | .down =>
      { B with lx := Function.update B.lx i (max (B.lx i) ((Int.ceil (xHat i) : ℝ) : WithBot ℝ)) }
  | .intYVar j =>
    match baseRound (.intYVar j) with
    | .up =>
      { B with uy := Function.update B.uy j (min (B.uy j) ((Int.floor (yHat j) : ℝ) : WithTop ℝ)) }
    | .down =>
      { B with ly := Function.update B.ly j (max (B.ly j) ((Int.ceil (yHat j) : ℝ) : WithBot ℝ)) }

/-- `NodeBounds.fixIndUp` preserves `NodeBounds.IsValid P` and fixes indicator `j`. -/
theorem NodeBounds.fixIndUp_isValid {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    (hB : B.IsValid P) (j : Fin ν) :
    (B.fixIndUp P j).IsValid P ∧ (B.fixIndUp P j).IsFixedInd j := by
  refine ⟨⟨fun k ↦ ?_, fun k ↦ hB.2.1 k, fun k hfix ↦ ?_, fun k hfix h0 ↦ ?_⟩, ?_⟩
  · by_cases hkj : k = j
    · subst hkj; simp [NodeBounds.fixIndUp]
    · simp [NodeBounds.fixIndUp, hkj, hB.1 k]
  · by_cases hkj : k = j
    · subst hkj; simp [NodeBounds.fixIndUp]
    · simp only [NodeBounds.fixIndUp, isFixedInd_iff, Function.update_of_ne hkj] at hfix ⊢
      exact hB.2.2.1 k hfix
  · by_cases hkj : k = j
    · subst hkj; simp [NodeBounds.fixIndUp] at h0
    · simp only [NodeBounds.fixIndUp, isFixedInd_iff, Function.update_of_ne hkj] at hfix h0 ⊢
      exact hB.2.2.2 k hfix h0
  · simp [NodeBounds.fixIndUp, isFixedInd_iff]

/-- `NodeBounds.fixIndDown` preserves `NodeBounds.IsValid P` and fixes indicator `j`. -/
theorem NodeBounds.fixIndDown_isValid {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    (hB : B.IsValid P) (j : Fin ν) :
    (B.fixIndDown j).IsValid P ∧ (B.fixIndDown j).IsFixedInd j := by
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_, fun k hfix ↦ ?_, fun k hfix h0 ↦ ?_⟩, ?_⟩
  · by_cases hkj : k = j
    · subst hkj; simp [NodeBounds.fixIndDown]
    · simp [NodeBounds.fixIndDown, hkj, hB.1 k]
  · by_cases hkj : k = j
    · subst hkj
      simp only [NodeBounds.fixIndDown, Function.update_self]
      exact le_trans (min_le_left _ _) (hB.2.1 k)
    · simp [NodeBounds.fixIndDown, hkj, hB.2.1 k]
  · by_cases hkj : k = j
    · subst hkj; simp [NodeBounds.fixIndDown]
    · simp only [NodeBounds.fixIndDown, isFixedInd_iff, Function.update_of_ne hkj] at hfix ⊢
      exact hB.2.2.1 k hfix
  · by_cases hkj : k = j
    · subst hkj
      simp only [NodeBounds.fixIndDown, Function.update_self]
      exact min_le_right _ _
    · simp only [NodeBounds.fixIndDown, isFixedInd_iff, Function.update_of_ne hkj] at hfix h0 ⊢
      exact hB.2.2.2 k hfix h0
  · simp [NodeBounds.fixIndDown, isFixedInd_iff]

/-- Every forward bound update `applyBoundUpdate` preserves `NodeBounds.IsValid P`. -/
theorem applyBoundUpdate_isValid {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    (hB : B.IsValid P) (xHat : Fin η → ℝ) (yHat : Fin ν → ℝ)
    (baseRound : DivingCandidate η ν → RoundingDir) (κ : DivingCandidate η ν) :
    (applyBoundUpdate P B xHat yHat baseRound κ).IsValid P := by
  cases κ with
  | indVar j =>
    dsimp only [applyBoundUpdate]
    cases indRound P.s yHat j
    · exact (B.fixIndUp_isValid hB j).1
    · exact (B.fixIndDown_isValid hB j).1
  | intXVar i =>
    dsimp only [applyBoundUpdate]
    cases baseRound (.intXVar i) <;> exact hB
  | intYVar j =>
    dsimp only [applyBoundUpdate]
    cases baseRound (.intYVar j)
    · exact hB
    · dsimp only
      refine ⟨hB.1, fun k ↦ ?_, hB.2.2.1, fun k hfix h0 ↦ ?_⟩
      · by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]; exact le_trans (min_le_left _ _) (hB.2.1 k)
        · simp [hkj, hB.2.1 k]
      · by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]
          exact le_trans (min_le_left _ _) (hB.2.2.2 k hfix h0)
        · simp only [Function.update_of_ne hkj]; exact hB.2.2.2 k hfix h0

/-- Every opposite-direction bound update `applyOppositeBoundUpdate` preserves
`NodeBounds.IsValid P`. -/
theorem applyOppositeBoundUpdate_isValid {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    (hB : B.IsValid P) (xHat : Fin η → ℝ) (yHat : Fin ν → ℝ)
    (baseRound : DivingCandidate η ν → RoundingDir) (κ : DivingCandidate η ν) :
    (applyOppositeBoundUpdate P B xHat yHat baseRound κ).IsValid P := by
  cases κ with
  | indVar j =>
    dsimp only [applyOppositeBoundUpdate]
    cases indRound P.s yHat j
    · exact (B.fixIndDown_isValid hB j).1
    · exact (B.fixIndUp_isValid hB j).1
  | intXVar i =>
    dsimp only [applyOppositeBoundUpdate]
    cases baseRound (.intXVar i) <;> exact hB
  | intYVar j =>
    dsimp only [applyOppositeBoundUpdate]
    cases baseRound (.intYVar j)
    · dsimp only
      refine ⟨hB.1, fun k ↦ ?_, hB.2.2.1, fun k hfix h0 ↦ ?_⟩
      · by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]; exact le_trans (min_le_left _ _) (hB.2.1 k)
        · simp [hkj, hB.2.1 k]
      · by_cases hkj : k = j
        · subst hkj; simp only [Function.update_self]
          exact le_trans (min_le_left _ _) (hB.2.2.2 k hfix h0)
        · simp only [Function.update_of_ne hkj]; exact hB.2.2.2 k hfix h0
    · exact hB

/-- Fixing an indicator variable `.indVar j` permanently marks `z_j` as fixed. -/
theorem isFixedInd_applyBoundUpdate_indVar (P : SemiContMIP m η ν) (B : NodeBounds η ν)
    (xHat : Fin η → ℝ) (yHat : Fin ν → ℝ)
    (baseRound : DivingCandidate η ν → RoundingDir) (j : Fin ν) :
    (applyBoundUpdate P B xHat yHat baseRound (.indVar j)).IsFixedInd j := by
  dsimp only [applyBoundUpdate]
  cases indRound P.s yHat j <;> simp [NodeBounds.fixIndUp, NodeBounds.fixIndDown,
    NodeBounds.isFixedInd_iff]

/-- Once indicator `z_j` is fixed at a valid node `B`, `.indVar j` can never belong to
`candidateSet` at any node LP solution `(x', y', z')`. -/
theorem not_mem_candidateSet_indVar_of_isFixedInd {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    {x' : Fin η → ℝ} {y' z' : Fin ν → ℝ} {j : Fin ν}
    (hB : B.IsValid P) (hfix : B.IsFixedInd j) (hLP : P.IsNodeLPRelaxFeasible B x' y' z') :
    DivingCandidate.indVar j ∉ candidateSet P B x' y' z' := by
  rw [mem_candidateSet_indVar_iff, not_or, not_not, not_and_or, not_not]
  have hz_eq : z' j = B.lz j := by
    have h1 := (hLP.2.2.2 j).1
    have h2 : z' j ≤ B.lz j := hfix ▸ (hLP.2.2.2 j).2
    linarith
  exact ⟨hz_eq ▸ isIntVal_of_isBinary (hB.2.2.1 j hfix), Or.inl hfix⟩

/-- Number of unfixed indicator variables at node `B`. -/
noncomputable def unfixedIndCount (B : NodeBounds η ν) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin ν ↦ ¬ B.IsFixedInd j).card

/-- Fixing an unfixed indicator variable `.indVar j` strictly decreases `unfixedIndCount`. -/
theorem unfixedIndCount_lt_of_applyBoundUpdate_indVar {P : SemiContMIP m η ν} {B : NodeBounds η ν}
    (xHat : Fin η → ℝ) (yHat : Fin ν → ℝ)
    (baseRound : DivingCandidate η ν → RoundingDir) {j : Fin ν} (hunf : ¬ B.IsFixedInd j) :
    unfixedIndCount (applyBoundUpdate P B xHat yHat baseRound (.indVar j)) <
      unfixedIndCount B := by
  classical
  dsimp only [unfixedIndCount]
  refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    intro hfixB
    apply hk
    by_cases hkj : k = j
    · subst hkj
      exact isFixedInd_applyBoundUpdate_indVar P B xHat yHat baseRound k
    · dsimp only [applyBoundUpdate]
      cases indRound P.s yHat j <;>
        · simp only [NodeBounds.fixIndUp, NodeBounds.fixIndDown, NodeBounds.isFixedInd_iff,
            Function.update_of_ne hkj]
          exact NodeBounds.isFixedInd_iff.mp hfixB
  · have hj_mem : j ∈ Finset.univ.filter (fun k : Fin ν ↦ ¬ B.IsFixedInd k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hunf⟩
    have hj_mem' := hsub hj_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem'
    exact hj_mem' (isFixedInd_applyBoundUpdate_indVar P B xHat yHat baseRound j)

/-- **Boundedness-independence theorem**: replacing finite upper bounds `P.u` by infinite upper
bounds `P'.u = ⊤` (or any larger upper bounds `P'.u` with `(yHat j : WithTop ℝ) ≤ P.u j` and
`(yHat j : WithTop ℝ) ≤ P'.u j`) leaves the candidate set `K`, score function `ψ`, rounding
direction `σ`, and bound value `β` completely identical. -/
theorem boundedness_independence {P P' : SemiContMIP m η ν} (B : NodeBounds η ν)
    (xHat : Fin η → ℝ) (yHat zHat : Fin ν → ℝ)
    (baseScore : DivingCandidate η ν → ℝ) (baseRound : DivingCandidate η ν → RoundingDir)
    (hs : P.s = P'.s) (hintX : P.intX = P'.intX) (hintY : P.intY = P'.intY)
    (hu : ∀ j, (yHat j : WithTop ℝ) ≤ P.u j) (hu' : ∀ j, (yHat j : WithTop ℝ) ≤ P'.u j) :
    candidateSet P B xHat yHat zHat = candidateSet P' B xHat yHat zHat ∧
      divingScore P yHat baseScore = divingScore P' yHat baseScore ∧
      divingRound P yHat baseRound = divingRound P' yHat baseRound ∧
      divingBound P xHat yHat baseRound = divingBound P' xHat yHat baseRound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [candidateSet_def, hintX, hintY]
  · ext κ
    cases κ with
    | indVar j =>
      simp only [divingScore, indScore_def, hs]
      have hdom : yHat j ∈ semiContDomain (P'.s j) (P.u j) ↔
          yHat j ∈ semiContDomain (P'.s j) (P'.u j) := by
        simp [mem_semiContDomain_iff, hu j, hu' j]
      by_cases h : yHat j ∈ semiContDomain (P'.s j) (P.u j)
      · have h' := hdom.mp h; simp [h, h']
      · have h' : yHat j ∉ semiContDomain (P'.s j) (P'.u j) := fun hm ↦ h (hdom.mpr hm)
        simp [h, h']
    | intXVar _ => rfl
    | intYVar _ => rfl
  · ext κ; cases κ <;> simp [divingRound, indRound, hs]
  · ext κ; cases κ <;> simp [divingBound, indBound, hs]

/-- Operational fuel-bounded execution of Indicator Diving (Algorithm 1): at each step, if `K = ∅`
it returns `some (xHat, yHat, zHat)`; otherwise it picks `κ = selectCand P B xHat yHat zHat`,
applies `applyBoundUpdate`, re-solves the LP via `solveLP`, and backtracks to
`applyOppositeBoundUpdate` if the primary branch is LP-infeasible. -/
noncomputable def runIndicatorDiving (P : SemiContMIP m η ν)
    (selectCand : SemiContMIP m η ν → NodeBounds η ν →
      (Fin η → ℝ) → (Fin ν → ℝ) → (Fin ν → ℝ) → DivingCandidate η ν)
    (baseRound : DivingCandidate η ν → RoundingDir)
    (solveLP : NodeBounds η ν → Option ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))) :
    ℕ → NodeBounds η ν → (Fin η → ℝ) → (Fin ν → ℝ) → (Fin ν → ℝ) →
      Option ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))
  | 0, B, xHat, yHat, zHat =>
    by
      classical
      exact if candidateSet P B xHat yHat zHat = ∅ then some (xHat, yHat, zHat) else none
  | fuel + 1, B, xHat, yHat, zHat =>
    by
      classical
      exact if candidateSet P B xHat yHat zHat = ∅ then some (xHat, yHat, zHat)
      else
        let κ := selectCand P B xHat yHat zHat
        let B₁ := applyBoundUpdate P B xHat yHat baseRound κ
        match solveLP B₁ with
        | some (x₁, y₁, z₁) => runIndicatorDiving P selectCand baseRound solveLP fuel B₁ x₁ y₁ z₁
        | none =>
          let B₂ := applyOppositeBoundUpdate P B xHat yHat baseRound κ
          match solveLP B₂ with
          | some (x₂, y₂, z₂) => runIndicatorDiving P selectCand baseRound solveLP fuel B₂ x₂ y₂ z₂
          | none => none

/-- **Soundness theorem for Indicator Diving**: whenever `runIndicatorDiving` returns
`some (xOut, yOut, zOut)` from a valid node LP relaxation solution, `(xOut, yOut, zOut)` is
guaranteed to be feasible for the indicator MIP `(6)` and `(xOut, yOut)` is feasible for the
original semi-continuous MIP `(2)` with identical objective value. -/
theorem runIndicatorDiving_sound {P : SemiContMIP m η ν}
    {selectCand : SemiContMIP m η ν → NodeBounds η ν →
      (Fin η → ℝ) → (Fin ν → ℝ) → (Fin ν → ℝ) → DivingCandidate η ν}
    {baseRound : DivingCandidate η ν → RoundingDir}
    {solveLP : NodeBounds η ν → Option ((Fin η → ℝ) × (Fin ν → ℝ) × (Fin ν → ℝ))}
    (hP : P.WellFormedBounds)
    (hSolve : ∀ B' x' y' z', solveLP B' = some (x', y', z') →
      P.IsNodeLPRelaxFeasible B' x' y' z') :
    ∀ (fuel : ℕ) {B : NodeBounds η ν} {xHat : Fin η → ℝ} {yHat zHat : Fin ν → ℝ}
      {xOut : Fin η → ℝ} {yOut zOut : Fin ν → ℝ},
      B.IsValid P →
      P.IsNodeLPRelaxFeasible B xHat yHat zHat →
      runIndicatorDiving P selectCand baseRound solveLP fuel B xHat yHat zHat =
        some (xOut, yOut, zOut) →
      P.IsIndFeasible xOut yOut zOut ∧
        P.IsOrigFeasible xOut yOut ∧ P.origObj xOut yOut = P.indObj xOut yOut zOut
  | 0, B, xHat, yHat, zHat, xOut, yOut, zOut, hB, hLP, hrun => by
    classical
    dsimp only [runIndicatorDiving] at hrun
    split_ifs at hrun with hempty
    cases hrun
    have hind := (candidateSet_eq_empty_iff_isIndFeasible hB hLP).mp hempty
    have heq := hind.indObj_eq_origObj hP
    exact ⟨hind, heq.1, heq.2.2.symm⟩
  | fuel + 1, B, xHat, yHat, zHat, xOut, yOut, zOut, hB, hLP, hrun => by
    classical
    dsimp only [runIndicatorDiving] at hrun
    split_ifs at hrun with hempty
    · cases hrun
      have hind := (candidateSet_eq_empty_iff_isIndFeasible hB hLP).mp hempty
      have heq := hind.indObj_eq_origObj hP
      exact ⟨hind, heq.1, heq.2.2.symm⟩
    · let κ := selectCand P B xHat yHat zHat
      let B₁ := applyBoundUpdate P B xHat yHat baseRound κ
      cases hS₁ : solveLP B₁ with
      | some sol₁ =>
        rcases sol₁ with ⟨x₁, y₁, z₁⟩
        rw [hS₁] at hrun
        exact runIndicatorDiving_sound hP hSolve fuel
          (applyBoundUpdate_isValid hB xHat yHat baseRound κ)
          (hSolve B₁ x₁ y₁ z₁ hS₁) hrun
      | none =>
        rw [hS₁] at hrun
        let B₂ := applyOppositeBoundUpdate P B xHat yHat baseRound κ
        cases hS₂ : solveLP B₂ with
        | some sol₂ =>
          rcases sol₂ with ⟨x₂, y₂, z₂⟩
          rw [hS₂] at hrun
          exact runIndicatorDiving_sound hP hSolve fuel
            (applyOppositeBoundUpdate_isValid hB xHat yHat baseRound κ)
            (hSolve B₂ x₂ y₂ z₂ hS₂) hrun
        | none =>
          rw [hS₂] at hrun
          cases hrun

/-- **Root-node execution benchmark on `gapBenchmarkMIP`**: starting from the root indicator LP
optimum `(![1], ![2], ![0])`, Indicator Diving identifies `.indVar 0` as the unique candidate with
score `50`, rounds `.up` (`y_0 = 2 ≥ 0.5 * 4`), fixes `z_0 = 1`, and recovers the exact global MIP
optimum `(![1], ![4], ![1])` with objective value `15`. -/
theorem gapBenchmarkMIP_indicatorDiving_finds_optimal :
    let P := gapBenchmarkMIP
    let B₀ := NodeBounds.root P
    let x₀ : Fin 1 → ℝ := ![1]
    let y₀ : Fin 1 → ℝ := ![2]
    let z₀ : Fin 1 → ℝ := ![0]
    let solveLP : NodeBounds 1 1 → Option ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
      fun B ↦ if B.lz 0 = 1 then some (![1], ![4], ![1]) else some (![1], ![2], ![0])
    candidateSet P B₀ x₀ y₀ z₀ = {.indVar 0} ∧
      indScore P.s P.u y₀ 0 = 50 ∧
      indRound P.s y₀ 0 = .up ∧
      indBound P.s y₀ 0 = 1 ∧
      runIndicatorDiving P (fun _ _ _ _ _ ↦ .indVar 0) (fun _ ↦ .down) solveLP 1 B₀ x₀ y₀ z₀ =
        some (![1], ![4], ![1]) := by
  dsimp only
  have hcand : candidateSet gapBenchmarkMIP (NodeBounds.root gapBenchmarkMIP) ![1] ![2] ![0] =
      {.indVar 0} := by
    ext κ
    cases κ with
    | indVar j =>
      rw [Fin.eq_zero j, mem_candidateSet_indVar_iff]
      simp only [Set.mem_singleton_iff, iff_true]
      exact Or.inr ⟨NodeBounds.not_isFixedInd_root gapBenchmarkMIP 0, fun himp ↦ by
        have h2 : ((![2] : Fin 1 → ℝ) 0) ≤ 0 := himp rfl
        simp at h2; linarith⟩
    | intXVar i =>
      rw [Fin.eq_zero i, mem_candidateSet_intXVar_iff, Set.mem_singleton_iff]
      simp only [reduceCtorEq, iff_false, not_and, not_not]
      intro _; exact ⟨1, by simp⟩
    | intYVar j =>
      rw [Fin.eq_zero j, mem_candidateSet_intYVar_iff, Set.mem_singleton_iff]
      simp [gapBenchmarkMIP_def]
  have hscore : indScore gapBenchmarkMIP.s gapBenchmarkMIP.u ![2] 0 = 50 := by
    have hnot : ((![2] : Fin 1 → ℝ) 0) ∉
        semiContDomain (gapBenchmarkMIP.s 0) (gapBenchmarkMIP.u 0) := by
      apply not_mem_semiContDomain_of_Ioo <;>
        (simp only [gapBenchmarkMIP_def, Matrix.cons_val_zero]; norm_num)
    rw [indScore_def, ite_eq_right hnot]
    simp only [gapBenchmarkMIP_def, Matrix.cons_val_zero]
    norm_num
  have hround : indRound gapBenchmarkMIP.s ![2] 0 = .up := by
    simp only [indRound, gapBenchmarkMIP_def, Matrix.cons_val_zero]
    norm_num
  have hbound : indBound gapBenchmarkMIP.s ![2] 0 = 1 := by
    simp only [indBound, gapBenchmarkMIP_def, Matrix.cons_val_zero]
    norm_num
  refine ⟨hcand, hscore, hround, hbound, ?_⟩
  classical
  have hne : candidateSet gapBenchmarkMIP (NodeBounds.root gapBenchmarkMIP) ![1] ![2] ![0] ≠ ∅ := by
    rw [hcand]; exact Set.singleton_ne_empty _
  have hB₁_lz : (applyBoundUpdate gapBenchmarkMIP (NodeBounds.root gapBenchmarkMIP)
      ![1] ![2] (fun _ ↦ .down) (.indVar 0)).lz 0 = 1 := by
    simp [applyBoundUpdate, hround, NodeBounds.fixIndUp]
  have hcand₁ : candidateSet gapBenchmarkMIP
      (applyBoundUpdate gapBenchmarkMIP (NodeBounds.root gapBenchmarkMIP)
        ![1] ![2] (fun _ ↦ .down) (.indVar 0)) ![1] ![4] ![1] = ∅ := by
    ext κ
    cases κ with
    | indVar j =>
      rw [Fin.eq_zero j, mem_candidateSet_indVar_iff]
      simp only [Set.mem_empty_iff_false, iff_false, not_or, not_not, not_and_or]
      exact ⟨⟨1, by simp⟩, Or.inr (fun h ↦ by simp at h)⟩
    | intXVar i =>
      rw [Fin.eq_zero i, mem_candidateSet_intXVar_iff]
      simp only [Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro _; exact ⟨1, by simp⟩
    | intYVar j =>
      rw [Fin.eq_zero j, mem_candidateSet_intYVar_iff]
      simp [gapBenchmarkMIP_def]
  dsimp only [runIndicatorDiving]
  rw [ite_eq_right hne, ite_eq_left hB₁_lz]
  dsimp only [runIndicatorDiving]
  rw [ite_eq_left hcand₁]

end AlgorithmExecution

end Papers.arxiv_2403_19411
