module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christo Kurisummoottil Thomas, Walid Saad,
   "Hypergame Theory for Decentralized Resource Allocation in Multi-user Semantic
   Communications", arXiv:2409.17985 (v1), https://arxiv.org/abs/2409.17985. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2409_17985.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Level Hypergame, Hyper Stackelberg Equilibrium, and Swap Learning

This module formalizes the second-level Stackelberg hypergame formulation, the Hyper Stackelberg
Equilibrium (HSE), the complete-information reduction to Nash equilibrium, the semantic-network
hypergame instantiation, and the misperception and swap-learning dynamics from Sections IV.A–IV.B
of `arXiv:2409.17985v1` (*Hypergame Theory for Decentralized Resource Allocation in Multi-user
Semantic Communications* by Christo Kurisummoottil Thomas and Walid Saad), all proved under
standard Lean axioms.

Because the source paper poses TX and RX utilities as quantities to be minimized while
`GameTheory.IsNashEquilibriumOn` maximizes utilities, subjective and true utilities are negated
when passed to `GameTheory.IsNashEquilibriumOn` and translated back to explicit minimization
inequalities via `_iff` characterizations. Strategy constraints are modeled via coupled profile
feasibility predicates `coupledFeasible` capturing inter-TX bandwidth sharing and inter-RX CC
compute sharing as a generalized Nash equilibrium in each player's subjective game.

## Main declarations

- `Papers.arxiv_2409_17985.coupledFeasible`, `Papers.arxiv_2409_17985.combineProfile`,
  `Papers.arxiv_2409_17985.splitLeader`, `Papers.arxiv_2409_17985.splitFollower`:
  helpers packaging leader (`Sum.inl`) and follower (`Sum.inr`) spaces over `ιK ⊕ ιJ` under
  coupled feasibility constraints.
- `Papers.arxiv_2409_17985.SecondLevelHypergame`:
  second-level multi-leader multi-follower Stackelberg hypergame structure.
- `Papers.arxiv_2409_17985.SecondLevelHypergame.IsLeaderSubjNE`,
  `Papers.arxiv_2409_17985.SecondLevelHypergame.IsFollowerSubjNE`,
  `Papers.arxiv_2409_17985.SecondLevelHypergame.IsTrueNE`,
  `Papers.arxiv_2409_17985.SecondLevelHypergame.IsHSE`,
  `Papers.arxiv_2409_17985.SecondLevelHypergame.isHSE_iff_bestResponse`,
  `Papers.arxiv_2409_17985.SecondLevelHypergame.isHSE_iff_two_stage`,
  `Papers.arxiv_2409_17985.SecondLevelHypergame.isCompleteInfo_isHSE_implies_trueNE`:
  Hyper Stackelberg Equilibrium, best-response and two-stage characterizations, and reduction to
  a true coupled Nash equilibrium under complete information and aligned beliefs.
- `Papers.arxiv_2409_17985.SemanticPerception`,
  `Papers.arxiv_2409_17985.semanticHypergame`,
  `Papers.arxiv_2409_17985.IsPerceivedStrategyHSE`,
  `Papers.arxiv_2409_17985.exists_inhabited_HSE_semanticHypergame`:
  instantiation of `SecondLevelHypergame` on `SemanticNetwork` and a concrete non-degenerate
  2-TX, 2-RX HSE existence witness with genuine perception mismatch.
- `Papers.arxiv_2409_17985.misperceptionBA`, `Papers.arxiv_2409_17985.swapLearningStep`,
  `Papers.arxiv_2409_17985.swapLearningSeq`, `Papers.arxiv_2409_17985.projUnitInterval`,
  `Papers.arxiv_2409_17985.projectedSwapLearningStep`:
  misperception functional, gradient-descent swap learning, and unit-interval projections.

## Source correspondence

- `main.tex:531-533` (Definition 1, second-level hypergame): `SecondLevelHypergame`,
  `SemanticPerception`.
- `main.tex:574-597` (Definition 2): `IsLeaderSubjNE`, `IsFollowerSubjNE`, `IsTrueNE`, `IsHSE`,
  `isHSE_iff_bestResponse`, `isHSE_iff_two_stage`, `isCompleteInfo_isHSE_implies_trueNE`,
  `IsPerceivedStrategyHSE`.
- `main.tex:648-656`:
  `misperceptionBA`, `swapLearningStep`, `swapLearningSeq`, `projUnitInterval`,
  `projectedSwapLearningStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17985

open Finset Convexity

universe u₁ u₂

section ProfileHelpers

variable {ιK ιJ : Type*} {Al : ιK → Type u₁} {Af : ιJ → Type u₂}

/-- Combine leader and follower strategy profiles into a joint profile over `ιK ⊕ ιJ`. -/
def combineProfile (πl : ∀ k, Al k) (πf : ∀ j, Af j) :
    ∀ p : ιK ⊕ ιJ, Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p
  | Sum.inl k => ULift.up (πl k)
  | Sum.inr j => ULift.up (πf j)

/-- Evaluation of `combineProfile` at a leader index `Sum.inl k`. -/
@[simp, grind =]
theorem combineProfile_inl (πl : ∀ k, Al k) (πf : ∀ j, Af j) (k : ιK) :
    combineProfile πl πf (Sum.inl k) = ULift.up (πl k) := by rfl

/-- Evaluation of `combineProfile` at a follower index `Sum.inr j`. -/
@[simp, grind =]
theorem combineProfile_inr (πl : ∀ k, Al k) (πf : ∀ j, Af j) (j : ιJ) :
    combineProfile πl πf (Sum.inr j) = ULift.up (πf j) := by rfl

/-- Extract the leader strategy profile from a joint profile on `ιK ⊕ ιJ`. -/
def splitLeader
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p)
    (k : ιK) : Al k :=
  (prof (Sum.inl k)).down

/-- Extracting the leader component from a combined profile recovers the leader profile. -/
@[simp, grind =]
theorem splitLeader_combineProfile (πl : ∀ k, Al k) (πf : ∀ j, Af j) :
    splitLeader (combineProfile πl πf) = πl := by rfl

/-- Extract the follower strategy profile from a joint profile on `ιK ⊕ ιJ`. -/
def splitFollower
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p)
    (j : ιJ) : Af j :=
  (prof (Sum.inr j)).down

/-- Extracting the follower component from a combined profile recovers the follower profile. -/
@[simp, grind =]
theorem splitFollower_combineProfile (πl : ∀ k, Al k) (πf : ∀ j, Af j) :
    splitFollower (combineProfile πl πf) = πf := by rfl

/-- Recombining the split leader and follower profiles recovers the original joint profile. -/
@[simp]
theorem combineProfile_split
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    combineProfile (splitLeader prof) (splitFollower prof) = prof := by
  ext p; cases p <;> rfl

/-- Updating a leader coordinate of a combined profile equals updating the leader profile. -/
theorem combineProfile_update_inl [DecidableEq ιK] [DecidableEq ιJ]
    (πl : ∀ k, Al k) (πf : ∀ j, Af j) (k : ιK) (y : Al k) :
    Function.update (combineProfile πl πf) (Sum.inl k) (ULift.up y) =
      combineProfile (Function.update πl k y) πf := by
  ext p
  cases p with
  | inl k' =>
    by_cases hk : k' = k
    · subst hk; simp [Function.update]
    · have hne : (Sum.inl k' : ιK ⊕ ιJ) ≠ Sum.inl k := fun h ↦ hk (Sum.inl.inj h)
      simp [Function.update, hk, hne]
  | inr j' => simp [Function.update, show (Sum.inr j' : ιK ⊕ ιJ) ≠ Sum.inl k by simp]

/-- Updating a follower coordinate of a combined profile equals updating the follower profile. -/
theorem combineProfile_update_inr [DecidableEq ιK] [DecidableEq ιJ]
    (πl : ∀ k, Al k) (πf : ∀ j, Af j) (j : ιJ) (z : Af j) :
    Function.update (combineProfile πl πf) (Sum.inr j) (ULift.up z) =
      combineProfile πl (Function.update πf j z) := by
  ext p
  cases p with
  | inl k' => simp [Function.update, show (Sum.inl k' : ιK ⊕ ιJ) ≠ Sum.inr j by simp]
  | inr j' =>
    by_cases hj : j' = j
    · subst hj; simp [Function.update]
    · have hne : (Sum.inr j' : ιK ⊕ ιJ) ≠ Sum.inr j := fun h ↦ hj (Sum.inr.inj h)
      simp [Function.update, hj, hne]

/-- Coupled per-player feasible strategy sets around joint profile `prof` over `ιK ⊕ ιJ`, holding
other players' strategies fixed under coupled leader constraint `Sl` and coupled follower
constraint `Sf`. -/
def coupledFeasible [DecidableEq ιK] [DecidableEq ιJ]
    (Sl : (∀ k, Al k) → Prop) (Sf : (∀ j, Af j) → Prop)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    ∀ p : ιK ⊕ ιJ, Set (Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p)
  | Sum.inl k => {x | Sl (Function.update (splitLeader prof) k x.down)}
  | Sum.inr j => {x | Sf (Function.update (splitFollower prof) j x.down)}

/-- Membership in `coupledFeasible` at a leader index `Sum.inl k`. -/
@[simp, grind =]
theorem mem_coupledFeasible_inl [DecidableEq ιK] [DecidableEq ιJ]
    (Sl : (∀ k, Al k) → Prop) (Sf : (∀ j, Af j) → Prop)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p)
    (k : ιK) (x : ULift.{u₂} (Al k)) :
    x ∈ coupledFeasible Sl Sf prof (Sum.inl k) ↔
      Sl (Function.update (splitLeader prof) k x.down) := by rfl

/-- Membership in `coupledFeasible` at a follower index `Sum.inr j`. -/
@[simp, grind =]
theorem mem_coupledFeasible_inr [DecidableEq ιK] [DecidableEq ιJ]
    (Sl : (∀ k, Al k) → Prop) (Sf : (∀ j, Af j) → Prop)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p)
    (j : ιJ) (x : ULift.{u₁} (Af j)) :
    x ∈ coupledFeasible Sl Sf prof (Sum.inr j) ↔
      Sf (Function.update (splitFollower prof) j x.down) := by rfl

end ProfileHelpers

/-- Second-level multi-leader multi-follower Stackelberg hypergame structure specifying coupled
true and subjective feasibility constraints, true utilities, player beliefs, and each player's
subjective game utilities. -/
structure SecondLevelHypergame (ιK ιJ : Type*) (Al : ιK → Type u₁) (Af : ιJ → Type u₂)
    (ΘL ΘF : Type*) where
  /-- Coupled true feasibility constraint on leader strategy profiles. -/
  trueLeaderFeasible : (∀ k, Al k) → Prop
  /-- Coupled true feasibility constraint on follower strategy profiles. -/
  trueFollowerFeasible : (∀ j, Af j) → Prop
  /-- True leader utility $u_{l,k}$ to be minimized. -/
  trueLeaderUtil : ιK → (∀ k, Al k) → (∀ j, Af j) → ℝ
  /-- True follower utility $u_{f,j}$ to be minimized. -/
  trueFollowerUtil : ιJ → (∀ k, Al k) → (∀ j, Af j) → ℝ
  /-- Perception parameter $\theta_{\cdot k} \in \Theta_L$ held by leader $k$. -/
  leaderBelief : ιK → ΘL
  /-- Perception parameter $\theta_{\cdot j} \in \Theta_F$ held by follower $j$. -/
  followerBelief : ιJ → ΘF
  /-- Leader $k$'s subjective coupled leader feasibility under belief $\theta \in \Theta_L$. -/
  leaderSubjLeaderFeasible : ιK → ΘL → (∀ k, Al k) → Prop
  /-- Leader $k$'s subjective coupled follower feasibility under belief $\theta \in \Theta_L$. -/
  leaderSubjFollowerFeasible : ιK → ΘL → (∀ j, Af j) → Prop
  /-- Leader $k$'s subjective utility for leader $k_0$ under belief $\theta \in \Theta_L$. -/
  leaderSubjLeaderUtil : ιK → ΘL → ιK → (∀ k, Al k) → (∀ j, Af j) → ℝ
  /-- Leader $k$'s subjective utility for follower $j$ under belief $\theta \in \Theta_L$. -/
  leaderSubjFollowerUtil : ιK → ΘL → ιJ → (∀ k, Al k) → (∀ j, Af j) → ℝ
  /-- Follower $j$'s subjective coupled leader feasibility under belief $\theta \in \Theta_F$. -/
  followerSubjLeaderFeasible : ιJ → ΘF → (∀ k, Al k) → Prop
  /-- Follower $j$'s subjective coupled follower feasibility under $\theta \in \Theta_F$. -/
  followerSubjFollowerFeasible : ιJ → ΘF → (∀ j, Af j) → Prop
  /-- Follower $j$'s subjective utility for leader $k$ under belief $\theta \in \Theta_F$. -/
  followerSubjLeaderUtil : ιJ → ΘF → ιK → (∀ k, Al k) → (∀ j, Af j) → ℝ
  /-- Follower $j$'s subjective utility for follower $j_0$ under belief $\theta \in \Theta_F$. -/
  followerSubjFollowerUtil : ιJ → ΘF → ιJ → (∀ k, Al k) → (∀ j, Af j) → ℝ

namespace SecondLevelHypergame

variable {ιK ιJ : Type*} {Al : ιK → Type u₁} {Af : ιJ → Type u₂} {ΘL ΘF : Type*}

/-- Coupled true feasible strategy set family around `prof` on `ιK ⊕ ιJ`. -/
def trueFeasibleSet [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    ∀ p : ιK ⊕ ιJ, Set (Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :=
  coupledFeasible H.trueLeaderFeasible H.trueFollowerFeasible prof

/-- Coupled feasible strategy set family in leader `k`'s subjective game around `prof`. -/
def leaderSubjFeasibleSet [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (k : ιK)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    ∀ p : ιK ⊕ ιJ, Set (Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :=
  coupledFeasible (H.leaderSubjLeaderFeasible k (H.leaderBelief k))
    (H.leaderSubjFollowerFeasible k (H.leaderBelief k)) prof

/-- Coupled feasible strategy set family in follower `j`'s subjective game around `prof`. -/
def followerSubjFeasibleSet [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (j : ιJ)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    ∀ p : ιK ⊕ ιJ, Set (Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :=
  coupledFeasible (H.followerSubjLeaderFeasible j (H.followerBelief j))
    (H.followerSubjFollowerFeasible j (H.followerBelief j)) prof

/-- Negated subjective utility profile for leader `k`'s subjective game. -/
def leaderSubjNegUtil (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (k : ιK) :
    ιK ⊕ ιJ →
      (∀ p : ιK ⊕ ιJ,
        Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) → ℝ
  | Sum.inl k₀, prof =>
      -H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀ (splitLeader prof) (splitFollower prof)
  | Sum.inr j, prof =>
      -H.leaderSubjFollowerUtil k (H.leaderBelief k) j (splitLeader prof) (splitFollower prof)

/-- Leader evaluation of `leaderSubjNegUtil`. -/
@[simp, grind =]
theorem leaderSubjNegUtil_inl (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (k k₀ : ιK)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    H.leaderSubjNegUtil k (Sum.inl k₀) prof =
      -H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀
        (splitLeader prof) (splitFollower prof) := by rfl

/-- Follower evaluation of `leaderSubjNegUtil`. -/
@[simp, grind =]
theorem leaderSubjNegUtil_inr (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (k : ιK) (j : ιJ)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    H.leaderSubjNegUtil k (Sum.inr j) prof =
      -H.leaderSubjFollowerUtil k (H.leaderBelief k) j
        (splitLeader prof) (splitFollower prof) := by rfl

/-- Negated subjective utility profile for follower `j`'s subjective game. -/
def followerSubjNegUtil (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (j : ιJ) :
    ιK ⊕ ιJ →
      (∀ p : ιK ⊕ ιJ,
        Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) → ℝ
  | Sum.inl k, prof =>
      -H.followerSubjLeaderUtil j (H.followerBelief j) k (splitLeader prof) (splitFollower prof)
  | Sum.inr j₀, prof =>
      -H.followerSubjFollowerUtil j (H.followerBelief j) j₀
        (splitLeader prof) (splitFollower prof)

/-- Leader evaluation of `followerSubjNegUtil`. -/
@[simp, grind =]
theorem followerSubjNegUtil_inl (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (j : ιJ) (k : ιK)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    H.followerSubjNegUtil j (Sum.inl k) prof =
      -H.followerSubjLeaderUtil j (H.followerBelief j) k
        (splitLeader prof) (splitFollower prof) := by rfl

/-- Follower evaluation of `followerSubjNegUtil`. -/
@[simp, grind =]
theorem followerSubjNegUtil_inr (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (j j₀ : ιJ)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    H.followerSubjNegUtil j (Sum.inr j₀) prof =
      -H.followerSubjFollowerUtil j (H.followerBelief j) j₀
        (splitLeader prof) (splitFollower prof) := by rfl

/-- Negated true utility profile over `ιK ⊕ ιJ`. -/
def trueNegUtil (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) :
    ιK ⊕ ιJ →
      (∀ p : ιK ⊕ ιJ,
        Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) → ℝ
  | Sum.inl k, prof => -H.trueLeaderUtil k (splitLeader prof) (splitFollower prof)
  | Sum.inr j, prof => -H.trueFollowerUtil j (splitLeader prof) (splitFollower prof)

/-- Leader evaluation of `trueNegUtil`. -/
@[simp, grind =]
theorem trueNegUtil_inl (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (k : ιK)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    H.trueNegUtil (Sum.inl k) prof =
      -H.trueLeaderUtil k (splitLeader prof) (splitFollower prof) := by rfl

/-- Follower evaluation of `trueNegUtil`. -/
@[simp, grind =]
theorem trueNegUtil_inr (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (j : ιJ)
    (prof : ∀ p : ιK ⊕ ιJ,
      Sum.elim (fun k ↦ ULift.{u₂} (Al k)) (fun j ↦ ULift.{u₁} (Af j)) p) :
    H.trueNegUtil (Sum.inr j) prof =
      -H.trueFollowerUtil j (splitLeader prof) (splitFollower prof) := by rfl

/-- Generalized Nash equilibrium predicate in leader `k`'s subjective game for leader `k`'s
realized action `πl k`, perceived leader profile `hatπlK` (used on `k₀ ≠ k`), and perceived
follower profile `hatπf`. -/
def IsLeaderSubjNE [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (k : ιK) (πl : ∀ k, Al k) (hatπlK : ∀ k₀, Al k₀) (hatπf : ∀ j, Af j) : Prop :=
  let πlSubj := Function.update hatπlK k (πl k)
  H.leaderSubjLeaderFeasible k (H.leaderBelief k) πlSubj ∧
  H.leaderSubjFollowerFeasible k (H.leaderBelief k) hatπf ∧
  GameTheory.IsNashEquilibriumOn
    (H.leaderSubjFeasibleSet k (combineProfile πlSubj hatπf))
    (H.leaderSubjNegUtil k)
    (combineProfile πlSubj hatπf)

/-- Definitional formula for `IsLeaderSubjNE`. -/
theorem isLeaderSubjNE_def [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (k : ιK) (πl : ∀ k, Al k) (hatπlK : ∀ k₀, Al k₀) (hatπf : ∀ j, Af j) :
    H.IsLeaderSubjNE k πl hatπlK hatπf =
      let πlSubj := Function.update hatπlK k (πl k)
      (H.leaderSubjLeaderFeasible k (H.leaderBelief k) πlSubj ∧
      H.leaderSubjFollowerFeasible k (H.leaderBelief k) hatπf ∧
      GameTheory.IsNashEquilibriumOn
        (H.leaderSubjFeasibleSet k (combineProfile πlSubj hatπf))
        (H.leaderSubjNegUtil k)
        (combineProfile πlSubj hatπf)) := by rfl

/-- Minimization characterization of `IsLeaderSubjNE` under coupled feasibility. -/
@[simp, grind =]
theorem isLeaderSubjNE_iff [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (k : ιK) (πl : ∀ k, Al k) (hatπlK : ∀ k₀, Al k₀) (hatπf : ∀ j, Af j) :
    H.IsLeaderSubjNE k πl hatπlK hatπf ↔
      let πlSubj := Function.update hatπlK k (πl k)
      H.leaderSubjLeaderFeasible k (H.leaderBelief k) πlSubj ∧
      H.leaderSubjFollowerFeasible k (H.leaderBelief k) hatπf ∧
      (∀ k₀, ∀ y,
        H.leaderSubjLeaderFeasible k (H.leaderBelief k) (Function.update πlSubj k₀ y) →
          H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀ πlSubj hatπf ≤
            H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀
              (Function.update πlSubj k₀ y) hatπf) ∧
      (∀ j, ∀ z,
        H.leaderSubjFollowerFeasible k (H.leaderBelief k) (Function.update hatπf j z) →
          H.leaderSubjFollowerUtil k (H.leaderBelief k) j πlSubj hatπf ≤
            H.leaderSubjFollowerUtil k (H.leaderBelief k) j
              πlSubj (Function.update hatπf j z)) := by
  rw [isLeaderSubjNE_def]
  dsimp only
  set πlSubj := Function.update hatπlK k (πl k)
  rw [GameTheory.isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hFL, hFF, ⟨_, hle⟩⟩
    refine ⟨hFL, hFF, fun k₀ y hy ↦ ?_, fun j z hz ↦ ?_⟩
    · have hy' : ULift.up y ∈ H.leaderSubjFeasibleSet k (combineProfile πlSubj hatπf)
          (Sum.inl k₀) := hy
      have h := hle (Sum.inl k₀) (ULift.up y) hy'
      rwa [leaderSubjNegUtil_inl, leaderSubjNegUtil_inl, combineProfile_update_inl,
        splitLeader_combineProfile, splitFollower_combineProfile, splitLeader_combineProfile,
        splitFollower_combineProfile, neg_le_neg_iff] at h
    · have hz' : ULift.up z ∈ H.leaderSubjFeasibleSet k (combineProfile πlSubj hatπf)
          (Sum.inr j) := hz
      have h := hle (Sum.inr j) (ULift.up z) hz'
      rwa [leaderSubjNegUtil_inr, leaderSubjNegUtil_inr, combineProfile_update_inr,
        splitLeader_combineProfile, splitFollower_combineProfile, splitLeader_combineProfile,
        splitFollower_combineProfile, neg_le_neg_iff] at h
  · rintro ⟨hFL, hFF, hleL, hleF⟩
    refine ⟨hFL, hFF, ⟨fun p ↦ ?_, fun p y hy ↦ ?_⟩⟩
    · cases p with
      | inl k₀ =>
        change H.leaderSubjLeaderFeasible k (H.leaderBelief k)
          (Function.update πlSubj k₀ (πlSubj k₀))
        rwa [Function.update_eq_self]
      | inr j =>
        change H.leaderSubjFollowerFeasible k (H.leaderBelief k)
          (Function.update hatπf j (hatπf j))
        rwa [Function.update_eq_self]
    · cases p with
      | inl k₀ =>
        let y₀ : Al k₀ := y.down
        have hy' : H.leaderSubjLeaderFeasible k (H.leaderBelief k)
            (Function.update πlSubj k₀ y₀) := hy
        rw [show y = ULift.up y₀ from rfl, leaderSubjNegUtil_inl, leaderSubjNegUtil_inl,
          combineProfile_update_inl, splitLeader_combineProfile, splitFollower_combineProfile,
          splitLeader_combineProfile, splitFollower_combineProfile, neg_le_neg_iff]
        exact hleL k₀ y₀ hy'
      | inr j =>
        let z₀ : Af j := y.down
        have hz' : H.leaderSubjFollowerFeasible k (H.leaderBelief k)
            (Function.update hatπf j z₀) := hy
        rw [show y = ULift.up z₀ from rfl, leaderSubjNegUtil_inr, leaderSubjNegUtil_inr,
          combineProfile_update_inr, splitLeader_combineProfile, splitFollower_combineProfile,
          splitLeader_combineProfile, splitFollower_combineProfile, neg_le_neg_iff]
        exact hleF j z₀ hz'

/-- Best-response characterization of `IsLeaderSubjNE`. -/
theorem isLeaderSubjNE_iff_bestResponse [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (k : ιK) (πl : ∀ k, Al k) (hatπlK : ∀ k₀, Al k₀) (hatπf : ∀ j, Af j) :
    H.IsLeaderSubjNE k πl hatπlK hatπf ↔
      let πlSubj := Function.update hatπlK k (πl k)
      H.leaderSubjLeaderFeasible k (H.leaderBelief k) πlSubj ∧
      H.leaderSubjFollowerFeasible k (H.leaderBelief k) hatπf ∧
      (∀ k₀, GameTheory.IsBestResponseOn (H.leaderSubjFeasibleSet k (combineProfile πlSubj hatπf))
        (H.leaderSubjNegUtil k) (Sum.inl k₀) (combineProfile πlSubj hatπf)
        (ULift.up (πlSubj k₀))) ∧
      (∀ j, GameTheory.IsBestResponseOn (H.leaderSubjFeasibleSet k (combineProfile πlSubj hatπf))
        (H.leaderSubjNegUtil k) (Sum.inr j) (combineProfile πlSubj hatπf)
        (ULift.up (hatπf j))) := by
  rw [isLeaderSubjNE_def]
  dsimp only
  set πlSubj := Function.update hatπlK k (πl k)
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun k₀ ↦ h (Sum.inl k₀), fun j ↦ h (Sum.inr j)⟩,
      fun ⟨hL, hF⟩ p ↦ by cases p with | inl k₀ => exact hL k₀ | inr j => exact hF j⟩

/-- Generalized Nash equilibrium predicate in follower `j`'s subjective game for perceived leader
profile `hatπl`, follower `j`'s realized action `πf j`, and perceived follower profile `hatπfJ`
(used on `j₀ ≠ j`). -/
def IsFollowerSubjNE [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (j : ιJ) (hatπl : ∀ k, Al k) (πf : ∀ j, Af j) (hatπfJ : ∀ j₀, Af j₀) : Prop :=
  let πfSubj := Function.update hatπfJ j (πf j)
  H.followerSubjLeaderFeasible j (H.followerBelief j) hatπl ∧
  H.followerSubjFollowerFeasible j (H.followerBelief j) πfSubj ∧
  GameTheory.IsNashEquilibriumOn
    (H.followerSubjFeasibleSet j (combineProfile hatπl πfSubj))
    (H.followerSubjNegUtil j)
    (combineProfile hatπl πfSubj)

/-- Definitional formula for `IsFollowerSubjNE`. -/
theorem isFollowerSubjNE_def [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (j : ιJ) (hatπl : ∀ k, Al k) (πf : ∀ j, Af j) (hatπfJ : ∀ j₀, Af j₀) :
    H.IsFollowerSubjNE j hatπl πf hatπfJ =
      let πfSubj := Function.update hatπfJ j (πf j)
      (H.followerSubjLeaderFeasible j (H.followerBelief j) hatπl ∧
      H.followerSubjFollowerFeasible j (H.followerBelief j) πfSubj ∧
      GameTheory.IsNashEquilibriumOn
        (H.followerSubjFeasibleSet j (combineProfile hatπl πfSubj))
        (H.followerSubjNegUtil j)
        (combineProfile hatπl πfSubj)) := by rfl

/-- Minimization characterization of `IsFollowerSubjNE` under coupled feasibility. -/
@[simp, grind =]
theorem isFollowerSubjNE_iff [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (j : ιJ) (hatπl : ∀ k, Al k) (πf : ∀ j, Af j) (hatπfJ : ∀ j₀, Af j₀) :
    H.IsFollowerSubjNE j hatπl πf hatπfJ ↔
      let πfSubj := Function.update hatπfJ j (πf j)
      H.followerSubjLeaderFeasible j (H.followerBelief j) hatπl ∧
      H.followerSubjFollowerFeasible j (H.followerBelief j) πfSubj ∧
      (∀ k, ∀ y,
        H.followerSubjLeaderFeasible j (H.followerBelief j) (Function.update hatπl k y) →
          H.followerSubjLeaderUtil j (H.followerBelief j) k hatπl πfSubj ≤
            H.followerSubjLeaderUtil j (H.followerBelief j) k
              (Function.update hatπl k y) πfSubj) ∧
      (∀ j₀, ∀ z,
        H.followerSubjFollowerFeasible j (H.followerBelief j) (Function.update πfSubj j₀ z) →
          H.followerSubjFollowerUtil j (H.followerBelief j) j₀ hatπl πfSubj ≤
            H.followerSubjFollowerUtil j (H.followerBelief j) j₀
              hatπl (Function.update πfSubj j₀ z)) := by
  rw [isFollowerSubjNE_def]
  dsimp only
  set πfSubj := Function.update hatπfJ j (πf j)
  rw [GameTheory.isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hFL, hFF, ⟨_, hle⟩⟩
    refine ⟨hFL, hFF, fun k y hy ↦ ?_, fun j₀ z hz ↦ ?_⟩
    · have hy' : ULift.up y ∈ H.followerSubjFeasibleSet j (combineProfile hatπl πfSubj)
          (Sum.inl k) := hy
      have h := hle (Sum.inl k) (ULift.up y) hy'
      rwa [followerSubjNegUtil_inl, followerSubjNegUtil_inl, combineProfile_update_inl,
        splitLeader_combineProfile, splitFollower_combineProfile, splitLeader_combineProfile,
        splitFollower_combineProfile, neg_le_neg_iff] at h
    · have hz' : ULift.up z ∈ H.followerSubjFeasibleSet j (combineProfile hatπl πfSubj)
          (Sum.inr j₀) := hz
      have h := hle (Sum.inr j₀) (ULift.up z) hz'
      rwa [followerSubjNegUtil_inr, followerSubjNegUtil_inr, combineProfile_update_inr,
        splitLeader_combineProfile, splitFollower_combineProfile, splitLeader_combineProfile,
        splitFollower_combineProfile, neg_le_neg_iff] at h
  · rintro ⟨hFL, hFF, hleL, hleF⟩
    refine ⟨hFL, hFF, ⟨fun p ↦ ?_, fun p y hy ↦ ?_⟩⟩
    · cases p with
      | inl k =>
        change H.followerSubjLeaderFeasible j (H.followerBelief j)
          (Function.update hatπl k (hatπl k))
        rwa [Function.update_eq_self]
      | inr j₀ =>
        change H.followerSubjFollowerFeasible j (H.followerBelief j)
          (Function.update πfSubj j₀ (πfSubj j₀))
        rwa [Function.update_eq_self]
    · cases p with
      | inl k =>
        let y₀ : Al k := y.down
        have hy' : H.followerSubjLeaderFeasible j (H.followerBelief j)
            (Function.update hatπl k y₀) := hy
        rw [show y = ULift.up y₀ from rfl, followerSubjNegUtil_inl, followerSubjNegUtil_inl,
          combineProfile_update_inl, splitLeader_combineProfile, splitFollower_combineProfile,
          splitLeader_combineProfile, splitFollower_combineProfile, neg_le_neg_iff]
        exact hleL k y₀ hy'
      | inr j₀ =>
        let z₀ : Af j₀ := y.down
        have hz' : H.followerSubjFollowerFeasible j (H.followerBelief j)
            (Function.update πfSubj j₀ z₀) := hy
        rw [show y = ULift.up z₀ from rfl, followerSubjNegUtil_inr, followerSubjNegUtil_inr,
          combineProfile_update_inr, splitLeader_combineProfile, splitFollower_combineProfile,
          splitLeader_combineProfile, splitFollower_combineProfile, neg_le_neg_iff]
        exact hleF j₀ z₀ hz'

/-- Best-response characterization of `IsFollowerSubjNE`. -/
theorem isFollowerSubjNE_iff_bestResponse [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (j : ιJ) (hatπl : ∀ k, Al k) (πf : ∀ j, Af j) (hatπfJ : ∀ j₀, Af j₀) :
    H.IsFollowerSubjNE j hatπl πf hatπfJ ↔
      let πfSubj := Function.update hatπfJ j (πf j)
      H.followerSubjLeaderFeasible j (H.followerBelief j) hatπl ∧
      H.followerSubjFollowerFeasible j (H.followerBelief j) πfSubj ∧
      (∀ k, GameTheory.IsBestResponseOn
        (H.followerSubjFeasibleSet j (combineProfile hatπl πfSubj))
        (H.followerSubjNegUtil j) (Sum.inl k) (combineProfile hatπl πfSubj)
        (ULift.up (hatπl k))) ∧
      (∀ j₀, GameTheory.IsBestResponseOn
        (H.followerSubjFeasibleSet j (combineProfile hatπl πfSubj))
        (H.followerSubjNegUtil j) (Sum.inr j₀) (combineProfile hatπl πfSubj)
        (ULift.up (πfSubj j₀))) := by
  rw [isFollowerSubjNE_def]
  dsimp only
  set πfSubj := Function.update hatπfJ j (πf j)
  rw [GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun k ↦ h (Sum.inl k), fun j₀ ↦ h (Sum.inr j₀)⟩,
      fun ⟨hL, hF⟩ p ↦ by cases p with | inl k => exact hL k | inr j₀ => exact hF j₀⟩

/-- Coupled Nash equilibrium predicate in the true underlying game. -/
def IsTrueNE [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (πl : ∀ k, Al k) (πf : ∀ j, Af j) : Prop :=
  H.trueLeaderFeasible πl ∧
  H.trueFollowerFeasible πf ∧
  GameTheory.IsNashEquilibriumOn
    (H.trueFeasibleSet (combineProfile πl πf)) H.trueNegUtil (combineProfile πl πf)

/-- Minimization characterization of `IsTrueNE`. -/
@[simp, grind =]
theorem isTrueNE_iff [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (πl : ∀ k, Al k) (πf : ∀ j, Af j) :
    H.IsTrueNE πl πf ↔
      H.trueLeaderFeasible πl ∧
      H.trueFollowerFeasible πf ∧
      (∀ k, ∀ y, H.trueLeaderFeasible (Function.update πl k y) →
        H.trueLeaderUtil k πl πf ≤ H.trueLeaderUtil k (Function.update πl k y) πf) ∧
      (∀ j, ∀ z, H.trueFollowerFeasible (Function.update πf j z) →
        H.trueFollowerUtil j πl πf ≤ H.trueFollowerUtil j πl (Function.update πf j z)) := by
  rw [IsTrueNE, GameTheory.isNashEquilibriumOn_iff]
  constructor
  · rintro ⟨hFL, hFF, ⟨_, hle⟩⟩
    refine ⟨hFL, hFF, fun k y hy ↦ ?_, fun j z hz ↦ ?_⟩
    · have hy' : ULift.up y ∈ H.trueFeasibleSet (combineProfile πl πf) (Sum.inl k) := hy
      have h := hle (Sum.inl k) (ULift.up y) hy'
      rwa [trueNegUtil_inl, trueNegUtil_inl, combineProfile_update_inl,
        splitLeader_combineProfile, splitFollower_combineProfile, splitLeader_combineProfile,
        splitFollower_combineProfile, neg_le_neg_iff] at h
    · have hz' : ULift.up z ∈ H.trueFeasibleSet (combineProfile πl πf) (Sum.inr j) := hz
      have h := hle (Sum.inr j) (ULift.up z) hz'
      rwa [trueNegUtil_inr, trueNegUtil_inr, combineProfile_update_inr,
        splitLeader_combineProfile, splitFollower_combineProfile, splitLeader_combineProfile,
        splitFollower_combineProfile, neg_le_neg_iff] at h
  · rintro ⟨hFL, hFF, hleL, hleF⟩
    refine ⟨hFL, hFF, ⟨fun p ↦ ?_, fun p y hy ↦ ?_⟩⟩
    · cases p with
      | inl k =>
        change H.trueLeaderFeasible (Function.update πl k (πl k))
        rwa [Function.update_eq_self]
      | inr j =>
        change H.trueFollowerFeasible (Function.update πf j (πf j))
        rwa [Function.update_eq_self]
    · cases p with
      | inl k =>
        let y₀ : Al k := y.down
        have hy' : H.trueLeaderFeasible (Function.update πl k y₀) := hy
        rw [show y = ULift.up y₀ from rfl, trueNegUtil_inl, trueNegUtil_inl,
          combineProfile_update_inl, splitLeader_combineProfile, splitFollower_combineProfile,
          splitLeader_combineProfile, splitFollower_combineProfile, neg_le_neg_iff]
        exact hleL k y₀ hy'
      | inr j =>
        let z₀ : Af j := y.down
        have hz' : H.trueFollowerFeasible (Function.update πf j z₀) := hy
        rw [show y = ULift.up z₀ from rfl, trueNegUtil_inr, trueNegUtil_inr,
          combineProfile_update_inr, splitLeader_combineProfile, splitFollower_combineProfile,
          splitLeader_combineProfile, splitFollower_combineProfile, neg_le_neg_iff]
        exact hleF j z₀ hz'

/-- Hyper Stackelberg Equilibrium (HSE, Definition 2, `main.tex:574-593`): each leader `k`'s
realized action `πl k` together with perceived opponent strategies `(hatπlK k, hatπfL k)` forms a
coupled Nash equilibrium in leader `k`'s subjective game, and each follower `j`'s realized action
`πf j` together with perceived opponent strategies `(hatπlF j, hatπfJ j)` forms a coupled Nash
equilibrium in follower `j`'s subjective game. -/
def IsHSE [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    (πl : ∀ k, Al k) (πf : ∀ j, Af j) : Prop :=
  ∃ (hatπlK : ιK → ∀ k₀, Al k₀) (hatπfL : ιK → ∀ j, Af j)
    (hatπlF : ιJ → ∀ k, Al k) (hatπfJ : ιJ → ∀ j₀, Af j₀),
    (∀ k, H.IsLeaderSubjNE k πl (hatπlK k) (hatπfL k)) ∧
    (∀ j, H.IsFollowerSubjNE j (hatπlF j) πf (hatπfJ j))

/-- Definitional formula for `IsHSE`. -/
theorem isHSE_def [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (πl : ∀ k, Al k) (πf : ∀ j, Af j) :
    H.IsHSE πl πf =
      ∃ (hatπlK : ιK → ∀ k₀, Al k₀) (hatπfL : ιK → ∀ j, Af j)
        (hatπlF : ιJ → ∀ k, Al k) (hatπfJ : ιJ → ∀ j₀, Af j₀),
        (∀ k, H.IsLeaderSubjNE k πl (hatπlK k) (hatπfL k)) ∧
        (∀ j, H.IsFollowerSubjNE j (hatπlF j) πf (hatπfJ j)) := by rfl

/-- Logical characterization of `IsHSE`. -/
@[simp, grind =]
theorem isHSE_iff [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (πl : ∀ k, Al k) (πf : ∀ j, Af j) :
    H.IsHSE πl πf ↔
      ∃ (hatπlK : ιK → ∀ k₀, Al k₀) (hatπfL : ιK → ∀ j, Af j)
        (hatπlF : ιJ → ∀ k, Al k) (hatπfJ : ιJ → ∀ j₀, Af j₀),
        (∀ k, H.IsLeaderSubjNE k πl (hatπlK k) (hatπfL k)) ∧
        (∀ j, H.IsFollowerSubjNE j (hatπlF j) πf (hatπfJ j)) := by rfl

/-- Best-response characterization of `IsHSE`. -/
theorem isHSE_iff_bestResponse [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (πl : ∀ k, Al k) (πf : ∀ j, Af j) :
    H.IsHSE πl πf ↔
      ∃ (hatπlK : ιK → ∀ k₀, Al k₀) (hatπfL : ιK → ∀ j, Af j)
        (hatπlF : ιJ → ∀ k, Al k) (hatπfJ : ιJ → ∀ j₀, Af j₀),
        (∀ k,
          let πlSubj := Function.update (hatπlK k) k (πl k)
          H.leaderSubjLeaderFeasible k (H.leaderBelief k) πlSubj ∧
          H.leaderSubjFollowerFeasible k (H.leaderBelief k) (hatπfL k) ∧
          (∀ k₀, GameTheory.IsBestResponseOn
            (H.leaderSubjFeasibleSet k (combineProfile πlSubj (hatπfL k)))
            (H.leaderSubjNegUtil k) (Sum.inl k₀) (combineProfile πlSubj (hatπfL k))
            (ULift.up (πlSubj k₀))) ∧
          (∀ j, GameTheory.IsBestResponseOn
            (H.leaderSubjFeasibleSet k (combineProfile πlSubj (hatπfL k)))
            (H.leaderSubjNegUtil k) (Sum.inr j) (combineProfile πlSubj (hatπfL k))
            (ULift.up (hatπfL k j)))) ∧
        (∀ j,
          let πfSubj := Function.update (hatπfJ j) j (πf j)
          H.followerSubjLeaderFeasible j (H.followerBelief j) (hatπlF j) ∧
          H.followerSubjFollowerFeasible j (H.followerBelief j) πfSubj ∧
          (∀ k, GameTheory.IsBestResponseOn
            (H.followerSubjFeasibleSet j (combineProfile (hatπlF j) πfSubj))
            (H.followerSubjNegUtil j) (Sum.inl k) (combineProfile (hatπlF j) πfSubj)
            (ULift.up (hatπlF j k))) ∧
          (∀ j₀, GameTheory.IsBestResponseOn
            (H.followerSubjFeasibleSet j (combineProfile (hatπlF j) πfSubj))
            (H.followerSubjNegUtil j) (Sum.inr j₀) (combineProfile (hatπlF j) πfSubj)
            (ULift.up (πfSubj j₀)))) := by
  simp only [isHSE_iff, isLeaderSubjNE_iff_bestResponse, isFollowerSubjNE_iff_bestResponse]

/-- Two-stage minimization characterization of `IsHSE`. -/
theorem isHSE_iff_two_stage [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) (πl : ∀ k, Al k) (πf : ∀ j, Af j) :
    H.IsHSE πl πf ↔
      ∃ (hatπlK : ιK → ∀ k₀, Al k₀) (hatπfL : ιK → ∀ j, Af j)
        (hatπlF : ιJ → ∀ k, Al k) (hatπfJ : ιJ → ∀ j₀, Af j₀),
        (∀ k,
          let πlSubj := Function.update (hatπlK k) k (πl k)
          H.leaderSubjLeaderFeasible k (H.leaderBelief k) πlSubj ∧
          H.leaderSubjFollowerFeasible k (H.leaderBelief k) (hatπfL k) ∧
          (∀ k₀, ∀ y,
            H.leaderSubjLeaderFeasible k (H.leaderBelief k) (Function.update πlSubj k₀ y) →
              H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀ πlSubj (hatπfL k) ≤
                H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀
                  (Function.update πlSubj k₀ y) (hatπfL k)) ∧
          (∀ j, ∀ z,
            H.leaderSubjFollowerFeasible k (H.leaderBelief k)
                (Function.update (hatπfL k) j z) →
              H.leaderSubjFollowerUtil k (H.leaderBelief k) j πlSubj (hatπfL k) ≤
                H.leaderSubjFollowerUtil k (H.leaderBelief k) j
                  πlSubj (Function.update (hatπfL k) j z))) ∧
        (∀ j,
          let πfSubj := Function.update (hatπfJ j) j (πf j)
          H.followerSubjLeaderFeasible j (H.followerBelief j) (hatπlF j) ∧
          H.followerSubjFollowerFeasible j (H.followerBelief j) πfSubj ∧
          (∀ k, ∀ y,
            H.followerSubjLeaderFeasible j (H.followerBelief j)
                (Function.update (hatπlF j) k y) →
              H.followerSubjLeaderUtil j (H.followerBelief j) k (hatπlF j) πfSubj ≤
                H.followerSubjLeaderUtil j (H.followerBelief j) k
                  (Function.update (hatπlF j) k y) πfSubj) ∧
          (∀ j₀, ∀ z,
            H.followerSubjFollowerFeasible j (H.followerBelief j) (Function.update πfSubj j₀ z) →
              H.followerSubjFollowerUtil j (H.followerBelief j) j₀ (hatπlF j) πfSubj ≤
                H.followerSubjFollowerUtil j (H.followerBelief j) j₀
                  (hatπlF j) (Function.update πfSubj j₀ z))) := by
  simp only [isHSE_iff, isLeaderSubjNE_iff, isFollowerSubjNE_iff]

/-- Complete-information predicate asserting that every player's subjective utility functions and
subjective feasibility constraints under its held belief agree with the true game. -/
def IsCompleteInfo (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) : Prop :=
  (∀ k k₀ πl πf,
    H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀ πl πf = H.trueLeaderUtil k₀ πl πf) ∧
  (∀ k j πl πf,
    H.leaderSubjFollowerUtil k (H.leaderBelief k) j πl πf = H.trueFollowerUtil j πl πf) ∧
  (∀ j k πl πf,
    H.followerSubjLeaderUtil j (H.followerBelief j) k πl πf = H.trueLeaderUtil k πl πf) ∧
  (∀ j j₀ πl πf,
    H.followerSubjFollowerUtil j (H.followerBelief j) j₀ πl πf =
      H.trueFollowerUtil j₀ πl πf) ∧
  (∀ k πl, H.leaderSubjLeaderFeasible k (H.leaderBelief k) πl ↔ H.trueLeaderFeasible πl) ∧
  (∀ k πf, H.leaderSubjFollowerFeasible k (H.leaderBelief k) πf ↔ H.trueFollowerFeasible πf) ∧
  (∀ j πl, H.followerSubjLeaderFeasible j (H.followerBelief j) πl ↔ H.trueLeaderFeasible πl) ∧
  (∀ j πf, H.followerSubjFollowerFeasible j (H.followerBelief j) πf ↔ H.trueFollowerFeasible πf)

/-- Definitional formula for `IsCompleteInfo`. -/
theorem isCompleteInfo_def (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) :
    H.IsCompleteInfo =
      ((∀ k k₀ πl πf,
        H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀ πl πf = H.trueLeaderUtil k₀ πl πf) ∧
      (∀ k j πl πf,
        H.leaderSubjFollowerUtil k (H.leaderBelief k) j πl πf = H.trueFollowerUtil j πl πf) ∧
      (∀ j k πl πf,
        H.followerSubjLeaderUtil j (H.followerBelief j) k πl πf = H.trueLeaderUtil k πl πf) ∧
      (∀ j j₀ πl πf,
        H.followerSubjFollowerUtil j (H.followerBelief j) j₀ πl πf =
          H.trueFollowerUtil j₀ πl πf) ∧
      (∀ k πl, H.leaderSubjLeaderFeasible k (H.leaderBelief k) πl ↔ H.trueLeaderFeasible πl) ∧
      (∀ k πf, H.leaderSubjFollowerFeasible k (H.leaderBelief k) πf ↔ H.trueFollowerFeasible πf) ∧
      (∀ j πl, H.followerSubjLeaderFeasible j (H.followerBelief j) πl ↔ H.trueLeaderFeasible πl) ∧
      (∀ j πf,
        H.followerSubjFollowerFeasible j (H.followerBelief j) πf ↔
          H.trueFollowerFeasible πf)) := by rfl

/-- Logical characterization of `IsCompleteInfo`. -/
@[simp, grind =]
theorem isCompleteInfo_iff (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF) :
    H.IsCompleteInfo ↔
      (∀ k k₀ πl πf,
        H.leaderSubjLeaderUtil k (H.leaderBelief k) k₀ πl πf = H.trueLeaderUtil k₀ πl πf) ∧
      (∀ k j πl πf,
        H.leaderSubjFollowerUtil k (H.leaderBelief k) j πl πf = H.trueFollowerUtil j πl πf) ∧
      (∀ j k πl πf,
        H.followerSubjLeaderUtil j (H.followerBelief j) k πl πf = H.trueLeaderUtil k πl πf) ∧
      (∀ j j₀ πl πf,
        H.followerSubjFollowerUtil j (H.followerBelief j) j₀ πl πf =
          H.trueFollowerUtil j₀ πl πf) ∧
      (∀ k πl, H.leaderSubjLeaderFeasible k (H.leaderBelief k) πl ↔ H.trueLeaderFeasible πl) ∧
      (∀ k πf, H.leaderSubjFollowerFeasible k (H.leaderBelief k) πf ↔ H.trueFollowerFeasible πf) ∧
      (∀ j πl, H.followerSubjLeaderFeasible j (H.followerBelief j) πl ↔ H.trueLeaderFeasible πl) ∧
      (∀ j πf,
        H.followerSubjFollowerFeasible j (H.followerBelief j) πf ↔
          H.trueFollowerFeasible πf) := by rfl

/-- Under complete information, an HSE whose subjective expectations align with `(πl, πf)` is a
coupled Nash equilibrium of the true game. -/
theorem isCompleteInfo_isHSE_implies_trueNE [DecidableEq ιK] [DecidableEq ιJ]
    [Nonempty ιK] [Nonempty ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    {πl : ∀ k, Al k} {πf : ∀ j, Af j}
    {hatπlK : ιK → ∀ k₀, Al k₀} {hatπfL : ιK → ∀ j, Af j}
    {hatπlF : ιJ → ∀ k, Al k} {hatπfJ : ιJ → ∀ j₀, Af j₀}
    (hcomp : H.IsCompleteInfo)
    (hL : ∀ k, H.IsLeaderSubjNE k πl (hatπlK k) (hatπfL k))
    (hF : ∀ j, H.IsFollowerSubjNE j (hatπlF j) πf (hatπfJ j))
    (halignLL : ∀ k, hatπlK k = πl) (halignLF : ∀ k, hatπfL k = πf)
    (halignFL : ∀ j, hatπlF j = πl) (halignFF : ∀ j, hatπfJ j = πf) :
    H.IsTrueNE πl πf := by
  rw [isTrueNE_iff]
  refine ⟨?_, ?_, fun k y hy ↦ ?_, fun j z hz ↦ ?_⟩
  · obtain ⟨k₀⟩ := ‹Nonempty ιK›
    have hk₀ := ((isLeaderSubjNE_iff H k₀ πl (hatπlK k₀) (hatπfL k₀)).mp (hL k₀)).1
    simp only [halignLL k₀, Function.update_eq_self] at hk₀
    exact (hcomp.2.2.2.2.1 k₀ πl).mp hk₀
  · obtain ⟨j₀⟩ := ‹Nonempty ιJ›
    have hj₀ := ((isFollowerSubjNE_iff H j₀ (hatπlF j₀) πf (hatπfJ j₀)).mp (hF j₀)).2.1
    simp only [halignFF j₀, Function.update_eq_self] at hj₀
    exact (hcomp.2.2.2.2.2.2.2 j₀ πf).mp hj₀
  · have hle := ((isLeaderSubjNE_iff H k πl (hatπlK k) (hatπfL k)).mp (hL k)).2.2.1 k y
      (by
        simp only [halignLL k, Function.update_eq_self]
        exact (hcomp.2.2.2.2.1 k (Function.update πl k y)).mpr hy)
    simpa only [halignLL k, halignLF k, Function.update_eq_self, hcomp.1 k k] using hle
  · have hle := ((isFollowerSubjNE_iff H j (hatπlF j) πf (hatπfJ j)).mp (hF j)).2.2.2 j z
      (by
        simp only [halignFF j, Function.update_eq_self]
        exact (hcomp.2.2.2.2.2.2.2 j (Function.update πf j z)).mpr hz)
    simpa only [halignFL j, halignFF j, Function.update_eq_self, hcomp.2.2.2.1 j j] using hle

/-- Under complete information, any true coupled Nash equilibrium induces an HSE. -/
theorem isCompleteInfo_trueNE_implies_isHSE [DecidableEq ιK] [DecidableEq ιJ]
    (H : SecondLevelHypergame ιK ιJ Al Af ΘL ΘF)
    {πl : ∀ k, Al k} {πf : ∀ j, Af j} (hcomp : H.IsCompleteInfo)
    (hne : H.IsTrueNE πl πf) :
    H.IsHSE πl πf := by
  rw [isTrueNE_iff] at hne
  rcases hne with ⟨hFL, hFF, hleL, hleF⟩
  refine ⟨fun _ ↦ πl, fun _ ↦ πf, fun _ ↦ πl, fun _ ↦ πf, fun k ↦ ?_, fun j ↦ ?_⟩
  · rw [isLeaderSubjNE_iff]
    simp only [Function.update_eq_self]
    refine ⟨(hcomp.2.2.2.2.1 k πl).mpr hFL, (hcomp.2.2.2.2.2.1 k πf).mpr hFF,
      fun k₀ y hy ↦ ?_, fun j z hz ↦ ?_⟩
    · rw [hcomp.1 k k₀, hcomp.1 k k₀]
      exact hleL k₀ y ((hcomp.2.2.2.2.1 k (Function.update πl k₀ y)).mp hy)
    · rw [hcomp.2.1 k j, hcomp.2.1 k j]
      exact hleF j z ((hcomp.2.2.2.2.2.1 k (Function.update πf j z)).mp hz)
  · rw [isFollowerSubjNE_iff]
    simp only [Function.update_eq_self]
    refine ⟨(hcomp.2.2.2.2.2.2.1 j πl).mpr hFL, (hcomp.2.2.2.2.2.2.2 j πf).mpr hFF,
      fun k y hy ↦ ?_, fun j₀ z hz ↦ ?_⟩
    · rw [hcomp.2.2.1 j k, hcomp.2.2.1 j k]
      exact hleL k y ((hcomp.2.2.2.2.2.2.1 j (Function.update πl k y)).mp hy)
    · rw [hcomp.2.2.2.1 j j₀, hcomp.2.2.2.1 j j₀]
      exact hleF j₀ z ((hcomp.2.2.2.2.2.2.2 j (Function.update πf j₀ z)).mp hz)

end SecondLevelHypergame

section SemanticHypergame

variable {ιK ιJ ιD ιA ιC : Type*}

/-- Subjective perception parameters held by a node in a semantic communication network
(Definition 1, `main.tex:532`): perceived relevance weights, perceived reasoning success
probabilities, and perceived TX and RX strategy profiles. -/
structure SemanticPerception (ιK ιJ ιD ιA : Type*) where
  /-- Perceived semantic relevance weights $\widehat{w}_{kr}^{(j)}$. -/
  relevance : ιK → ιJ → ιD → ℝ
  /-- Perceived reasoning success probabilities $P(\tau_{kj} \le \tau^{\max})$. -/
  succProb : (ιK → ιD → StdSimplex ℝ ιA) → (ιJ → ιK → StdSimplex ℝ (Fin 4)) → ιK → ιJ → ℝ
  /-- Perceived TX strategy profile $\widehat{\pi}_l$. -/
  perceivedTx : ιK → ιD → StdSimplex ℝ ιA
  /-- Perceived RX strategy profile $\widehat{\pi}_f$. -/
  perceivedRx : ιJ → ιK → StdSimplex ℝ (Fin 4)

/-- Second-level Stackelberg hypergame associated with a `SemanticNetwork`, equipped with coupled
global bandwidth feasibility `SemanticNetwork.IsTxFeasible` and coupled local/CC compute
feasibility `SemanticNetwork.IsRxFeasible`. -/
noncomputable def semanticHypergame
    [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (trueSuccProb :
      (ιK → ιD → StdSimplex ℝ ιA) → (ιJ → ιK → StdSimplex ℝ (Fin 4)) → ιK → ιJ → ℝ)
    (leaderBelief : ιK → SemanticPerception ιK ιJ ιD ιA)
    (followerBelief : ιJ → SemanticPerception ιK ιJ ιD ιA) :
    SecondLevelHypergame ιK ιJ (fun _ ↦ ιD → StdSimplex ℝ ιA)
      (fun _ ↦ ιK → StdSimplex ℝ (Fin 4))
      (SemanticPerception ιK ιJ ιD ιA) (SemanticPerception ιK ιJ ιD ιA) where
  trueLeaderFeasible := net.IsTxFeasible
  trueFollowerFeasible := net.IsRxFeasible
  trueLeaderUtil := fun k πl πf ↦ net.txUtility πl πf k
  trueFollowerUtil := fun j πl πf ↦ net.rxUtility πf (trueSuccProb πl πf) j
  leaderBelief := leaderBelief
  followerBelief := followerBelief
  leaderSubjLeaderFeasible := fun _ θ πl ↦
    ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).IsTxFeasible πl
  leaderSubjFollowerFeasible := fun _ _ πf ↦ net.IsRxFeasible πf
  leaderSubjLeaderUtil := fun _ θ k₀ πl πf ↦
    ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).txUtility πl πf k₀
  leaderSubjFollowerUtil := fun _ θ j πl πf ↦
    ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).rxUtility
      πf (θ.succProb πl πf) j
  followerSubjLeaderFeasible := fun _ θ πl ↦
    ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).IsTxFeasible πl
  followerSubjFollowerFeasible := fun _ _ πf ↦ net.IsRxFeasible πf
  followerSubjLeaderUtil := fun _ θ k πl πf ↦
    ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).txUtility πl πf k
  followerSubjFollowerUtil := fun _ θ j₀ πl πf ↦
    ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).rxUtility
      πf (θ.succProb πl πf) j₀

/-- HSE predicate witnessed directly by each node's stored perceived strategy profiles
`(perceivedTx, perceivedRx)` inside `SemanticPerception`. -/
def IsPerceivedStrategyHSE
    [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
    [DecidableEq ιK] [DecidableEq ιJ]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (trueSuccProb :
      (ιK → ιD → StdSimplex ℝ ιA) → (ιJ → ιK → StdSimplex ℝ (Fin 4)) → ιK → ιJ → ℝ)
    (leaderBelief : ιK → SemanticPerception ιK ιJ ιD ιA)
    (followerBelief : ιJ → SemanticPerception ιK ιJ ιD ιA)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) : Prop :=
  let H := semanticHypergame net trueSuccProb leaderBelief followerBelief
  (∀ k, H.IsLeaderSubjNE k πl (leaderBelief k).perceivedTx (leaderBelief k).perceivedRx) ∧
  (∀ j, H.IsFollowerSubjNE j (followerBelief j).perceivedTx πf (followerBelief j).perceivedRx)

/-- Logical characterization of `IsPerceivedStrategyHSE`. -/
@[simp, grind =]
theorem isPerceivedStrategyHSE_iff
    [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
    [DecidableEq ιK] [DecidableEq ιJ]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (trueSuccProb :
      (ιK → ιD → StdSimplex ℝ ιA) → (ιJ → ιK → StdSimplex ℝ (Fin 4)) → ιK → ιJ → ℝ)
    (leaderBelief : ιK → SemanticPerception ιK ιJ ιD ιA)
    (followerBelief : ιJ → SemanticPerception ιK ιJ ιD ιA)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    IsPerceivedStrategyHSE net trueSuccProb leaderBelief followerBelief πl πf ↔
      (∀ k, (semanticHypergame net trueSuccProb leaderBelief followerBelief).IsLeaderSubjNE
        k πl (leaderBelief k).perceivedTx (leaderBelief k).perceivedRx) ∧
      (∀ j, (semanticHypergame net trueSuccProb leaderBelief followerBelief).IsFollowerSubjNE
        j (followerBelief j).perceivedTx πf (followerBelief j).perceivedRx) := by rfl

/-- Any `IsPerceivedStrategyHSE` profile is an `IsHSE` of `semanticHypergame`. -/
theorem isPerceivedStrategyHSE_implies_isHSE
    [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
    [DecidableEq ιK] [DecidableEq ιJ]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (trueSuccProb :
      (ιK → ιD → StdSimplex ℝ ιA) → (ιJ → ιK → StdSimplex ℝ (Fin 4)) → ιK → ιJ → ℝ)
    (leaderBelief : ιK → SemanticPerception ιK ιJ ιD ιA)
    (followerBelief : ιJ → SemanticPerception ιK ιJ ιD ιA)
    {πl : ιK → ιD → StdSimplex ℝ ιA} {πf : ιJ → ιK → StdSimplex ℝ (Fin 4)}
    (h : IsPerceivedStrategyHSE net trueSuccProb leaderBelief followerBelief πl πf) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).IsHSE πl πf :=
  ⟨fun k ↦ (leaderBelief k).perceivedTx, fun k ↦ (leaderBelief k).perceivedRx,
    fun j ↦ (followerBelief j).perceivedTx, fun j ↦ (followerBelief j).perceivedRx, h.1, h.2⟩

section SemanticHypergameAPI

variable [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA] [Fintype ιC]
  (net : SemanticNetwork ιK ιJ ιD ιA ιC)
  (trueSuccProb :
    (ιK → ιD → StdSimplex ℝ ιA) → (ιJ → ιK → StdSimplex ℝ (Fin 4)) → ιK → ιJ → ℝ)
  (leaderBelief : ιK → SemanticPerception ιK ιJ ιD ιA)
  (followerBelief : ιJ → SemanticPerception ιK ιJ ιD ιA)

/-- True leader feasibility constraint of `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_trueLeaderFeasible :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).trueLeaderFeasible =
      net.IsTxFeasible := by rfl

/-- True follower feasibility constraint of `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_trueFollowerFeasible :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).trueFollowerFeasible =
      net.IsRxFeasible := by rfl

/-- Subjective leader feasibility constraint evaluated by a leader in `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_leaderSubjLeaderFeasible (k : ιK) (θ : SemanticPerception ιK ιJ ιD ιA)
    (πl : ιK → ιD → StdSimplex ℝ ιA) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).leaderSubjLeaderFeasible
        k θ πl =
      ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).IsTxFeasible
        πl := by rfl

/-- Subjective follower feasibility constraint evaluated by a leader in `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_leaderSubjFollowerFeasible (k : ιK)
    (θ : SemanticPerception ιK ιJ ιD ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).leaderSubjFollowerFeasible
        k θ πf =
      net.IsRxFeasible πf := by rfl

/-- Subjective leader feasibility constraint evaluated by a follower in `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_followerSubjLeaderFeasible (j : ιJ)
    (θ : SemanticPerception ιK ιJ ιD ιA) (πl : ιK → ιD → StdSimplex ℝ ιA) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).followerSubjLeaderFeasible
        j θ πl =
      ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).IsTxFeasible
        πl := by rfl

/-- Subjective follower feasibility constraint evaluated by a follower in `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_followerSubjFollowerFeasible (j : ιJ)
    (θ : SemanticPerception ιK ιJ ιD ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).followerSubjFollowerFeasible
        j θ πf =
      net.IsRxFeasible πf := by rfl

/-- True leader utility of `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_trueLeaderUtil (k : ιK) (πl : ιK → ιD → StdSimplex ℝ ιA)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).trueLeaderUtil k πl πf =
      net.txUtility πl πf k := by rfl

/-- True follower utility of `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_trueFollowerUtil (j : ιJ) (πl : ιK → ιD → StdSimplex ℝ ιA)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).trueFollowerUtil j πl πf =
      net.rxUtility πf (trueSuccProb πl πf) j := by rfl

/-- Leader belief evaluation of `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_leaderBelief (k : ιK) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).leaderBelief k =
      leaderBelief k := by rfl

/-- Follower belief evaluation of `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_followerBelief (j : ιJ) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).followerBelief j =
      followerBelief j := by rfl

/-- Subjective leader utility evaluated by a leader in `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_leaderSubjLeaderUtil (k : ιK) (θ : SemanticPerception ιK ιJ ιD ιA)
    (k₀ : ιK) (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).leaderSubjLeaderUtil
        k θ k₀ πl πf =
      ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).txUtility
        πl πf k₀ := by rfl

/-- Subjective follower utility evaluated by a leader in `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_leaderSubjFollowerUtil (k : ιK) (θ : SemanticPerception ιK ιJ ιD ιA)
    (j : ιJ) (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).leaderSubjFollowerUtil
        k θ j πl πf =
      ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).rxUtility
        πf (θ.succProb πl πf) j := by rfl

/-- Subjective leader utility evaluated by a follower in `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_followerSubjLeaderUtil (j : ιJ) (θ : SemanticPerception ιK ιJ ιD ιA)
    (k : ιK) (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).followerSubjLeaderUtil
        j θ k πl πf =
      ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).txUtility
        πl πf k := by rfl

/-- Subjective follower utility evaluated by a follower in `semanticHypergame`. -/
@[simp, grind =]
theorem semanticHypergame_followerSubjFollowerUtil (j : ιJ) (θ : SemanticPerception ιK ιJ ιD ιA)
    (j₀ : ιJ) (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).followerSubjFollowerUtil
        j θ j₀ πl πf =
      ({ net with relevance := θ.relevance } : SemanticNetwork ιK ιJ ιD ιA ιC).rxUtility
        πf (θ.succProb πl πf) j₀ := by rfl

/-- Exact perception of relevance weights and success probabilities yields complete info. -/
theorem isCompleteInfo_semanticHypergame
    (hL_rel : ∀ k, (leaderBelief k).relevance = net.relevance)
    (hL_prob : ∀ k, (leaderBelief k).succProb = trueSuccProb)
    (hF_rel : ∀ j, (followerBelief j).relevance = net.relevance)
    (hF_prob : ∀ j, (followerBelief j).succProb = trueSuccProb) :
    (semanticHypergame net trueSuccProb leaderBelief followerBelief).IsCompleteInfo := by
  rw [SecondLevelHypergame.isCompleteInfo_iff]
  refine ⟨fun k _ _ _ ↦ ?_, fun k _ _ _ ↦ ?_, fun j _ _ _ ↦ ?_, fun j _ _ _ ↦ ?_,
    fun k _ ↦ ?_, fun k _ ↦ ?_, fun j _ ↦ ?_, fun j _ ↦ ?_⟩ <;>
    simp [hL_rel, hL_prob, hF_rel, hF_prob]

end SemanticHypergameAPI

section ConcreteWitness

private noncomputable def witnessNetwork :
    SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) where
  relevance := fun k j r ↦ if k = j ∧ r = 0 then (3 / 4 : ℝ) else (1 / 2 : ℝ)
  cycles := fun _ _ _ ↦ 1
  localCap := fun _ ↦ 10
  ccCap := 100
  ccReserved := fun _ ↦ 20
  bandwidth := 10
  rxPower := fun _ ↦ 1
  noisePSD := 1
  channelScale := 1
  symbolPeriod := 1
  dropPenalty := 2
  failPenalty := 3
  delayMax := 10
  alpha1 := 1 / 2
  alpha2 := 1 / 2
  txBits := fun a ↦ (a.val : ℝ) + 1
  channelDist := fun _ _ _ ↦ StdSimplex.barycenter
  channelLik := fun _ _ _ ↦ 1 / 2
  modeError := fun d _ _ _ ↦ if d = 1 then (1 / 2 : ℝ) else 1

private noncomputable def witnessTrueSuccProb
    (πl : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2))
    (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) (k j : Fin 2) : ℝ :=
  if witnessNetwork.reasoningDelay πl πf k j witnessNetwork.bandwidth ≤ witnessNetwork.delayMax
  then 1 else 0

private noncomputable def witnessLeaderBelief :
    Fin 2 → SemanticPerception (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun _ ↦
    { relevance := fun _ _ _ ↦ 1 / 4
      succProb := fun _ πf' k j ↦ (πf' j k).weights 0
      perceivedTx := fun _ _ ↦ StdSimplex.single 0
      perceivedRx := fun _ _ ↦ StdSimplex.single 0 }

private noncomputable def witnessFollowerBelief :
    Fin 2 → SemanticPerception (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
  fun _ ↦
    { relevance := fun _ _ _ ↦ 3 / 5
      succProb := fun _ _ _ _ ↦ 1
      perceivedTx := fun _ _ ↦ StdSimplex.single 0
      perceivedRx := fun _ _ ↦ StdSimplex.single 1 }

private lemma simplex_sum_weights {ι : Type*} [Fintype ι] (s : StdSimplex ℝ ι) :
    ∑ i : ι, s.weights i = 1 :=
  (StdSimplex.mem_range_toFun_comp_weights_iff.mp ⟨s, rfl⟩).2

private lemma witness_standingAssumptions : witnessNetwork.StandingAssumptions := by
  rw [SemanticNetwork.standingAssumptions_iff]
  refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k j r; dsimp [witnessNetwork]; split_ifs <;> norm_num
  all_goals intros; dsimp [witnessNetwork]; first | (norm_num; done) | positivity

private lemma witness_txFeasible_single0 (w : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hw1 : ∀ k j r, w k j r ≤ 1) :
    ({ witnessNetwork with relevance := w } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)).IsTxFeasible
      (fun _ _ ↦ StdSimplex.single 0) := by
  rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
  simp only [SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single, Fin.sum_univ_two,
    Fintype.card_fin]
  dsimp [witnessNetwork]
  norm_num
  linarith [hw1 0 0 0, hw1 0 1 0, hw1 0 0 1, hw1 0 1 1,
    hw1 1 0 0, hw1 1 1 0, hw1 1 0 1, hw1 1 1 1]

private lemma witness_rxFeasible_all (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) :
    witnessNetwork.IsRxFeasible πf := by
  rw [SemanticNetwork.isRxFeasible_iff]
  have hw_le : ∀ (s : StdSimplex ℝ (Fin 4)) (d : Fin 4), s.weights d ≤ 1 := fun s d ↦ by
    rw [← simplex_sum_weights s]
    exact Finset.single_le_sum (fun i _ ↦ s.nonneg i) (Finset.mem_univ d)
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [SemanticNetwork.rxLocalComputeLoad_def]; dsimp [witnessNetwork]
    simp only [Fin.sum_univ_two, one_add_one_eq_two]
    linarith [hw_le (πf j 0) 1, hw_le (πf j 1) 1]
  · rw [SemanticNetwork.rxCcComputeLoad_def]; dsimp [witnessNetwork]
    simp only [Fin.sum_univ_two, one_add_one_eq_two]
    linarith [hw_le (πf 0 0) 2, hw_le (πf 1 0) 2, hw_le (πf 0 1) 2, hw_le (πf 1 1) 2]

private lemma witness_tx_single_opt (w : Fin 2 → Fin 2 → Fin 2 → ℝ)
    (hw : ∀ k j r, 0 ≤ w k j r) (k₀ : Fin 2)
    (πlAlt : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2))
    (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4))
    (hmatch : πlAlt k₀ = fun _ ↦ StdSimplex.single 0) (y : Fin 2 → StdSimplex ℝ (Fin 2)) :
    ({ witnessNetwork with relevance := w } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)).txUtility
          πlAlt πf k₀ ≤
      ({ witnessNetwork with relevance := w } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)).txUtility
          (Function.update πlAlt k₀ y) πf k₀ := by
  rw [SemanticNetwork.txUtility_def, SemanticNetwork.txUtility_def]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by dsimp [witnessNetwork]; norm_num)) le_rfl
  simp only [SemanticNetwork.txAvgWeightedBits_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_left ?_ (hw k₀ j r)) (by positivity)
  simp only [SemanticNetwork.txExpectedBits_def, Function.update_self, hmatch,
    StdSimplex.weights_single]
  dsimp [witnessNetwork]
  have hsum : (y r).weights 0 + (y r).weights 1 = 1 := by
    rw [← Fin.sum_univ_two]; exact simplex_sum_weights (y r)
  have hy1 : 0 ≤ (y r).weights 1 := (y r).nonneg 1
  simp [Fin.sum_univ_two]; linarith

private lemma witness_leader_rx_opt (j : Fin 2) (πfAlt : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4))
    (hmatch : πfAlt j = fun _ ↦ StdSimplex.single 0) (z : Fin 2 → StdSimplex ℝ (Fin 4)) :
    ({ witnessNetwork with relevance := fun _ _ _ ↦ 1 / 4 } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)).rxUtility
          πfAlt (fun k j' ↦ (πfAlt j' k).weights 0) j ≤
      ({ witnessNetwork with relevance := fun _ _ _ ↦ 1 / 4 } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)).rxUtility
          (Function.update πfAlt j z)
          (fun k j' ↦ ((Function.update πfAlt j z) j' k).weights 0) j := by
  rw [SemanticNetwork.rxUtility_def, SemanticNetwork.rxUtility_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [SemanticNetwork.reconError_def, SemanticNetwork.reconError_def, hmatch, Function.update_self]
  dsimp [witnessNetwork]
  simp only [StdSimplex.weights_single, Fin.sum_univ_two]
  have hsum : ∑ d : Fin 4, (z k).weights d = 1 := simplex_sum_weights (z k)
  rw [Fin.sum_univ_four] at hsum
  have hw : ∀ d, 0 ≤ (z k).weights d := (z k).nonneg
  have hw0_le : (z k).weights 0 ≤ 1 := by linarith [hw 0, hw 1, hw 2, hw 3]
  have hrec : 1 / 4 + 1 / 4 * (z k).weights 0 ≤
      (z k).weights 0 * (1 / 4 * 1 + 1 / 4 * 1) +
        (z k).weights 1 * (1 / 4 * (1 / 2) + 1 / 4 * (1 / 2)) +
        (z k).weights 2 * (1 / 4 * 1 + 1 / 4 * 1) +
        (z k).weights 3 * (1 / 4 * 2 + 1 / 4 * 2) := by
    linarith [hw 0, hw 1, hw 2, hw 3]
  have hquad : 0 ≤ (1 - (z k).weights 0) * (10 - (z k).weights 0) :=
    mul_nonneg (sub_nonneg.mpr hw0_le) (by linarith [hw 0])
  have hleft : (Finsupp.single (0 : Fin 4) (1 : ℝ)) 0 * ((Finsupp.single (0 : Fin 4) (1 : ℝ)) 0 *
      (1 / 4 * 1 + 1 / 4 * 1) + (Finsupp.single (0 : Fin 4) (1 : ℝ)) 1 *
      (1 / 4 * (1 / 2) + 1 / 4 * (1 / 2)) + (Finsupp.single (0 : Fin 4) (1 : ℝ)) 2 *
      (1 / 4 * 1 + 1 / 4 * 1) + (Finsupp.single (0 : Fin 4) (1 : ℝ)) 3 *
      (1 / 4 * 2 + 1 / 4 * 2)) + (1 - (Finsupp.single (0 : Fin 4) (1 : ℝ)) 0) * 3 = 1 / 2 := by
    norm_num
  rw [hleft]; nlinarith [hw 0]

private lemma witness_follower_rx_opt (j : Fin 2) (πfAlt : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4))
    (hmatch : πfAlt j = fun _ ↦ StdSimplex.single 1) (z : Fin 2 → StdSimplex ℝ (Fin 4)) :
    ({ witnessNetwork with relevance := fun _ _ _ ↦ 3 / 5 } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)).rxUtility
          πfAlt (fun _ _ ↦ 1) j ≤
      ({ witnessNetwork with relevance := fun _ _ _ ↦ 3 / 5 } :
        SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2)).rxUtility
          (Function.update πfAlt j z) (fun _ _ ↦ 1) j := by
  rw [SemanticNetwork.rxUtility_def, SemanticNetwork.rxUtility_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [one_mul, sub_self, zero_mul, add_zero]
  rw [SemanticNetwork.reconError_def, SemanticNetwork.reconError_def, hmatch]
  simp only [Function.update_self, StdSimplex.weights_single, Fin.sum_univ_two]
  dsimp [witnessNetwork]
  have hw : ∀ d, 0 ≤ (z k).weights d := (z k).nonneg
  have hsum : ∑ d : Fin 4, (z k).weights d = 1 := simplex_sum_weights (z k)
  rw [Fin.sum_univ_four] at hsum
  norm_num
  nlinarith [hw 0, hw 1, hw 2, hw 3]

/-- Intended-domain HSE non-vacuity witness on a concrete 2-TX, 2-RX semantic hypergame under
coupled feasibility constraints: there exists a 2-TX, 2-RX `SemanticNetwork` satisfying all
standing assumptions together with valid `[0, 1]`-valued link success probabilities, non-trivial
beliefs (where `(leaderBelief 0).perceivedRx ≠ πf`), and jointly feasible TX/RX strategies forming a
genuine `IsPerceivedStrategyHSE` (and hence `IsHSE`) under incomplete information. -/
theorem exists_inhabited_HSE_semanticHypergame :
    ∃ (net : SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      (trueSuccProb :
        (Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2)) →
        (Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)) → Fin 2 → Fin 2 → ℝ)
      (leaderBelief followerBelief :
        Fin 2 → SemanticPerception (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      (πl : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2))
      (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
      net.StandingAssumptions ∧
      (∀ πl' πf' k j, trueSuccProb πl' πf' k j ∈ Set.Icc (0 : ℝ) 1) ∧
      net.IsTxFeasible πl ∧
      net.IsRxFeasible πf ∧
      IsPerceivedStrategyHSE net trueSuccProb leaderBelief followerBelief πl πf ∧
      (semanticHypergame net trueSuccProb leaderBelief followerBelief).IsHSE πl πf ∧
      (∀ k, (leaderBelief k).perceivedRx ≠ πf) ∧
      ¬ (semanticHypergame net trueSuccProb leaderBelief followerBelief).IsCompleteInfo := by
  let πl₀ : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
  let πf₁ : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 1
  have hPer :
      IsPerceivedStrategyHSE witnessNetwork witnessTrueSuccProb
        witnessLeaderBelief witnessFollowerBelief πl₀ πf₁ := by
    refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
    · rw [SecondLevelHypergame.isLeaderSubjNE_iff]
      simp only [semanticHypergame_leaderSubjLeaderFeasible,
        semanticHypergame_leaderSubjFollowerFeasible, semanticHypergame_leaderSubjLeaderUtil,
        semanticHypergame_leaderSubjFollowerUtil, semanticHypergame_leaderBelief,
        witnessLeaderBelief]
      rw [show Function.update (fun _ _ ↦ StdSimplex.single (0 : Fin 2)) k (πl₀ k) = πl₀ by
        ext; simp [Function.update, πl₀]]
      refine ⟨witness_txFeasible_single0 _ (fun _ _ _ ↦ by norm_num),
        witness_rxFeasible_all _,
        fun k₀ y _ ↦ witness_tx_single_opt _ (fun _ _ _ ↦ by norm_num) k₀ πl₀ _ rfl y,
        fun j z _ ↦ witness_leader_rx_opt j _ rfl z⟩
    · rw [SecondLevelHypergame.isFollowerSubjNE_iff]
      simp only [semanticHypergame_followerSubjLeaderFeasible,
        semanticHypergame_followerSubjFollowerFeasible, semanticHypergame_followerSubjLeaderUtil,
        semanticHypergame_followerSubjFollowerUtil, semanticHypergame_followerBelief,
        witnessFollowerBelief]
      rw [show Function.update (fun _ _ ↦ StdSimplex.single (1 : Fin 4)) j (πf₁ j) = πf₁ by
        ext; simp [Function.update, πf₁]]
      refine ⟨witness_txFeasible_single0 _ (fun _ _ _ ↦ by norm_num),
        witness_rxFeasible_all _,
        fun k y _ ↦ witness_tx_single_opt _ (fun _ _ _ ↦ by norm_num) k πl₀ _ rfl y,
        fun j₀ z _ ↦ witness_follower_rx_opt j₀ _ rfl z⟩
  have hHSE :
      (semanticHypergame witnessNetwork witnessTrueSuccProb
        witnessLeaderBelief witnessFollowerBelief).IsHSE πl₀ πf₁ :=
    isPerceivedStrategyHSE_implies_isHSE witnessNetwork witnessTrueSuccProb
      witnessLeaderBelief witnessFollowerBelief hPer
  have hMismatch : ∀ k, (witnessLeaderBelief k).perceivedRx ≠ πf₁ := fun k heq ↦ by
    have hval := congrArg (fun f : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) ↦ (f 0 0).weights 0) heq
    simp [witnessLeaderBelief, πf₁, StdSimplex.weights_single] at hval
  have hIncomp :
      ¬ (semanticHypergame witnessNetwork witnessTrueSuccProb
        witnessLeaderBelief witnessFollowerBelief).IsCompleteInfo := by
    intro hcomp
    have heq := hcomp.1 0 0 πl₀ πf₁
    dsimp only [πl₀, πf₁] at heq
    simp only [semanticHypergame_leaderSubjLeaderUtil, semanticHypergame_leaderBelief,
      witnessLeaderBelief, semanticHypergame_trueLeaderUtil, SemanticNetwork.txUtility_def,
      SemanticNetwork.txAvgWeightedBits_def, SemanticNetwork.txExpectedBits_def,
      SemanticNetwork.semanticSurprise_def, witnessNetwork, StdSimplex.weights_single] at heq
    norm_num [Fin.sum_univ_two] at heq
  refine ⟨witnessNetwork, witnessTrueSuccProb, witnessLeaderBelief, witnessFollowerBelief,
    πl₀, πf₁, witness_standingAssumptions, ?_,
    witness_txFeasible_single0 witnessNetwork.relevance
      (fun k j r ↦ by dsimp [witnessNetwork]; split_ifs <;> norm_num),
    witness_rxFeasible_all πf₁, hPer, hHSE, hMismatch, hIncomp⟩
  intro πl' πf' k j; dsimp [witnessTrueSuccProb]; split_ifs <;> norm_num

end ConcreteWitness

end SemanticHypergame

section MisperceptionAndSwapLearning

/-- Two-player misperception function measuring the aggregate absolute utility discrepancy over a
finite outcome space `ιS` between true utilities `uTrue` and perceived utilities `uPerc θ`. -/
def misperceptionBA {ιS Θ : Type*} [Fintype ιS]
    (uTrue : ιS → ℝ) (uPerc : ιS → Θ → ℝ) (θ : Θ) : ℝ :=
  ∑ s : ιS, |uTrue s - uPerc s θ|

/-- Definitional formula for `misperceptionBA`. -/
theorem misperceptionBA_def {ιS Θ : Type*} [Fintype ιS]
    (uTrue : ιS → ℝ) (uPerc : ιS → Θ → ℝ) (θ : Θ) :
    misperceptionBA uTrue uPerc θ = ∑ s : ιS, |uTrue s - uPerc s θ| := by rfl

/-- `misperceptionBA` is always nonnegative. -/
theorem misperceptionBA_nonneg {ιS Θ : Type*} [Fintype ιS]
    (uTrue : ιS → ℝ) (uPerc : ιS → Θ → ℝ) (θ : Θ) :
    0 ≤ misperceptionBA uTrue uPerc θ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- `misperceptionBA` vanishes iff perceived and true utilities agree on every outcome. -/
@[simp, grind =]
theorem misperceptionBA_eq_zero_iff {ιS Θ : Type*} [Fintype ιS]
    (uTrue : ιS → ℝ) (uPerc : ιS → Θ → ℝ) (θ : Θ) :
    misperceptionBA uTrue uPerc θ = 0 ↔ ∀ s : ιS, uPerc s θ = uTrue s := by
  rw [misperceptionBA_def, Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ abs_nonneg _]
  refine ⟨fun h s ↦ ?_, fun h s _ ↦ by simp [h s]⟩
  exact (sub_eq_zero.mp (abs_eq_zero.mp (h s (Finset.mem_univ s)))).symm

/-- Pointwise decrease of outcome utility errors implies decrease of `misperceptionBA`. -/
theorem misperceptionBA_le_of_pointwise {ιS Θ : Type*} [Fintype ιS]
    (uTrue : ιS → ℝ) (uPerc : ιS → Θ → ℝ) {θ₁ θ₂ : Θ}
    (h : ∀ s : ιS, |uTrue s - uPerc s θ₁| ≤ |uTrue s - uPerc s θ₂|) :
    misperceptionBA uTrue uPerc θ₁ ≤ misperceptionBA uTrue uPerc θ₂ :=
  Finset.sum_le_sum fun s _ ↦ h s

/-- Single gradient-descent swap-learning belief update step with step size `η`. -/
def swapLearningStep {Θ : Type*} [Sub Θ] [SMul ℝ Θ] (η : ℝ) (grad : Θ → Θ) (θ : Θ) : Θ :=
  θ - η • grad θ

/-- Definitional formula for `swapLearningStep`. -/
theorem swapLearningStep_def {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (η : ℝ) (grad : Θ → Θ) (θ : Θ) :
    swapLearningStep η grad θ = θ - η • grad θ := by rfl

/-- Zero step size leaves the belief invariant under `swapLearningStep`. -/
@[simp]
theorem swapLearningStep_zero {Θ : Type*} [AddGroup Θ] [SMulWithZero ℝ Θ]
    (grad : Θ → Θ) (θ : Θ) : swapLearningStep 0 grad θ = θ := by
  rw [swapLearningStep_def, zero_smul, sub_zero]

/-- Iterated swap-learning belief sequence generated from initial belief `θ₀`. -/
def swapLearningSeq {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (η : ℝ) (grad : Θ → Θ) (θ₀ : Θ) : ℕ → Θ
  | 0 => θ₀
  | t + 1 => swapLearningStep η grad (swapLearningSeq η grad θ₀ t)

/-- Initial iterate of `swapLearningSeq`. -/
@[simp, grind =]
theorem swapLearningSeq_zero {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (η : ℝ) (grad : Θ → Θ) (θ₀ : Θ) : swapLearningSeq η grad θ₀ 0 = θ₀ := by rfl

/-- Recursive step relation for `swapLearningSeq`. -/
@[simp, grind =]
theorem swapLearningSeq_succ {Θ : Type*} [Sub Θ] [SMul ℝ Θ]
    (η : ℝ) (grad : Θ → Θ) (θ₀ : Θ) (t : ℕ) :
    swapLearningSeq η grad θ₀ (t + 1) =
      swapLearningStep η grad (swapLearningSeq η grad θ₀ t) := by rfl

/-- Orthogonal projection of a real scalar onto the closed unit interval `[0, 1]`. -/
def projUnitInterval (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Definitional formula for `projUnitInterval`. -/
theorem projUnitInterval_def (x : ℝ) : projUnitInterval x = max 0 (min 1 x) := by rfl

/-- `projUnitInterval` is always nonnegative. -/
theorem projUnitInterval_nonneg (x : ℝ) : 0 ≤ projUnitInterval x := le_max_left 0 _

/-- `projUnitInterval` is always at most `1`. -/
theorem projUnitInterval_le_one (x : ℝ) : projUnitInterval x ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 x)

/-- Every value returned by `projUnitInterval` lies in `Set.Icc 0 1`. -/
theorem projUnitInterval_mem_Icc (x : ℝ) : projUnitInterval x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨projUnitInterval_nonneg x, projUnitInterval_le_one x⟩

/-- `projUnitInterval` acts as the identity on `Set.Icc 0 1`. -/
theorem projUnitInterval_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    projUnitInterval x = x := by rw [projUnitInterval_def, min_eq_right hx.2, max_eq_right hx.1]

/-- `projUnitInterval` is idempotent. -/
@[simp]
theorem projUnitInterval_idem (x : ℝ) :
    projUnitInterval (projUnitInterval x) = projUnitInterval x :=
  projUnitInterval_eq_self (projUnitInterval_mem_Icc x)

/-- `projUnitInterval` is monotone. -/
theorem projUnitInterval_mono {x y : ℝ} (hxy : x ≤ y) :
    projUnitInterval x ≤ projUnitInterval y :=
  max_le_max_left 0 (min_le_min_left 1 hxy)

/-- Projected gradient-descent swap-learning step onto `[0, 1]`. -/
def projectedSwapLearningStep (η : ℝ) (grad : ℝ → ℝ) (θ : ℝ) : ℝ :=
  projUnitInterval (swapLearningStep η grad θ)

/-- Definitional formula for `projectedSwapLearningStep`. -/
theorem projectedSwapLearningStep_def (η : ℝ) (grad : ℝ → ℝ) (θ : ℝ) :
    projectedSwapLearningStep η grad θ = projUnitInterval (swapLearningStep η grad θ) := by rfl

/-- Every iterate produced by `projectedSwapLearningStep` lies in `Set.Icc 0 1`. -/
theorem projectedSwapLearningStep_mem_Icc (η : ℝ) (grad : ℝ → ℝ) (θ : ℝ) :
    projectedSwapLearningStep η grad θ ∈ Set.Icc (0 : ℝ) 1 := projUnitInterval_mem_Icc _

/-- Iterated projected swap-learning sequence on `[0, 1]`. -/
def projectedSwapLearningSeq (η : ℝ) (grad : ℝ → ℝ) (θ₀ : ℝ) : ℕ → ℝ
  | 0 => θ₀
  | t + 1 => projectedSwapLearningStep η grad (projectedSwapLearningSeq η grad θ₀ t)

/-- Initial iterate of `projectedSwapLearningSeq`. -/
@[simp, grind =]
theorem projectedSwapLearningSeq_zero (η : ℝ) (grad : ℝ → ℝ) (θ₀ : ℝ) :
    projectedSwapLearningSeq η grad θ₀ 0 = θ₀ := by rfl

/-- Recursive step relation for `projectedSwapLearningSeq`. -/
@[simp, grind =]
theorem projectedSwapLearningSeq_succ (η : ℝ) (grad : ℝ → ℝ) (θ₀ : ℝ) (t : ℕ) :
    projectedSwapLearningSeq η grad θ₀ (t + 1) =
      projectedSwapLearningStep η grad (projectedSwapLearningSeq η grad θ₀ t) := by rfl

/-- All positive-time iterates of `projectedSwapLearningSeq` lie in `Set.Icc 0 1`. -/
theorem projectedSwapLearningSeq_mem_Icc_succ (η : ℝ) (grad : ℝ → ℝ) (θ₀ : ℝ) (t : ℕ) :
    projectedSwapLearningSeq η grad θ₀ (t + 1) ∈ Set.Icc (0 : ℝ) 1 :=
  projectedSwapLearningStep_mem_Icc η grad _

/-- If the initial belief lies in `[0, 1]`, the entire `projectedSwapLearningSeq` stays in
`[0, 1]`. -/
theorem projectedSwapLearningSeq_mem_Icc (η : ℝ) (grad : ℝ → ℝ) {θ₀ : ℝ}
    (hθ₀ : θ₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t : ℕ, projectedSwapLearningSeq η grad θ₀ t ∈ Set.Icc (0 : ℝ) 1
  | 0 => hθ₀
  | t + 1 => projectedSwapLearningSeq_mem_Icc_succ η grad θ₀ t

end MisperceptionAndSwapLearning

end Papers.arxiv_2409_17985
