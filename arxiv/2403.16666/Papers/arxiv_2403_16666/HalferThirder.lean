module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo S. Piva, Gabriel Ruffolo, "Revisiting
   the Sleeping Beauty problem", arXiv:2403.16666 (v1), https://arxiv.org/abs/2403.16666v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16666.InducedProbability

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Halfer and Thirder Induced-Space Models for the Sleeping Beauty Problem

This module formalizes the Halfer and Thirder induced-probability models for the Sleeping Beauty
thought experiment from Sections 3 and 4 of Piva and Ruffolo (`arXiv:2403.16666v1`). Using the
induced-probability framework of `Papers.arxiv_2403_16666.InducedProbability`, we compute:
- the Halfer joint probabilities on $\Omega_C \times \mathcal{B}$, the Monday and Tuesday
  projections for the experimentalists, the Principle of Indifference equality across projections,
  and Sleeping Beauty's conditional credence $p(H \mid W) = p(T \mid W) = 1/2$;
- the Thirder joint probabilities on $\Omega_{C,D} \times \mathcal{A}$, the experimentalists'
  day-conditioned joint credences (proving exact agreement with the Halfer experimentalists),
  Sleeping Beauty's conditional credence $p(H \mid A) = 1/3$ and $p(T \mid A) = 2/3$, and Elga's
  indifference identity across awakened coin-day states.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_16666.Coin`, `Papers.arxiv_2403_16666.Day`,
  `Papers.arxiv_2403_16666.AwakeningStatus`, `Papers.arxiv_2403_16666.AwakeningSchedule`,
  `Papers.arxiv_2403_16666.CoinDay`: finite sample and outcome spaces for the Sleeping Beauty
  experiment.
- `Papers.arxiv_2403_16666.halferMap`, `Papers.arxiv_2403_16666.projMonday`,
  `Papers.arxiv_2403_16666.projTuesday`, `Papers.arxiv_2403_16666.halferAwakeEvent`:
  Halfer awakening-schedule map, day projections, and awakening event, together with
  `halfer_indifference_equality`, `halfer_prob_awake`, `halfer_sb_credence_heads`, and
  `halfer_sb_credence_tails`.
- `Papers.arxiv_2403_16666.thirderMap`,
  `Papers.arxiv_2403_16666.thirderCondCoinAwakeGivenDay`: Thirder awakening map and
  day-conditioned joint credence, together with `thirder_experimentalist_eq_halfer`,
  `thirder_prob_awake`, `thirder_sb_credence_heads`, `thirder_sb_credence_tails`, and
  `elga_indifference_equality`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{eq:sample_example}`,
  `\label{eq:probs_halfer}`: `Coin`, `AwakeningSchedule`, `halferMap`, and the 8 joint
  probabilities `halfer_joint_*`.
- `\label{subsec:halfer_experimentalists}`, `\label{eq:T_joint_probs}`: `projMonday`, `projTuesday`,
  marginal probabilities `halfer_monday_prob_*`, `halfer_tuesday_prob_*`, joint probabilities
  `halfer_monday_joint_*`, `halfer_tuesday_joint_*`, and `halfer_indifference_equality`.
- `\label{subsec:halfer_SB}`, `\label{eq:credence_halfer}`: `halferAwakeEvent`,
  `halfer_prob_awake`, `halfer_sb_credence_heads`, `halfer_sb_credence_tails`.
- `\label{eq:sample_space_coin_day}`,
  `\label{eq:thirder_probs}`: `Day`, `AwakeningStatus`, `CoinDay`, `thirderMap`, and the 8 joint
  probabilities `thirder_joint_*`.
- `\label{subsec:thirder_experimentalists}`, `\label{eq:joint_probs_thirder}`:
  `thirderCondCoinAwakeGivenDay`, the 8 day-conditioned probabilities `thirder_cond_*`, and
  `thirder_experimentalist_eq_halfer`.
- `\label{subsec:thirer_SB}`, `\label{eq:credence_thirder}`: `thirder_prob_awake`,
  `thirder_sb_credence_heads`, `thirder_sb_credence_tails`, `thirder_sb_credence_heads_tuesday`.
- `\label{subsec:issue_thirder}`, `\label{eq:Elga_probs}`: `elga_cond_heads_monday`,
  `elga_cond_tails_monday`, `elga_cond_tails_tuesday`, `elga_indifference_equality`, and
  `thirder_marginal_coin_heads`.

## Formalization Notes

In `main.tex`, `\eqref{def:function_coin_day}` swaps the labels
`(T, Mo)` and `(H, Tu)` relative to the experiment description in Section 1, the joint
probabilities `\eqref{eq:thirder_probs}`, and the causal correlations in Section 5; `thirderMap`
uses the consistent specification `(H, Mo) ↦ awake`, `(T, Mo) ↦ awake`, `(H, Tu) ↦ asleep`,
`(T, Tu) ↦ awake`. Likewise, `\eqref{eq:joint_probs_thirder}` contains duplicate row labels while
the accompanying text explicitly notes agreement with `\eqref{eq:M_joint_probs}` and
`\eqref{eq:T_joint_probs}`; `thirderCondCoinAwakeGivenDay` formalizes the intended Monday and
Tuesday conditional joint probabilities. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_16666

/-! ### Domain types for the Sleeping Beauty experiment -/

/-- Possible outcomes of tossing the fair coin (`H` for Heads, `T` for Tails). -/
inductive Coin
  | heads
  | tails
  deriving DecidableEq, Repr

/-- Finite enumeration of the two coin faces `Coin.heads` and `Coin.tails`. -/
instance instFintypeCoin : Fintype Coin where
  elems := {.heads, .tails}
  complete c := by cases c <;> simp

/-- `Coin` is nonempty. -/
instance instNonemptyCoin : Nonempty Coin := ⟨.heads⟩

/-- The coin sample space has cardinality `2`. -/
@[simp]
theorem card_coin : Fintype.card Coin = 2 := rfl

/-- The two experimental days on which Sleeping Beauty may be awakened (`Mo` and `Tu`). -/
inductive Day
  | monday
  | tuesday
  deriving DecidableEq, Repr

/-- Finite enumeration of the two days `Day.monday` and `Day.tuesday`. -/
instance instFintypeDay : Fintype Day where
  elems := {.monday, .tuesday}
  complete d := by cases d <;> simp

/-- `Day` is nonempty. -/
instance instNonemptyDay : Nonempty Day := ⟨.monday⟩

/-- The day sample space has cardinality `2`. -/
@[simp]
theorem card_day : Fintype.card Day = 2 := rfl

/-- Awakening status of Sleeping Beauty on a given day (`A` for awake, `S` for asleep). -/
inductive AwakeningStatus
  | awake
  | asleep
  deriving DecidableEq, Repr

/-- Finite enumeration of the two awakening states `AwakeningStatus.awake` and
`AwakeningStatus.asleep`. -/
instance instFintypeAwakeningStatus : Fintype AwakeningStatus where
  elems := {.awake, .asleep}
  complete a := by cases a <;> simp

/-- `AwakeningStatus` is nonempty. -/
instance instNonemptyAwakeningStatus : Nonempty AwakeningStatus := ⟨.awake⟩

/-- The awakening status space has cardinality `2`. -/
@[simp]
theorem card_awakeningStatus : Fintype.card AwakeningStatus = 2 := rfl

/-- Binary awakening schedule `(b_M, b_T) : Bool × Bool` recording whether Sleeping Beauty is
awakened on Monday (`b_M`) and on Tuesday (`b_T`), corresponding to
`{(0, 0), (1, 0), (0, 1), (1, 1)}`. -/
abbrev AwakeningSchedule := Bool × Bool

/-- The awakening schedule space has cardinality `4`. -/
theorem card_awakeningSchedule : Fintype.card AwakeningSchedule = 4 := rfl

/-- Uniform joint sample space `Coin × Day` of coin-and-day pairs
`{(H, Mo), (T, Mo), (H, Tu), (T, Tu)}` used in the Thirder model. -/
abbrev CoinDay := Coin × Day

/-- The coin-and-day sample space has cardinality `4`. -/
theorem card_coinDay : Fintype.card CoinDay = 4 := rfl

/-! ### Section 3: Halfer perspective -/

/-- Awakening-schedule map `g : Coin → AwakeningSchedule` encoding the rules of the experiment
from the Halfer perspective: `Heads ↦ (true, false)` (Monday only) and `Tails ↦ (true, true)`
(both Monday and Tuesday). -/
def halferMap : Coin → AwakeningSchedule
  | .heads => (true, false)
  | .tails => (true, true)

/-- Definitional formula for `halferMap`. -/
theorem halferMap_def (c : Coin) :
    halferMap c = match c with | .heads => (true, false) | .tails => (true, true) := by
  unfold halferMap
  rfl

/-- Evaluation of `halferMap` on `Coin.heads`. -/
@[simp]
theorem halferMap_heads : halferMap .heads = (true, false) := by
  unfold halferMap
  rfl

/-- Evaluation of `halferMap` on `Coin.tails`. -/
@[simp]
theorem halferMap_tails : halferMap .tails = (true, true) := by
  unfold halferMap
  rfl

private lemma halfer_joint_eq_div (c : Coin) (s : AwakeningSchedule) :
    inducedJointProb halferMap {s} {c} =
      ((Finset.univ.filter
        (fun ω : Coin ↦ halferMap ω ∈ ({s} : Set AwakeningSchedule) ∧
          ω ∈ ({c} : Set Coin))).card : ℝ) / 2 := by
  rw [inducedJointProb_def, card_coin, Nat.cast_ofNat]

/-- Joint probability `p(H & (0, 0)) = 0` under `halferMap`. -/
theorem halfer_joint_heads_ff : inducedJointProb halferMap {(false, false)} {.heads} = 0 := by
  rw [halfer_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ ({(false, false)} : Set AwakeningSchedule) ∧
        ω ∈ ({.heads} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p(H & (1, 0)) = 1 / 2` under `halferMap`. -/
theorem halfer_joint_heads_tf : inducedJointProb halferMap {(true, false)} {.heads} = 1 / 2 := by
  rw [halfer_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ ({(true, false)} : Set AwakeningSchedule) ∧
        ω ∈ ({.heads} : Set Coin))).card = 1 := by decide
  rw [hc]; norm_num

/-- Joint probability `p(H & (0, 1)) = 0` under `halferMap`. -/
theorem halfer_joint_heads_ft : inducedJointProb halferMap {(false, true)} {.heads} = 0 := by
  rw [halfer_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ ({(false, true)} : Set AwakeningSchedule) ∧
        ω ∈ ({.heads} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p(H & (1, 1)) = 0` under `halferMap`. -/
theorem halfer_joint_heads_tt : inducedJointProb halferMap {(true, true)} {.heads} = 0 := by
  rw [halfer_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ ({(true, true)} : Set AwakeningSchedule) ∧
        ω ∈ ({.heads} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p(T & (0, 0)) = 0` under `halferMap`. -/
theorem halfer_joint_tails_ff : inducedJointProb halferMap {(false, false)} {.tails} = 0 := by
  rw [halfer_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ ({(false, false)} : Set AwakeningSchedule) ∧
        ω ∈ ({.tails} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p(T & (1, 0)) = 0` under `halferMap`. -/
theorem halfer_joint_tails_tf : inducedJointProb halferMap {(true, false)} {.tails} = 0 := by
  rw [halfer_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ ({(true, false)} : Set AwakeningSchedule) ∧
        ω ∈ ({.tails} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p(T & (0, 1)) = 0` under `halferMap`. -/
theorem halfer_joint_tails_ft : inducedJointProb halferMap {(false, true)} {.tails} = 0 := by
  rw [halfer_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ ({(false, true)} : Set AwakeningSchedule) ∧
        ω ∈ ({.tails} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p(T & (1, 1)) = 1 / 2` under `halferMap`. -/
theorem halfer_joint_tails_tt : inducedJointProb halferMap {(true, true)} {.tails} = 1 / 2 := by
  rw [halfer_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ ({(true, true)} : Set AwakeningSchedule) ∧
        ω ∈ ({.tails} : Set Coin))).card = 1 := by decide
  rw [hc]; norm_num

/-! #### Subsection 3.1: Halfer credence of experimentalists -/

/-- Monday projection `h_M : AwakeningSchedule → Bool` extracting Monday's awakening indicator. -/
def projMonday (s : AwakeningSchedule) : Bool := s.1

/-- Definitional formula for `projMonday`. -/
theorem projMonday_def (s : AwakeningSchedule) : projMonday s = s.1 := by
  unfold projMonday
  rfl

/-- Evaluation of `projMonday` on an explicit schedule pair `(m, t)`. -/
@[simp]
theorem projMonday_apply (m t : Bool) : projMonday (m, t) = m := by
  unfold projMonday
  rfl

/-- Tuesday projection `h_T : AwakeningSchedule → Bool` extracting Tuesday's awakening indicator. -/
def projTuesday (s : AwakeningSchedule) : Bool := s.2

/-- Definitional formula for `projTuesday`. -/
theorem projTuesday_def (s : AwakeningSchedule) : projTuesday s = s.2 := by
  unfold projTuesday
  rfl

/-- Evaluation of `projTuesday` on an explicit schedule pair `(m, t)`. -/
@[simp]
theorem projTuesday_apply (m t : Bool) : projTuesday (m, t) = t := by
  unfold projTuesday
  rfl

private lemma halfer_proj_point_eq_div (h : AwakeningSchedule → Bool) (b : Bool) :
    inducedPointProb (h ∘ halferMap) b =
      ((Finset.univ.filter (fun ω : Coin ↦ (h ∘ halferMap) ω = b)).card : ℝ) / 2 := by
  rw [inducedPointProb_def, card_coin, Nat.cast_ofNat]

/-- Marginal Monday awakening probability `p_M(A_M = 1) = 1`. -/
theorem halfer_monday_prob_true : inducedPointProb (projMonday ∘ halferMap) true = 1 := by
  rw [halfer_proj_point_eq_div]
  have hc : (Finset.univ.filter (fun ω : Coin ↦ (projMonday ∘ halferMap) ω = true)).card = 2 := by
    decide
  rw [hc]; norm_num

/-- Marginal Monday non-awakening probability `p_M(A_M = 0) = 0`. -/
theorem halfer_monday_prob_false : inducedPointProb (projMonday ∘ halferMap) false = 0 := by
  rw [halfer_proj_point_eq_div]
  have hc : (Finset.univ.filter (fun ω : Coin ↦ (projMonday ∘ halferMap) ω = false)).card = 0 := by
    decide
  rw [hc]; norm_num

/-- Marginal Tuesday awakening probability `p_T(A_T = 1) = 1 / 2`. -/
theorem halfer_tuesday_prob_true : inducedPointProb (projTuesday ∘ halferMap) true = 1 / 2 := by
  rw [halfer_proj_point_eq_div]
  have hc : (Finset.univ.filter (fun ω : Coin ↦ (projTuesday ∘ halferMap) ω = true)).card = 1 := by
    decide
  rw [hc]; norm_num

/-- Marginal Tuesday non-awakening probability `p_T(A_T = 0) = 1 / 2`. -/
theorem halfer_tuesday_prob_false : inducedPointProb (projTuesday ∘ halferMap) false = 1 / 2 := by
  rw [halfer_proj_point_eq_div]
  have hc : (Finset.univ.filter (fun ω : Coin ↦ (projTuesday ∘ halferMap) ω = false)).card = 1 := by
    decide
  rw [hc]; norm_num

private lemma halfer_proj_joint_eq_div (h : AwakeningSchedule → Bool) (c : Coin) (b : Bool) :
    inducedJointProb (h ∘ halferMap) {b} {c} =
      ((Finset.univ.filter
        (fun ω : Coin ↦ (h ∘ halferMap) ω ∈ ({b} : Set Bool) ∧
          ω ∈ ({c} : Set Coin))).card : ℝ) / 2 := by
  rw [inducedJointProb_def, card_coin, Nat.cast_ofNat]

/-- Halfer experimentalist joint probability `p_M(H & (A_M = 1)) = 1 / 2`. -/
theorem halfer_monday_joint_heads_true :
    inducedJointProb (projMonday ∘ halferMap) {true} {.heads} = 1 / 2 := by
  rw [halfer_proj_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ (projMonday ∘ halferMap) ω ∈ ({true} : Set Bool) ∧
        ω ∈ ({.heads} : Set Coin))).card = 1 := by decide
  rw [hc]; norm_num

/-- Halfer experimentalist joint probability `p_M(H & (A_M = 0)) = 0`. -/
theorem halfer_monday_joint_heads_false :
    inducedJointProb (projMonday ∘ halferMap) {false} {.heads} = 0 := by
  rw [halfer_proj_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ (projMonday ∘ halferMap) ω ∈ ({false} : Set Bool) ∧
        ω ∈ ({.heads} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Halfer experimentalist joint probability `p_M(T & (A_M = 1)) = 1 / 2`. -/
theorem halfer_monday_joint_tails_true :
    inducedJointProb (projMonday ∘ halferMap) {true} {.tails} = 1 / 2 := by
  rw [halfer_proj_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ (projMonday ∘ halferMap) ω ∈ ({true} : Set Bool) ∧
        ω ∈ ({.tails} : Set Coin))).card = 1 := by decide
  rw [hc]; norm_num

/-- Halfer experimentalist joint probability `p_M(T & (A_M = 0)) = 0`. -/
theorem halfer_monday_joint_tails_false :
    inducedJointProb (projMonday ∘ halferMap) {false} {.tails} = 0 := by
  rw [halfer_proj_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ (projMonday ∘ halferMap) ω ∈ ({false} : Set Bool) ∧
        ω ∈ ({.tails} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Halfer experimentalist joint probability `p_T(H & (A_T = 1)) = 0`. -/
theorem halfer_tuesday_joint_heads_true :
    inducedJointProb (projTuesday ∘ halferMap) {true} {.heads} = 0 := by
  rw [halfer_proj_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ (projTuesday ∘ halferMap) ω ∈ ({true} : Set Bool) ∧
        ω ∈ ({.heads} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Halfer experimentalist joint probability `p_T(H & (A_T = 0)) = 1 / 2`. -/
theorem halfer_tuesday_joint_heads_false :
    inducedJointProb (projTuesday ∘ halferMap) {false} {.heads} = 1 / 2 := by
  rw [halfer_proj_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ (projTuesday ∘ halferMap) ω ∈ ({false} : Set Bool) ∧
        ω ∈ ({.heads} : Set Coin))).card = 1 := by decide
  rw [hc]; norm_num

/-- Halfer experimentalist joint probability `p_T(T & (A_T = 1)) = 1 / 2`. -/
theorem halfer_tuesday_joint_tails_true :
    inducedJointProb (projTuesday ∘ halferMap) {true} {.tails} = 1 / 2 := by
  rw [halfer_proj_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ (projTuesday ∘ halferMap) ω ∈ ({true} : Set Bool) ∧
        ω ∈ ({.tails} : Set Coin))).card = 1 := by decide
  rw [hc]; norm_num

/-- Halfer experimentalist joint probability `p_T(T & (A_T = 0)) = 0`. -/
theorem halfer_tuesday_joint_tails_false :
    inducedJointProb (projTuesday ∘ halferMap) {false} {.tails} = 0 := by
  rw [halfer_proj_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : Coin ↦ (projTuesday ∘ halferMap) ω ∈ ({false} : Set Bool) ∧
        ω ∈ ({.tails} : Set Coin))).card = 0 := by decide
  rw [hc]; norm_num

/-- Principle of Indifference equality across the Halfer Monday and Tuesday projections:
`p_M(H & (A_M = 1)) = p_M(T & (A_M = 1)) = p_T(T & (A_T = 1)) = 1 / 2`. -/
theorem halfer_indifference_equality :
    inducedJointProb (projMonday ∘ halferMap) {true} {.heads} =
      inducedJointProb (projMonday ∘ halferMap) {true} {.tails} ∧
    inducedJointProb (projMonday ∘ halferMap) {true} {.tails} =
      inducedJointProb (projTuesday ∘ halferMap) {true} {.tails} ∧
    inducedJointProb (projTuesday ∘ halferMap) {true} {.tails} = 1 / 2 := by
  rw [halfer_monday_joint_heads_true, halfer_monday_joint_tails_true,
    halfer_tuesday_joint_tails_true]
  exact ⟨rfl, rfl, rfl⟩

/-! #### Subsection 3.2: Halfer credence of Sleeping Beauty -/

/-- The event `W = {(1, 0), (0, 1), (1, 1)}` in `AwakeningSchedule` that Sleeping Beauty is
awakened on Monday or Tuesday. -/
def halferAwakeEvent : Set AwakeningSchedule :=
  {(true, false), (false, true), (true, true)}

/-- Definitional characterization of `halferAwakeEvent`. -/
theorem halferAwakeEvent_def :
    halferAwakeEvent = {(true, false), (false, true), (true, true)} := by
  unfold halferAwakeEvent
  rfl

/-- Membership criterion for `halferAwakeEvent`. -/
@[simp]
theorem mem_halferAwakeEvent_iff (s : AwakeningSchedule) :
    s ∈ halferAwakeEvent ↔ s = (true, false) ∨ s = (false, true) ∨ s = (true, true) := by
  unfold halferAwakeEvent
  rfl

/-- Decidability of membership in `halferAwakeEvent`. -/
instance instDecidableMemHalferAwakeEvent : DecidablePred (· ∈ halferAwakeEvent) :=
  fun s ↦ decidable_of_iff (s = (true, false) ∨ s = (false, true) ∨ s = (true, true))
    (mem_halferAwakeEvent_iff s).symm

/-- Under `halferMap`, Sleeping Beauty awakens during the experiment with probability `p(W) = 1`. -/
theorem halfer_prob_awake : inducedEventProb halferMap halferAwakeEvent = 1 := by
  rw [inducedEventProb_def, card_coin]
  have hc : (Finset.univ.filter (fun ω : Coin ↦ halferMap ω ∈ halferAwakeEvent)).card = 2 := by
    decide
  rw [hc]; norm_num

/-- Halfer Sleeping Beauty credence for Heads given awakening: `p(H | W) = 1 / 2`. -/
theorem halfer_sb_credence_heads :
    inducedCondSampleGivenEvent halferMap {.heads} halferAwakeEvent = 1 / 2 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ halferAwakeEvent ∧ ω ∈ ({.heads} : Set Coin))).card = 1 := by
    decide
  have hc2 : (Finset.univ.filter (fun ω : Coin ↦ halferMap ω ∈ halferAwakeEvent)).card = 2 := by
    decide
  rw [hc1, hc2]; norm_num

/-- Halfer Sleeping Beauty credence for Tails given awakening: `p(T | W) = 1 / 2`. -/
theorem halfer_sb_credence_tails :
    inducedCondSampleGivenEvent halferMap {.tails} halferAwakeEvent = 1 / 2 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 : (Finset.univ.filter
      (fun ω : Coin ↦ halferMap ω ∈ halferAwakeEvent ∧ ω ∈ ({.tails} : Set Coin))).card = 1 := by
    decide
  have hc2 : (Finset.univ.filter (fun ω : Coin ↦ halferMap ω ∈ halferAwakeEvent)).card = 2 := by
    decide
  rw [hc1, hc2]; norm_num

/-! ### Section 4: Thirder perspective -/

/-- Awakening map `a : CoinDay → AwakeningStatus` encoding the rules of the experiment on
`Coin × Day`: Sleeping Beauty is awakened on `(H, Mo)`, `(T, Mo)`, and `(T, Tu)`, and remains
asleep on `(H, Tu)`. -/
def thirderMap : CoinDay → AwakeningStatus
  | (.heads, .monday) => .awake
  | (.tails, .monday) => .awake
  | (.heads, .tuesday) => .asleep
  | (.tails, .tuesday) => .awake

/-- Definitional formula for `thirderMap`. -/
theorem thirderMap_def (cd : CoinDay) :
    thirderMap cd = match cd with
      | (.heads, .monday) => .awake
      | (.tails, .monday) => .awake
      | (.heads, .tuesday) => .asleep
      | (.tails, .tuesday) => .awake := by
  unfold thirderMap
  rfl

/-- Evaluation of `thirderMap` on `(Coin.heads, Day.monday)`. -/
@[simp]
theorem thirderMap_heads_monday : thirderMap (.heads, .monday) = .awake := by
  unfold thirderMap
  rfl

/-- Evaluation of `thirderMap` on `(Coin.tails, Day.monday)`. -/
@[simp]
theorem thirderMap_tails_monday : thirderMap (.tails, .monday) = .awake := by
  unfold thirderMap
  rfl

/-- Evaluation of `thirderMap` on `(Coin.heads, Day.tuesday)`. -/
@[simp]
theorem thirderMap_heads_tuesday : thirderMap (.heads, .tuesday) = .asleep := by
  unfold thirderMap
  rfl

/-- Evaluation of `thirderMap` on `(Coin.tails, Day.tuesday)`. -/
@[simp]
theorem thirderMap_tails_tuesday : thirderMap (.tails, .tuesday) = .awake := by
  unfold thirderMap
  rfl

private lemma thirder_joint_eq_div (cd : CoinDay) (a : AwakeningStatus) :
    inducedJointProb thirderMap {a} {cd} =
      ((Finset.univ.filter
        (fun ω : CoinDay ↦ thirderMap ω ∈ ({a} : Set AwakeningStatus) ∧
          ω ∈ ({cd} : Set CoinDay))).card : ℝ) / 4 := by
  rw [inducedJointProb_def, card_coinDay, Nat.cast_ofNat]

/-- Joint probability `p((H, Mo) & A) = 1 / 4` under `thirderMap`. -/
theorem thirder_joint_heads_monday_awake :
    inducedJointProb thirderMap {.awake} {(.heads, .monday)} = 1 / 4 := by
  rw [thirder_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({(.heads, .monday)} : Set CoinDay))).card = 1 := by decide
  rw [hc]; norm_num

/-- Joint probability `p((H, Mo) & S) = 0` under `thirderMap`. -/
theorem thirder_joint_heads_monday_asleep :
    inducedJointProb thirderMap {.asleep} {(.heads, .monday)} = 0 := by
  rw [thirder_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.asleep} : Set AwakeningStatus) ∧
        ω ∈ ({(.heads, .monday)} : Set CoinDay))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p((T, Mo) & A) = 1 / 4` under `thirderMap`. -/
theorem thirder_joint_tails_monday_awake :
    inducedJointProb thirderMap {.awake} {(.tails, .monday)} = 1 / 4 := by
  rw [thirder_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({(.tails, .monday)} : Set CoinDay))).card = 1 := by decide
  rw [hc]; norm_num

/-- Joint probability `p((T, Mo) & S) = 0` under `thirderMap`. -/
theorem thirder_joint_tails_monday_asleep :
    inducedJointProb thirderMap {.asleep} {(.tails, .monday)} = 0 := by
  rw [thirder_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.asleep} : Set AwakeningStatus) ∧
        ω ∈ ({(.tails, .monday)} : Set CoinDay))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p((H, Tu) & A) = 0` under `thirderMap`. -/
theorem thirder_joint_heads_tuesday_awake :
    inducedJointProb thirderMap {.awake} {(.heads, .tuesday)} = 0 := by
  rw [thirder_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({(.heads, .tuesday)} : Set CoinDay))).card = 0 := by decide
  rw [hc]; norm_num

/-- Joint probability `p((H, Tu) & S) = 1 / 4` under `thirderMap`. -/
theorem thirder_joint_heads_tuesday_asleep :
    inducedJointProb thirderMap {.asleep} {(.heads, .tuesday)} = 1 / 4 := by
  rw [thirder_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.asleep} : Set AwakeningStatus) ∧
        ω ∈ ({(.heads, .tuesday)} : Set CoinDay))).card = 1 := by decide
  rw [hc]; norm_num

/-- Joint probability `p((T, Tu) & A) = 1 / 4` under `thirderMap`. -/
theorem thirder_joint_tails_tuesday_awake :
    inducedJointProb thirderMap {.awake} {(.tails, .tuesday)} = 1 / 4 := by
  rw [thirder_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({(.tails, .tuesday)} : Set CoinDay))).card = 1 := by decide
  rw [hc]; norm_num

/-- Joint probability `p((T, Tu) & S) = 0` under `thirderMap`. -/
theorem thirder_joint_tails_tuesday_asleep :
    inducedJointProb thirderMap {.asleep} {(.tails, .tuesday)} = 0 := by
  rw [thirder_joint_eq_div]
  have hc : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.asleep} : Set AwakeningStatus) ∧
        ω ∈ ({(.tails, .tuesday)} : Set CoinDay))).card = 0 := by decide
  rw [hc]; norm_num

/-! #### Subsection 4.1: Thirder credence of experimentalists -/

/-- Day-conditioned joint probability `p(c & a | d)` of coin outcome `c` and awakening status `a`
given day `d` in the Thirder sample space `CoinDay`. -/
noncomputable def thirderCondCoinAwakeGivenDay
    (c : Coin) (a : AwakeningStatus) (d : Day) : ℝ :=
  uniformSampleProb
      (Finset.univ.filter (fun p : CoinDay ↦ p.1 = c ∧ thirderMap p = a ∧ p.2 = d)) /
    uniformSampleProb (Finset.univ.filter (fun p : CoinDay ↦ p.2 = d))

/-- Definitional formula for `thirderCondCoinAwakeGivenDay`. -/
theorem thirderCondCoinAwakeGivenDay_def (c : Coin) (a : AwakeningStatus) (d : Day) :
    thirderCondCoinAwakeGivenDay c a d =
      uniformSampleProb
          (Finset.univ.filter (fun p : CoinDay ↦ p.1 = c ∧ thirderMap p = a ∧ p.2 = d)) /
        uniformSampleProb (Finset.univ.filter (fun p : CoinDay ↦ p.2 = d)) := by
  unfold thirderCondCoinAwakeGivenDay
  rfl

private lemma thirderCondCoinAwakeGivenDay_eq_div (c : Coin) (a : AwakeningStatus) (d : Day) :
    thirderCondCoinAwakeGivenDay c a d =
      ((Finset.univ.filter (fun p : CoinDay ↦ p.1 = c ∧ thirderMap p = a ∧ p.2 = d)).card : ℝ) /
        ((Finset.univ.filter (fun p : CoinDay ↦ p.2 = d)).card : ℝ) := by
  rw [thirderCondCoinAwakeGivenDay_def, uniformSampleProb_def, uniformSampleProb_def]
  have h4 : (Fintype.card CoinDay : ℝ) ≠ 0 := by
    rw [card_coinDay]
    norm_num
  exact div_div_div_cancel_right₀ h4 _ _

/-- Thirder experimentalist conditional probability `p(H & A | Mo) = 1 / 2`. -/
theorem thirder_cond_heads_awake_given_monday :
    thirderCondCoinAwakeGivenDay .heads .awake .monday = 1 / 2 := by
  rw [thirderCondCoinAwakeGivenDay_eq_div]
  have hc1 : (Finset.univ.filter
      (fun p : CoinDay ↦ p.1 = .heads ∧ thirderMap p = .awake ∧ p.2 = .monday)).card = 1 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : CoinDay ↦ p.2 = .monday)).card = 2 := by decide
  rw [hc1, hc2]; norm_num

/-- Thirder experimentalist conditional probability `p(H & S | Mo) = 0`. -/
theorem thirder_cond_heads_asleep_given_monday :
    thirderCondCoinAwakeGivenDay .heads .asleep .monday = 0 := by
  rw [thirderCondCoinAwakeGivenDay_eq_div]
  have hc1 : (Finset.univ.filter
      (fun p : CoinDay ↦ p.1 = .heads ∧ thirderMap p = .asleep ∧ p.2 = .monday)).card = 0 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : CoinDay ↦ p.2 = .monday)).card = 2 := by decide
  rw [hc1, hc2]; norm_num

/-- Thirder experimentalist conditional probability `p(T & A | Mo) = 1 / 2`. -/
theorem thirder_cond_tails_awake_given_monday :
    thirderCondCoinAwakeGivenDay .tails .awake .monday = 1 / 2 := by
  rw [thirderCondCoinAwakeGivenDay_eq_div]
  have hc1 : (Finset.univ.filter
      (fun p : CoinDay ↦ p.1 = .tails ∧ thirderMap p = .awake ∧ p.2 = .monday)).card = 1 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : CoinDay ↦ p.2 = .monday)).card = 2 := by decide
  rw [hc1, hc2]; norm_num

/-- Thirder experimentalist conditional probability `p(T & S | Mo) = 0`. -/
theorem thirder_cond_tails_asleep_given_monday :
    thirderCondCoinAwakeGivenDay .tails .asleep .monday = 0 := by
  rw [thirderCondCoinAwakeGivenDay_eq_div]
  have hc1 : (Finset.univ.filter
      (fun p : CoinDay ↦ p.1 = .tails ∧ thirderMap p = .asleep ∧ p.2 = .monday)).card = 0 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : CoinDay ↦ p.2 = .monday)).card = 2 := by decide
  rw [hc1, hc2]; norm_num

/-- Thirder experimentalist conditional probability `p(H & A | Tu) = 0`. -/
theorem thirder_cond_heads_awake_given_tuesday :
    thirderCondCoinAwakeGivenDay .heads .awake .tuesday = 0 := by
  rw [thirderCondCoinAwakeGivenDay_eq_div]
  have hc1 : (Finset.univ.filter
      (fun p : CoinDay ↦ p.1 = .heads ∧ thirderMap p = .awake ∧ p.2 = .tuesday)).card = 0 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : CoinDay ↦ p.2 = .tuesday)).card = 2 := by decide
  rw [hc1, hc2]; norm_num

/-- Thirder experimentalist conditional probability `p(H & S | Tu) = 1 / 2`. -/
theorem thirder_cond_heads_asleep_given_tuesday :
    thirderCondCoinAwakeGivenDay .heads .asleep .tuesday = 1 / 2 := by
  rw [thirderCondCoinAwakeGivenDay_eq_div]
  have hc1 : (Finset.univ.filter
      (fun p : CoinDay ↦ p.1 = .heads ∧ thirderMap p = .asleep ∧ p.2 = .tuesday)).card = 1 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : CoinDay ↦ p.2 = .tuesday)).card = 2 := by decide
  rw [hc1, hc2]; norm_num

/-- Thirder experimentalist conditional probability `p(T & A | Tu) = 1 / 2`. -/
theorem thirder_cond_tails_awake_given_tuesday :
    thirderCondCoinAwakeGivenDay .tails .awake .tuesday = 1 / 2 := by
  rw [thirderCondCoinAwakeGivenDay_eq_div]
  have hc1 : (Finset.univ.filter
      (fun p : CoinDay ↦ p.1 = .tails ∧ thirderMap p = .awake ∧ p.2 = .tuesday)).card = 1 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : CoinDay ↦ p.2 = .tuesday)).card = 2 := by decide
  rw [hc1, hc2]; norm_num

/-- Thirder experimentalist conditional probability `p(T & S | Tu) = 0`. -/
theorem thirder_cond_tails_asleep_given_tuesday :
    thirderCondCoinAwakeGivenDay .tails .asleep .tuesday = 0 := by
  rw [thirderCondCoinAwakeGivenDay_eq_div]
  have hc1 : (Finset.univ.filter
      (fun p : CoinDay ↦ p.1 = .tails ∧ thirderMap p = .asleep ∧ p.2 = .tuesday)).card = 0 := by
    decide
  have hc2 : (Finset.univ.filter (fun p : CoinDay ↦ p.2 = .tuesday)).card = 2 := by decide
  rw [hc1, hc2]; norm_num

/-- Exact agreement of all eight day-conditioned experimentalist credences in the Thirder model
with the Monday and Tuesday projected joint probabilities in the Halfer model. -/
theorem thirder_experimentalist_eq_halfer :
    thirderCondCoinAwakeGivenDay .heads .awake .monday =
      inducedJointProb (projMonday ∘ halferMap) {true} {.heads} ∧
    thirderCondCoinAwakeGivenDay .heads .asleep .monday =
      inducedJointProb (projMonday ∘ halferMap) {false} {.heads} ∧
    thirderCondCoinAwakeGivenDay .tails .awake .monday =
      inducedJointProb (projMonday ∘ halferMap) {true} {.tails} ∧
    thirderCondCoinAwakeGivenDay .tails .asleep .monday =
      inducedJointProb (projMonday ∘ halferMap) {false} {.tails} ∧
    thirderCondCoinAwakeGivenDay .heads .awake .tuesday =
      inducedJointProb (projTuesday ∘ halferMap) {true} {.heads} ∧
    thirderCondCoinAwakeGivenDay .heads .asleep .tuesday =
      inducedJointProb (projTuesday ∘ halferMap) {false} {.heads} ∧
    thirderCondCoinAwakeGivenDay .tails .awake .tuesday =
      inducedJointProb (projTuesday ∘ halferMap) {true} {.tails} ∧
    thirderCondCoinAwakeGivenDay .tails .asleep .tuesday =
      inducedJointProb (projTuesday ∘ halferMap) {false} {.tails} := by
  rw [thirder_cond_heads_awake_given_monday, halfer_monday_joint_heads_true,
    thirder_cond_heads_asleep_given_monday, halfer_monday_joint_heads_false,
    thirder_cond_tails_awake_given_monday, halfer_monday_joint_tails_true,
    thirder_cond_tails_asleep_given_monday, halfer_monday_joint_tails_false,
    thirder_cond_heads_awake_given_tuesday, halfer_tuesday_joint_heads_true,
    thirder_cond_heads_asleep_given_tuesday, halfer_tuesday_joint_heads_false,
    thirder_cond_tails_awake_given_tuesday, halfer_tuesday_joint_tails_true,
    thirder_cond_tails_asleep_given_tuesday, halfer_tuesday_joint_tails_false]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! #### Subsection 4.2: Thirder credence of Sleeping Beauty -/

/-- Under `thirderMap`, the induced probability of awakening is `p(A) = 3 / 4`. -/
theorem thirder_prob_awake : inducedPointProb thirderMap .awake = 3 / 4 := by
  rw [inducedPointProb_def, card_coinDay]
  have hc : (Finset.univ.filter (fun ω : CoinDay ↦ thirderMap ω = .awake)).card = 3 := by decide
  rw [hc]; norm_num

/-- Under `thirderMap`, the induced probability of remaining asleep is `p(S) = 1 / 4`. -/
theorem thirder_prob_asleep : inducedPointProb thirderMap .asleep = 1 / 4 := by
  rw [inducedPointProb_def, card_coinDay]
  have hc : (Finset.univ.filter (fun ω : CoinDay ↦ thirderMap ω = .asleep)).card = 1 := by decide
  rw [hc]; norm_num

/-- Thirder Sleeping Beauty credence for Heads given awakening: `p(H | A) = 1 / 3`. -/
theorem thirder_sb_credence_heads :
    inducedCondSampleGivenEvent thirderMap {p : CoinDay | p.1 = .heads} {.awake} = 1 / 3 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({p : CoinDay | p.1 = .heads} : Set CoinDay))).card = 1 := by decide
  have hc2 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus))).card = 3 := by decide
  rw [hc1, hc2]; norm_num

/-- Thirder Sleeping Beauty credence for Tails given awakening: `p(T | A) = 2 / 3`. -/
theorem thirder_sb_credence_tails :
    inducedCondSampleGivenEvent thirderMap {p : CoinDay | p.1 = .tails} {.awake} = 2 / 3 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({p : CoinDay | p.1 = .tails} : Set CoinDay))).card = 2 := by decide
  have hc2 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus))).card = 3 := by decide
  rw [hc1, hc2]; norm_num

/-- Conditional probability of the impossible awakened state `(H, Tu)` given awakening:
`p((H, Tu) | A) = 0`. -/
theorem thirder_sb_credence_heads_tuesday :
    inducedCondSampleGivenEvent thirderMap {(.heads, .tuesday)} {.awake} = 0 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({(.heads, .tuesday)} : Set CoinDay))).card = 0 := by decide
  have hc2 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus))).card = 3 := by decide
  rw [hc1, hc2]; norm_num

/-! #### Subsection 4.3: Original Thirder indifference identities and coin fairness -/

/-- Elga's conditional probability `p((H, Mo) | A) = 1 / 3`. -/
theorem elga_cond_heads_monday :
    inducedCondSampleGivenEvent thirderMap {(.heads, .monday)} {.awake} = 1 / 3 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({(.heads, .monday)} : Set CoinDay))).card = 1 := by decide
  have hc2 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus))).card = 3 := by decide
  rw [hc1, hc2]; norm_num

/-- Elga's conditional probability `p((T, Mo) | A) = 1 / 3`. -/
theorem elga_cond_tails_monday :
    inducedCondSampleGivenEvent thirderMap {(.tails, .monday)} {.awake} = 1 / 3 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({(.tails, .monday)} : Set CoinDay))).card = 1 := by decide
  have hc2 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus))).card = 3 := by decide
  rw [hc1, hc2]; norm_num

/-- Elga's conditional probability `p((T, Tu) | A) = 1 / 3`. -/
theorem elga_cond_tails_tuesday :
    inducedCondSampleGivenEvent thirderMap {(.tails, .tuesday)} {.awake} = 1 / 3 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus) ∧
        ω ∈ ({(.tails, .tuesday)} : Set CoinDay))).card = 1 := by decide
  have hc2 : (Finset.univ.filter
      (fun ω : CoinDay ↦ thirderMap ω ∈ ({.awake} : Set AwakeningStatus))).card = 3 := by decide
  rw [hc1, hc2]; norm_num

/-- Elga's Principle of Indifference equality across the three awakened states:
`p((H, Mo) | A) = p((T, Mo) | A) = p((T, Tu) | A) = 1 / 3`. -/
theorem elga_indifference_equality :
    inducedCondSampleGivenEvent thirderMap {(.heads, .monday)} {.awake} =
      inducedCondSampleGivenEvent thirderMap {(.tails, .monday)} {.awake} ∧
    inducedCondSampleGivenEvent thirderMap {(.tails, .monday)} {.awake} =
      inducedCondSampleGivenEvent thirderMap {(.tails, .tuesday)} {.awake} ∧
    inducedCondSampleGivenEvent thirderMap {(.tails, .tuesday)} {.awake} = 1 / 3 := by
  rw [elga_cond_heads_monday, elga_cond_tails_monday, elga_cond_tails_tuesday]
  exact ⟨rfl, rfl, rfl⟩

/-- Unconditional marginal probability of Heads in `CoinDay` remains `p(H) = 1 / 2`. -/
theorem thirder_marginal_coin_heads :
    uniformSampleProb (Finset.univ.filter (fun p : CoinDay ↦ p.1 = .heads)) = 1 / 2 := by
  rw [uniformSampleProb_def, card_coinDay]
  have hc : (Finset.univ.filter (fun p : CoinDay ↦ p.1 = .heads)).card = 2 := by decide
  rw [hc]; norm_num

/-- Unconditional marginal probability of Tails in `CoinDay` remains `p(T) = 1 / 2`. -/
theorem thirder_marginal_coin_tails :
    uniformSampleProb (Finset.univ.filter (fun p : CoinDay ↦ p.1 = .tails)) = 1 / 2 := by
  rw [uniformSampleProb_def, card_coinDay]
  have hc : (Finset.univ.filter (fun p : CoinDay ↦ p.1 = .tails)).card = 2 := by decide
  rw [hc]; norm_num

end Papers.arxiv_2403_16666
