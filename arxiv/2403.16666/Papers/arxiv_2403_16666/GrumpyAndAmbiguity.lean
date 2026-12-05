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

public import PaperLib.Probability.Decision.AumannAgreement
public import Papers.arxiv_2403_16666.HalferThirder

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grumpy Causal Bayesian Network, Aumann Agreement, and Groisman's Ambiguity Argument

This module formalizes Section 5 and Subsection 5.1 of Piva and Ruffolo (`arXiv:2403.16666v1`):

1. **Grumpy Causal Bayesian Network** (`\label{sec:issue_halfer}`, Figure 1):
   - Independent root priors `coinPrior` and `dayPrior` (`1 / 2` each) on `Coin` and `Day`
     (`\eqref{eq:independence_day}`), together with the deterministic conditional probability
     table `awakeningCPT` (`\eqref{eq:correlations}`) determined by `thirderMap`.
   - Causal joint distribution `grumpyJoint` (and bundled probability mass function
     `grumpyJointPMF` on `Coin × Day × AwakeningStatus`), proving its factorization
     `∑ a, grumpyJoint c d a = coinPrior c * dayPrior d = 1 / 4` and exact agreement with the
     Thirder induced joint distribution `inducedJointProb thirderMap {a} {(c, d)}`.
   - Marginals `grumpyMarginalAwakeHeads = 1 / 4`, `grumpyMarginalAwakeTails = 1 / 2`, and
     `grumpyMarginalAwake = 3 / 4` (`\eqref{eq:marginals}`), yielding Grumpy's conditional
     credences `grumpyCredenceHeadsGivenAwake = 1 / 3` and
     `grumpyCredenceTailsGivenAwake = 2 / 3` (`\eqref{eq:credence_Grumpy}`).
2. **Aumann Agreement Application**:
   - Under the shared common prior `ProbabilityTheory.uniformPMF CoinDay` and common awakening
     information partition `awakeningSetoid := Setoid.ker thirderMap`, we apply
     `ProbabilityTheory.aumann_agreement_of_same_partition` and
     `ProbabilityTheory.aumann_agreement` on the common-knowledge event
     `awakeEventCoinDay := ProbabilityTheory.infoCell awakeningSetoid (.heads, .monday)` to show
     that Sleeping Beauty's posterior credence for Heads upon awakening agrees with Grumpy's
     credence `1 / 3`.
3. **Groisman's Ambiguity Argument**:
   - Sample space `CoinSeq N := Fin N → Coin`, ball-count map `groismanUrnMap`, exact binomial
     expectation formula `groismanExpectedGreenShare_eq_binomial` for the expected green ball
     share after `N ≥ 1` tosses, the asymptotic convergence
     `tendsto_groismanExpectedGreenShare : Filter.Tendsto groismanExpectedGreenShare Filter.atTop
     (nhds (1 / 3))` as `N → ∞`, and the single-toss (`N = 1`) identities
     `groisman_single_toss_heads_prob` and `groismanExpectedGreenShare_one` (`1 / 2`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_16666.coinPrior`, `Papers.arxiv_2403_16666.dayPrior`,
  `Papers.arxiv_2403_16666.awakeningCPT`, `Papers.arxiv_2403_16666.grumpyJoint`,
  `Papers.arxiv_2403_16666.grumpyJointPMF`: root priors, causal conditional probability table,
  and joint distribution for the Grumpy Bayesian network.
- `Papers.arxiv_2403_16666.grumpyMarginalAwakeHeads`,
  `Papers.arxiv_2403_16666.grumpyMarginalAwakeTails`,
  `Papers.arxiv_2403_16666.grumpyMarginalAwake`,
  `Papers.arxiv_2403_16666.grumpyCredenceHeadsGivenAwake`,
  `Papers.arxiv_2403_16666.grumpyCredenceTailsGivenAwake`: marginals and Grumpy's conditional
  credences upon receiving Sleeping Beauty's call.
- `Papers.arxiv_2403_16666.awakeningSetoid`, `Papers.arxiv_2403_16666.headsEventCoinDay`,
  `Papers.arxiv_2403_16666.awakeEventCoinDay`,
  `Papers.arxiv_2403_16666.grumpy_aumann_agreement_of_same_partition`,
  `Papers.arxiv_2403_16666.sb_grumpy_aumann_agreement`: Aumann agreement between Sleeping Beauty
  and Grumpy.
- `Papers.arxiv_2403_16666.CoinSeq`, `Papers.arxiv_2403_16666.groismanGreenCount`,
  `Papers.arxiv_2403_16666.groismanRedCount`, `Papers.arxiv_2403_16666.groismanUrnMap`,
  `Papers.arxiv_2403_16666.groismanExpectedGreenShare`,
  `Papers.arxiv_2403_16666.groismanExpectedGreenShare_eq_binomial`,
  `Papers.arxiv_2403_16666.tendsto_groismanExpectedGreenShare`,
  `Papers.arxiv_2403_16666.groismanExpectedGreenShare_one`: Groisman's urn model, exact
  binomial expectation, $N \to \infty$ limit `1 / 3`, and single-toss `1 / 2` results.

## Source correspondence

Corresponds to `main.tex`:
- `\label{fig:causaldiagram}`, `\label{eq:independence_day}`:
  `coinPrior`, `dayPrior`, `awakeningCPT`, `awakeningCPT_monday_heads`,
  `awakeningCPT_monday_tails`, `awakeningCPT_tuesday_heads`, `awakeningCPT_tuesday_tails`,
  `grumpyJoint`, `grumpyJointPMF`, `sum_grumpyJoint_awakeningStatus`,
  `grumpyJoint_eq_thirder_inducedJointProb`.
- `\label{eq:marginals}`, `\label{eq:credence_Grumpy}`: `grumpyMarginalAwakeHeads`,
  `grumpyMarginalAwakeTails`, `grumpyMarginalAwake`, `grumpyCredenceHeadsGivenAwake`,
  `grumpyCredenceTailsGivenAwake`, `grumpyCredence_eq_thirder_sb`.
- Aumann common-knowledge application (`\cite{Aumann}`): `awakeningSetoid`, `headsEventCoinDay`,
  `awakeEventCoinDay`, `grumpy_aumann_agreement_of_same_partition`, `sb_grumpy_aumann_agreement`.
- `\label{subsec:ambiguity}` (`\cite{Groisman}`): `CoinSeq`, `groismanGreenCount`,
  `groismanRedCount`, `groismanUrnMap`, `groisman_single_toss_heads_prob`,
  `groismanExpectedGreenShare`, `groismanExpectedGreenShare_eq_binomial`,
  `tendsto_groismanExpectedGreenShare`, `groismanExpectedGreenShare_one`,
  `groisman_one_toss_cond_heads_given_ball`.

## Formalization Notes

In `main.tex`, the second line of `\eqref{eq:credence_Grumpy}`
writes $p(T \mid A) = \frac{p(T, H)}{p(A)} = \frac{1/2}{3/4} = 2/3$ with a typographical numerator
label $p(T, H)$ in place of $p(A, T) = 1/2$ from `\eqref{eq:marginals}`; the numerical value
$1/2$ and final credence $2/3$ are unaffected and formalized by
`grumpyCredenceTailsGivenAwake`.
-/

public section

namespace Papers.arxiv_2403_16666

open scoped BigOperators ENNReal

/-! ### Private finite-sum helpers -/

private lemma sum_coin (f : Coin → ℝ) : ∑ c : Coin, f c = f .heads + f .tails := by
  change ({.heads, .tails} : Finset Coin).sum f = f .heads + f .tails
  exact Finset.sum_pair (by decide)

private lemma sum_day (f : Day → ℝ) : ∑ d : Day, f d = f .monday + f .tuesday := by
  change ({.monday, .tuesday} : Finset Day).sum f = f .monday + f .tuesday
  exact Finset.sum_pair (by decide)

private lemma sum_awakeningStatus (f : AwakeningStatus → ℝ) :
    ∑ a : AwakeningStatus, f a = f .awake + f .asleep := by
  change ({.awake, .asleep} : Finset AwakeningStatus).sum f = f .awake + f .asleep
  exact Finset.sum_pair (by decide)

/-! ### Section 5: Grumpy causal Bayesian network -/

/-- Fair prior probability `p(Coin) = 1 / 2` for the Sunday coin toss root node in Figure 1. -/
noncomputable def coinPrior (_ : Coin) : ℝ := 1 / 2

/-- Definitional formula for `coinPrior`. -/
theorem coinPrior_def (c : Coin) : coinPrior c = 1 / 2 := by
  unfold coinPrior
  rfl

/-- Evaluation of `coinPrior` on any coin face `c`. -/
@[simp]
theorem coinPrior_apply (c : Coin) : coinPrior c = 1 / 2 :=
  coinPrior_def c

/-- The coin prior probabilities sum to `1`. -/
theorem sum_coinPrior_eq_one : ∑ c : Coin, coinPrior c = 1 := by
  rw [sum_coin, coinPrior_apply, coinPrior_apply]
  norm_num

/-- Principle-of-Indifference prior probability `p(Day) = 1 / 2` for the day root node in
Figure 1. -/
noncomputable def dayPrior (_ : Day) : ℝ := 1 / 2

/-- Definitional formula for `dayPrior`. -/
theorem dayPrior_def (d : Day) : dayPrior d = 1 / 2 := by
  unfold dayPrior
  rfl

/-- Evaluation of `dayPrior` on any experimental day `d`. -/
@[simp]
theorem dayPrior_apply (d : Day) : dayPrior d = 1 / 2 :=
  dayPrior_def d

/-- The day prior probabilities sum to `1`. -/
theorem sum_dayPrior_eq_one : ∑ d : Day, dayPrior d = 1 := by
  rw [sum_day, dayPrior_apply, dayPrior_apply]
  norm_num

/-- Deterministic conditional probability table `p(a | c, d)` for the child node `Awakening` given
parents `Coin` and `Day` in the causal Bayesian network of Figure 1. -/
noncomputable def awakeningCPT (c : Coin) (d : Day) (a : AwakeningStatus) : ℝ :=
  if thirderMap (c, d) = a then 1 else 0

/-- Definitional formula for `awakeningCPT`. -/
theorem awakeningCPT_def (c : Coin) (d : Day) (a : AwakeningStatus) :
    awakeningCPT c d a = if thirderMap (c, d) = a then 1 else 0 := by
  unfold awakeningCPT
  rfl

/-- Evaluation of `awakeningCPT`. -/
@[simp]
theorem awakeningCPT_apply (c : Coin) (d : Day) (a : AwakeningStatus) :
    awakeningCPT c d a = if thirderMap (c, d) = a then 1 else 0 :=
  awakeningCPT_def c d a

/-- Conditional probability `p(A | Mo, H) = 1` in the causal network. -/
theorem awakeningCPT_monday_heads : awakeningCPT .heads .monday .awake = 1 := by
  simp

/-- Conditional probability `p(A | Mo, T) = 1` in the causal network. -/
theorem awakeningCPT_monday_tails : awakeningCPT .tails .monday .awake = 1 := by
  simp

/-- Conditional probability `p(A | Tu, H) = 0` in the causal network. -/
theorem awakeningCPT_tuesday_heads : awakeningCPT .heads .tuesday .awake = 0 := by
  simp

/-- Conditional probability `p(A | Tu, T) = 1` in the causal network. -/
theorem awakeningCPT_tuesday_tails : awakeningCPT .tails .tuesday .awake = 1 := by
  simp

/-- For every `(c, d)`, the conditional probability table `awakeningCPT c d` sums to `1` over
`AwakeningStatus`. -/
theorem sum_awakeningCPT_eq_one (c : Coin) (d : Day) :
    ∑ a : AwakeningStatus, awakeningCPT c d a = 1 := by
  rw [sum_awakeningStatus]
  cases c <;> cases d <;> simp

/-- Causal Bayesian network joint distribution
`p(a, d, c) = p(c) * p(d) * p(a | c, d)` on `Coin × Day × AwakeningStatus`. -/
noncomputable def grumpyJoint (c : Coin) (d : Day) (a : AwakeningStatus) : ℝ :=
  coinPrior c * dayPrior d * awakeningCPT c d a

/-- Definitional formula for `grumpyJoint`. -/
theorem grumpyJoint_def (c : Coin) (d : Day) (a : AwakeningStatus) :
    grumpyJoint c d a = coinPrior c * dayPrior d * awakeningCPT c d a := by
  unfold grumpyJoint
  rfl

/-- Simplified evaluation of `grumpyJoint` in terms of `thirderMap`. -/
@[simp]
theorem grumpyJoint_apply (c : Coin) (d : Day) (a : AwakeningStatus) :
    grumpyJoint c d a = if thirderMap (c, d) = a then 1 / 4 else 0 := by
  rw [grumpyJoint_def, coinPrior_apply, dayPrior_apply, awakeningCPT_apply]
  split_ifs <;> norm_num

/-- Every entry of `grumpyJoint` is nonnegative. -/
theorem grumpyJoint_nonneg (c : Coin) (d : Day) (a : AwakeningStatus) :
    0 ≤ grumpyJoint c d a := by
  rw [grumpyJoint_apply]
  split_ifs <;> norm_num

/-- Marginalizing `grumpyJoint` over `AwakeningStatus` recovers the independent product prior
`p(Coin) * p(Day)`. -/
theorem sum_grumpyJoint_awakeningStatus (c : Coin) (d : Day) :
    ∑ a : AwakeningStatus, grumpyJoint c d a = coinPrior c * dayPrior d := by
  simp only [grumpyJoint_def, ← Finset.mul_sum, sum_awakeningCPT_eq_one, mul_one]

/-- Marginalizing `grumpyJoint` over `AwakeningStatus` equals `1 / 4` for every `(c, d)`. -/
theorem sum_grumpyJoint_awakeningStatus_eq_quarter (c : Coin) (d : Day) :
    ∑ a : AwakeningStatus, grumpyJoint c d a = 1 / 4 := by
  rw [sum_grumpyJoint_awakeningStatus, coinPrior_apply, dayPrior_apply]
  norm_num

/-- The causal joint probabilities `grumpyJoint c d a` sum to `1` over all `(c, d, a)`. -/
theorem sum_grumpyJoint_eq_one :
    ∑ c : Coin, ∑ d : Day, ∑ a : AwakeningStatus, grumpyJoint c d a = 1 := by
  simp only [sum_grumpyJoint_awakeningStatus_eq_quarter]
  rw [sum_coin, sum_day]
  norm_num

private lemma sum_grumpyJoint_ennreal :
    ∑ x : Coin × Day × AwakeningStatus, ENNReal.ofReal (grumpyJoint x.1 x.2.1 x.2.2) = 1 := by
  have hreal :
      ∑ x : Coin × Day × AwakeningStatus, grumpyJoint x.1 x.2.1 x.2.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact sum_grumpyJoint_eq_one
  have hcast :
      (∑ x : Coin × Day × AwakeningStatus, ENNReal.ofReal (grumpyJoint x.1 x.2.1 x.2.2)) =
        ENNReal.ofReal (∑ x : Coin × Day × AwakeningStatus, grumpyJoint x.1 x.2.1 x.2.2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ grumpyJoint_nonneg x.1 x.2.1 x.2.2)]
  rw [hcast, hreal, ENNReal.ofReal_one]

/-- Probability mass function on `Coin × Day × AwakeningStatus` representing Grumpy's causal
Bayesian network distribution. -/
noncomputable def grumpyJointPMF : PMF (Coin × Day × AwakeningStatus) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (grumpyJoint x.1 x.2.1 x.2.2)) sum_grumpyJoint_ennreal

/-- Real-valued probability mass of `(c, d, a)` under `grumpyJointPMF`. -/
@[simp]
theorem grumpyJointPMF_apply_toReal (c : Coin) (d : Day) (a : AwakeningStatus) :
    (grumpyJointPMF (c, d, a)).toReal = grumpyJoint c d a := by
  unfold grumpyJointPMF
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (grumpyJoint_nonneg c d a)]

/-- Joint probability `p(A, Mo, H) = 1 / 4` in the Grumpy causal network. -/
theorem grumpyJoint_awake_monday_heads : grumpyJoint .heads .monday .awake = 1 / 4 := by
  simp

/-- Joint probability `p(A, Mo, T) = 1 / 4` in the Grumpy causal network. -/
theorem grumpyJoint_awake_monday_tails : grumpyJoint .tails .monday .awake = 1 / 4 := by
  simp

/-- Joint probability `p(A, Tu, H) = 0` in the Grumpy causal network. -/
theorem grumpyJoint_awake_tuesday_heads : grumpyJoint .heads .tuesday .awake = 0 := by
  simp

/-- Joint probability `p(A, Tu, T) = 1 / 4` in the Grumpy causal network. -/
theorem grumpyJoint_awake_tuesday_tails : grumpyJoint .tails .tuesday .awake = 1 / 4 := by
  simp

/-- Exact agreement between Grumpy's causal Bayesian network joint distribution and the Thirder
induced joint distribution on `CoinDay × AwakeningStatus`. -/
theorem grumpyJoint_eq_thirder_inducedJointProb (c : Coin) (d : Day) (a : AwakeningStatus) :
    grumpyJoint c d a = inducedJointProb thirderMap {a} {(c, d)} := by
  cases c <;> cases d <;> cases a <;>
    simp [thirder_joint_heads_monday_awake, thirder_joint_heads_monday_asleep,
      thirder_joint_tails_monday_awake, thirder_joint_tails_monday_asleep,
      thirder_joint_heads_tuesday_awake, thirder_joint_heads_tuesday_asleep,
      thirder_joint_tails_tuesday_awake, thirder_joint_tails_tuesday_asleep]

/-! #### Marginals and Grumpy's conditional credences -/

/-- Marginal joint probability `p(A, H) = p(A, Mo, H) + p(A, Tu, H)` in the Grumpy model. -/
noncomputable def grumpyMarginalAwakeHeads : ℝ :=
  ∑ d : Day, grumpyJoint .heads d .awake

/-- Definitional formula for `grumpyMarginalAwakeHeads`. -/
theorem grumpyMarginalAwakeHeads_def :
    grumpyMarginalAwakeHeads = ∑ d : Day, grumpyJoint .heads d .awake := by
  unfold grumpyMarginalAwakeHeads
  rfl

/-- Evaluation of the marginal probability `p(A, H) = 1 / 4`. -/
theorem grumpyMarginalAwakeHeads_eq : grumpyMarginalAwakeHeads = 1 / 4 := by
  rw [grumpyMarginalAwakeHeads_def, sum_day, grumpyJoint_awake_monday_heads,
    grumpyJoint_awake_tuesday_heads]
  norm_num

/-- Marginal joint probability `p(A, T) = p(A, Mo, T) + p(A, Tu, T)` in the Grumpy model. -/
noncomputable def grumpyMarginalAwakeTails : ℝ :=
  ∑ d : Day, grumpyJoint .tails d .awake

/-- Definitional formula for `grumpyMarginalAwakeTails`. -/
theorem grumpyMarginalAwakeTails_def :
    grumpyMarginalAwakeTails = ∑ d : Day, grumpyJoint .tails d .awake := by
  unfold grumpyMarginalAwakeTails
  rfl

/-- Evaluation of the marginal probability `p(A, T) = 1 / 2`. -/
theorem grumpyMarginalAwakeTails_eq : grumpyMarginalAwakeTails = 1 / 2 := by
  rw [grumpyMarginalAwakeTails_def, sum_day, grumpyJoint_awake_monday_tails,
    grumpyJoint_awake_tuesday_tails]
  norm_num

/-- Total marginal probability `p(A) = p(A, H) + p(A, T)` that Sleeping Beauty awakens and calls
Grumpy. -/
noncomputable def grumpyMarginalAwake : ℝ :=
  grumpyMarginalAwakeHeads + grumpyMarginalAwakeTails

/-- Definitional formula for `grumpyMarginalAwake`. -/
theorem grumpyMarginalAwake_def :
    grumpyMarginalAwake = grumpyMarginalAwakeHeads + grumpyMarginalAwakeTails := by
  unfold grumpyMarginalAwake
  rfl

/-- Sum representation `p(A) = ∑ c, ∑ d, grumpyJoint c d .awake`. -/
theorem grumpyMarginalAwake_eq_sum :
    grumpyMarginalAwake = ∑ c : Coin, ∑ d : Day, grumpyJoint c d .awake := by
  rw [grumpyMarginalAwake_def, grumpyMarginalAwakeHeads_def, grumpyMarginalAwakeTails_def,
    sum_coin]

/-- Evaluation of the total awakening marginal probability `p(A) = 3 / 4`. -/
theorem grumpyMarginalAwake_eq : grumpyMarginalAwake = 3 / 4 := by
  rw [grumpyMarginalAwake_def, grumpyMarginalAwakeHeads_eq, grumpyMarginalAwakeTails_eq]
  norm_num

/-- Grumpy's conditional credence `p(H | A) = p(A, H) / p(A)` for Heads upon receiving Sleeping
Beauty's phone call. -/
noncomputable def grumpyCredenceHeadsGivenAwake : ℝ :=
  grumpyMarginalAwakeHeads / grumpyMarginalAwake

/-- Definitional formula for `grumpyCredenceHeadsGivenAwake`. -/
theorem grumpyCredenceHeadsGivenAwake_def :
    grumpyCredenceHeadsGivenAwake = grumpyMarginalAwakeHeads / grumpyMarginalAwake := by
  unfold grumpyCredenceHeadsGivenAwake
  rfl

/-- Grumpy's conditional credence for Heads given awakening equals `1 / 3`. -/
theorem grumpyCredenceHeadsGivenAwake_eq : grumpyCredenceHeadsGivenAwake = 1 / 3 := by
  rw [grumpyCredenceHeadsGivenAwake_def, grumpyMarginalAwakeHeads_eq, grumpyMarginalAwake_eq]
  norm_num

/-- Grumpy's conditional credence `p(T | A) = p(A, T) / p(A)` for Tails upon receiving Sleeping
Beauty's phone call. -/
noncomputable def grumpyCredenceTailsGivenAwake : ℝ :=
  grumpyMarginalAwakeTails / grumpyMarginalAwake

/-- Definitional formula for `grumpyCredenceTailsGivenAwake`. -/
theorem grumpyCredenceTailsGivenAwake_def :
    grumpyCredenceTailsGivenAwake = grumpyMarginalAwakeTails / grumpyMarginalAwake := by
  unfold grumpyCredenceTailsGivenAwake
  rfl

/-- Grumpy's conditional credence for Tails given awakening equals `2 / 3`. -/
theorem grumpyCredenceTailsGivenAwake_eq : grumpyCredenceTailsGivenAwake = 2 / 3 := by
  rw [grumpyCredenceTailsGivenAwake_def, grumpyMarginalAwakeTails_eq, grumpyMarginalAwake_eq]
  norm_num

/-- Exact agreement between Grumpy's conditional credences and Sleeping Beauty's Thirder
conditional credences. -/
theorem grumpyCredence_eq_thirder_sb :
    grumpyCredenceHeadsGivenAwake =
      inducedCondSampleGivenEvent thirderMap {p : CoinDay | p.1 = .heads} {.awake} ∧
    grumpyCredenceTailsGivenAwake =
      inducedCondSampleGivenEvent thirderMap {p : CoinDay | p.1 = .tails} {.awake} := by
  rw [grumpyCredenceHeadsGivenAwake_eq, thirder_sb_credence_heads,
    grumpyCredenceTailsGivenAwake_eq, thirder_sb_credence_tails]
  exact ⟨rfl, rfl⟩

/-! #### Aumann's agreement theorem between Sleeping Beauty and Grumpy -/

/-- Shared information partition `Setoid.ker thirderMap` on `CoinDay` induced by observing
Sleeping Beauty's awakening status: states `p₁` and `p₂` are indistinguishable iff
`thirderMap p₁ = thirderMap p₂`. -/
def awakeningSetoid : Setoid CoinDay :=
  Setoid.ker thirderMap

/-- Definitional formula for `awakeningSetoid`. -/
theorem awakeningSetoid_def : awakeningSetoid = Setoid.ker thirderMap := by
  unfold awakeningSetoid
  rfl

/-- Equivalence characterization for `awakeningSetoid`. -/
@[simp]
theorem awakeningSetoid_rel (p₁ p₂ : CoinDay) :
    awakeningSetoid p₁ p₂ ↔ thirderMap p₁ = thirderMap p₂ :=
  Iff.rfl

/-- Finite event `{p : CoinDay | p.1 = Coin.heads}` that the coin landed Heads. -/
def headsEventCoinDay : Finset CoinDay :=
  Finset.univ.filter (fun p : CoinDay ↦ p.1 = .heads)

/-- Definitional formula for `headsEventCoinDay`. -/
theorem headsEventCoinDay_def :
    headsEventCoinDay = Finset.univ.filter (fun p : CoinDay ↦ p.1 = .heads) := by
  unfold headsEventCoinDay
  rfl

/-- Information cell of `(.heads, .monday)` under `awakeningSetoid`, representing the common
knowledge event that Sleeping Beauty is awake and calls Grumpy. -/
noncomputable def awakeEventCoinDay : Finset CoinDay :=
  ProbabilityTheory.infoCell awakeningSetoid (.heads, .monday)

/-- Definitional formula for `awakeEventCoinDay`. -/
theorem awakeEventCoinDay_def :
    awakeEventCoinDay = ProbabilityTheory.infoCell awakeningSetoid (.heads, .monday) := by
  unfold awakeEventCoinDay
  rfl

/-- Membership in `awakeEventCoinDay` characterizes awakened states `thirderMap p = .awake`. -/
theorem mem_awakeEventCoinDay_iff (p : CoinDay) :
    p ∈ awakeEventCoinDay ↔ thirderMap p = .awake := by
  rw [awakeEventCoinDay_def, ProbabilityTheory.mem_infoCell_iff, awakeningSetoid_rel,
    thirderMap_heads_monday, eq_comm]

/-- Explicit enumeration `awakeEventCoinDay = {(.heads, .monday), (.tails, .monday),
(.tails, .tuesday)}`. -/
theorem awakeEventCoinDay_eq :
    awakeEventCoinDay = {(.heads, .monday), (.tails, .monday), (.tails, .tuesday)} := by
  ext p
  rcases p with ⟨c, d⟩
  cases c <;> cases d <;> simp [mem_awakeEventCoinDay_iff]

/-- Under the uniform common prior `ProbabilityTheory.uniformPMF CoinDay`, the awakening cell
`awakeEventCoinDay` has probability `3 / 4`. -/
theorem uniformPMF_coinDay_awake_prob :
    ProbabilityTheory.finsetProb (ProbabilityTheory.uniformPMF CoinDay) awakeEventCoinDay =
      3 / 4 := by
  rw [awakeEventCoinDay_eq, ProbabilityTheory.finsetProb_def]
  have h1 : (.heads, .monday) ∉ ({(.tails, .monday), (.tails, .tuesday)} : Finset CoinDay) := by
    decide
  have h2 : (.tails, .monday) ∉ ({(.tails, .tuesday)} : Finset CoinDay) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp only [ProbabilityTheory.uniformPMF_apply, card_coinDay, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  norm_num

/-- At every awakened state `p ∈ awakeEventCoinDay`, the posterior probability of Heads under
`ProbabilityTheory.uniformPMF CoinDay` and `awakeningSetoid` equals `1 / 3`. -/
theorem grumpy_aumann_posterior_heads (p : CoinDay) (hp : p ∈ awakeEventCoinDay) :
    ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) awakeningSetoid
      headsEventCoinDay p = 1 / 3 := by
  have hrel : awakeningSetoid (.heads, .monday) p :=
    (ProbabilityTheory.mem_infoCell_iff awakeningSetoid (.heads, .monday) p).mp
      (awakeEventCoinDay_def ▸ hp)
  have hcell : ProbabilityTheory.infoCell awakeningSetoid p = awakeEventCoinDay := by
    rw [← ProbabilityTheory.infoCell_eq_of_rel hrel, ← awakeEventCoinDay_def]
  have hinter : awakeEventCoinDay ∩ headsEventCoinDay = {(.heads, .monday)} := by
    ext q
    rcases q with ⟨c, d⟩
    cases c <;> cases d <;> simp [awakeEventCoinDay_eq, headsEventCoinDay_def]
  rw [ProbabilityTheory.condInfoProb_def, hcell, hinter, uniformPMF_coinDay_awake_prob,
    ProbabilityTheory.finsetProb_singleton, ProbabilityTheory.uniformPMF_apply, card_coinDay]
  norm_num

/-- **Aumann agreement via identical information partitions**: when Sleeping Beauty (`rSB`) and
Grumpy (`rGrumpy`) share the common prior `ProbabilityTheory.uniformPMF CoinDay` and the same
awakening partition `awakeningSetoid`, their posteriors for Heads coincide at every state `p` and
both equal `grumpyCredenceHeadsGivenAwake = 1 / 3` whenever Sleeping Beauty is awake. -/
theorem grumpy_aumann_agreement_of_same_partition
    {rSB rGrumpy : Setoid CoinDay} (hrSB : rSB = awakeningSetoid)
    (hrGrumpy : rGrumpy = awakeningSetoid) {p : CoinDay} (hp : thirderMap p = .awake) :
    ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) rSB
      headsEventCoinDay p =
    ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) rGrumpy
      headsEventCoinDay p ∧
    ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) rSB
      headsEventCoinDay p = grumpyCredenceHeadsGivenAwake := by
  have hagree :
      ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) rSB
        headsEventCoinDay p =
      ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) rGrumpy
        headsEventCoinDay p :=
    ProbabilityTheory.aumann_agreement_of_same_partition
      (ProbabilityTheory.uniformPMF CoinDay) headsEventCoinDay (hrSB.trans hrGrumpy.symm) p
  have hval :
      ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) rSB
        headsEventCoinDay p = grumpyCredenceHeadsGivenAwake := by
    rw [hrSB, grumpy_aumann_posterior_heads p ((mem_awakeEventCoinDay_iff p).mpr hp),
      grumpyCredenceHeadsGivenAwake_eq]
  exact ⟨hagree, hval⟩

/-- **Aumann common-knowledge agreement theorem applied to Sleeping Beauty and Grumpy**: on the
common-knowledge awakening event `awakeEventCoinDay`, any common-knowledge posterior credence
`qSB` held by Sleeping Beauty for Heads must equal Grumpy's credence
`grumpyCredenceHeadsGivenAwake = 1 / 3`. -/
theorem sb_grumpy_aumann_agreement
    {rSB rGrumpy : Setoid CoinDay} (hrSB : rSB = awakeningSetoid)
    (hrGrumpy : rGrumpy = awakeningSetoid) {qSB : ℝ}
    (hqSB : ∀ p ∈ awakeEventCoinDay,
      ProbabilityTheory.finsetProb (ProbabilityTheory.uniformPMF CoinDay)
        (ProbabilityTheory.infoCell rSB p) ≠ 0 →
      ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) rSB
        headsEventCoinDay p = qSB) :
    qSB = grumpyCredenceHeadsGivenAwake ∧ qSB = 1 / 3 := by
  have hCK : ProbabilityTheory.IsCommonKnowledgeEvent rSB rGrumpy awakeEventCoinDay := by
    rw [hrSB, hrGrumpy, awakeEventCoinDay_def, ProbabilityTheory.isCommonKnowledgeEvent_iff]
    exact ⟨ProbabilityTheory.isSelfEvident_infoCell awakeningSetoid (.heads, .monday),
      ProbabilityTheory.isSelfEvident_infoCell awakeningSetoid (.heads, .monday)⟩
  have hpos :
      0 < ProbabilityTheory.finsetProb (ProbabilityTheory.uniformPMF CoinDay)
        awakeEventCoinDay := by
    rw [uniformPMF_coinDay_awake_prob]
    norm_num
  have hqGrumpy :
      ∀ p ∈ awakeEventCoinDay,
        ProbabilityTheory.finsetProb (ProbabilityTheory.uniformPMF CoinDay)
          (ProbabilityTheory.infoCell rGrumpy p) ≠ 0 →
        ProbabilityTheory.condInfoProb (ProbabilityTheory.uniformPMF CoinDay) rGrumpy
          headsEventCoinDay p = grumpyCredenceHeadsGivenAwake := by
    intro p hp _
    rw [hrGrumpy, grumpy_aumann_posterior_heads p hp, grumpyCredenceHeadsGivenAwake_eq]
  have heq : qSB = grumpyCredenceHeadsGivenAwake :=
    ProbabilityTheory.aumann_agreement
      (ProbabilityTheory.uniformPMF CoinDay) headsEventCoinDay hCK hpos hqSB hqGrumpy
  exact ⟨heq, heq.trans grumpyCredenceHeadsGivenAwake_eq⟩

/-! ### Subsection 5.1: Groisman's ambiguity argument -/

/-- Uniform product sample space `(Ω_C)^N = Fin N → Coin` of `N` independent fair coin tosses. -/
abbrev CoinSeq (N : ℕ) := Fin N → Coin

/-- Cardinality `#(CoinSeq N) = 2 ^ N`. -/
theorem card_coinSeq (N : ℕ) : Fintype.card (CoinSeq N) = 2 ^ N := by
  simp

/-- Number `G(ω)` of green balls deposited in Groisman's box after toss sequence `ω : CoinSeq N`
(`1` green ball per Heads). -/
def groismanGreenCount {N : ℕ} (ω : CoinSeq N) : ℕ :=
  (Finset.univ.filter (fun i ↦ ω i = .heads)).card

/-- Definitional formula for `groismanGreenCount`. -/
theorem groismanGreenCount_def {N : ℕ} (ω : CoinSeq N) :
    groismanGreenCount ω = (Finset.univ.filter (fun i ↦ ω i = .heads)).card := by
  unfold groismanGreenCount
  rfl

/-- Number `R(ω)` of red balls deposited in Groisman's box after toss sequence `ω : CoinSeq N`
(`2` red balls per Tails). -/
def groismanRedCount {N : ℕ} (ω : CoinSeq N) : ℕ :=
  2 * (Finset.univ.filter (fun i ↦ ω i = .tails)).card

/-- Definitional formula for `groismanRedCount`. -/
theorem groismanRedCount_def {N : ℕ} (ω : CoinSeq N) :
    groismanRedCount ω = 2 * (Finset.univ.filter (fun i ↦ ω i = .tails)).card := by
  unfold groismanRedCount
  rfl

/-- Groisman's ball-count map `S : (Ω_C)^N → ℕ × ℕ` sending a sequence of `N` coin tosses to the
pair `(G(ω), R(ω))` of green and red ball counts in the box. -/
def groismanUrnMap {N : ℕ} (ω : CoinSeq N) : ℕ × ℕ :=
  (groismanGreenCount ω, groismanRedCount ω)

/-- Definitional formula for `groismanUrnMap`. -/
theorem groismanUrnMap_def {N : ℕ} (ω : CoinSeq N) :
    groismanUrnMap ω = (groismanGreenCount ω, groismanRedCount ω) := by
  unfold groismanUrnMap
  rfl

/-- First coordinate of `groismanUrnMap ω` is `groismanGreenCount ω`. -/
@[simp]
theorem groismanUrnMap_fst {N : ℕ} (ω : CoinSeq N) :
    (groismanUrnMap ω).1 = groismanGreenCount ω := by
  rw [groismanUrnMap_def]

/-- Second coordinate of `groismanUrnMap ω` is `groismanRedCount ω`. -/
@[simp]
theorem groismanUrnMap_snd {N : ℕ} (ω : CoinSeq N) :
    (groismanUrnMap ω).2 = groismanRedCount ω := by
  rw [groismanUrnMap_def]

private lemma groisman_heads_add_tails {N : ℕ} (ω : CoinSeq N) :
    (Finset.univ.filter (fun i ↦ ω i = .heads)).card +
      (Finset.univ.filter (fun i ↦ ω i = .tails)).card = N := by
  have hcomp :
      Finset.univ.filter (fun i ↦ ω i = .tails) =
        Finset.univ.filter (fun i ↦ ¬ ω i = .heads) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases ω i <;> simp
  rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Upper bound `G(ω) ≤ N` on the number of green balls after `N` tosses. -/
theorem groismanGreenCount_le {N : ℕ} (ω : CoinSeq N) : groismanGreenCount ω ≤ N := by
  rw [groismanGreenCount_def]
  calc
    (Finset.univ.filter (fun i ↦ ω i = .heads)).card ≤ (Finset.univ : Finset (Fin N)).card :=
      Finset.card_filter_le _ _
    _ = N := Finset.card_fin N

/-- Upper bound `R(ω) ≤ 2 * N` on the number of red balls after `N` tosses. -/
theorem groismanRedCount_le {N : ℕ} (ω : CoinSeq N) : groismanRedCount ω ≤ 2 * N := by
  rw [groismanRedCount_def]
  have hle : (Finset.univ.filter (fun i ↦ ω i = .tails)).card ≤ N := by
    calc
      (Finset.univ.filter (fun i ↦ ω i = .tails)).card ≤ (Finset.univ : Finset (Fin N)).card :=
        Finset.card_filter_le _ _
      _ = N := Finset.card_fin N
  omega

/-- Exact identity `G(ω) + R(ω) = 2 * N - G(ω)` for the total number of balls in the box. -/
theorem groismanGreenCount_add_redCount {N : ℕ} (ω : CoinSeq N) :
    groismanGreenCount ω + groismanRedCount ω = 2 * N - groismanGreenCount ω := by
  have hht := groisman_heads_add_tails ω
  rw [groismanGreenCount_def, groismanRedCount_def] at *
  omega

/-- Lower bound `N ≤ G(ω) + R(ω)` on the total number of balls in the box after `N` tosses. -/
theorem le_groismanGreenCount_add_redCount {N : ℕ} (ω : CoinSeq N) :
    N ≤ groismanGreenCount ω + groismanRedCount ω := by
  have h1 := groismanGreenCount_add_redCount ω
  have h2 := groismanGreenCount_le ω
  omega

/-- Real-valued total ball count `(G(ω) : ℝ) + (R(ω) : ℝ) = 2 * N - G(ω)`. -/
theorem groisman_total_balls_cast {N : ℕ} (ω : CoinSeq N) :
    (groismanGreenCount ω : ℝ) + (groismanRedCount ω : ℝ) =
      2 * (N : ℝ) - (groismanGreenCount ω : ℝ) := by
  have hnat := groismanGreenCount_add_redCount ω
  have hle := groismanGreenCount_le ω
  have hcast :
      ((groismanGreenCount ω + groismanRedCount ω : ℕ) : ℝ) =
        ((2 * N - groismanGreenCount ω : ℕ) : ℝ) := congrArg Nat.cast hnat
  rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at hcast
  exact hcast

/-! #### Binomial counting and moments on `CoinSeq N` -/

private def coinSeqEquivFinset (N : ℕ) : CoinSeq N ≃ Finset (Fin N) where
  toFun ω := Finset.univ.filter (fun i ↦ ω i = .heads)
  invFun s i := if i ∈ s then .heads else .tails
  left_inv ω := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases h : ω i <;> simp
  right_inv s := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

private lemma card_groismanGreenCount_eq_choose (N k : ℕ) :
    (Finset.univ.filter (fun ω : CoinSeq N ↦ groismanGreenCount ω = k)).card = Nat.choose N k := by
  have h1 :
      (Finset.univ.filter (fun ω : CoinSeq N ↦ groismanGreenCount ω = k)).card =
        (Finset.univ.filter (fun s : Finset (Fin N) ↦ s.card = k)).card := by
    refine Finset.card_bij (fun ω _ ↦ coinSeqEquivFinset N ω) ?_ ?_ ?_
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, groismanGreenCount_def] at hω ⊢
      exact hω
    · intro ω₁ _ ω₂ _ heq
      exact (coinSeqEquivFinset N).injective heq
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨(coinSeqEquivFinset N).symm s, ?_, (coinSeqEquivFinset N).apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, groismanGreenCount_def]
      change (coinSeqEquivFinset N ((coinSeqEquivFinset N).symm s)).card = k
      rw [(coinSeqEquivFinset N).apply_symm_apply]
      exact hs
  have h2 :
      Finset.univ.filter (fun s : Finset (Fin N) ↦ s.card = k) =
        (Finset.univ : Finset (Fin N)).powersetCard k := by
    ext s
    simp
  rw [h1, h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma card_coinSeq_heads_at {N : ℕ} (i : Fin N) :
    (Finset.univ.filter (fun ω : CoinSeq N ↦ ω i = .heads)).card = 2 ^ (N - 1) := by
  let e : {ω : CoinSeq N // ω i = .heads} ≃ ({j : Fin N // j ≠ i} → Coin) :=
    { toFun := fun ω j ↦ ω.1 j.1
      invFun := fun f ↦
        ⟨fun k ↦ if hk : k = i then .heads else f ⟨k, hk⟩, by simp⟩
      left_inv := fun ω ↦ by
        ext k
        by_cases hk : k = i
        · subst hk
          simp [ω.2]
        · simp [hk]
      right_inv := fun f ↦ by
        ext j
        simp [j.2] }
  have hsubcard : Fintype.card {j : Fin N // j ≠ i} = N - 1 := by
    have hfilt :
        (Finset.univ.filter (fun j : Fin N ↦ j ≠ i)) =
          (Finset.univ : Finset (Fin N)).erase i := by
      ext j
      simp
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_coin, hsubcard]

private lemma card_coinSeq_heads_two {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (Finset.univ.filter (fun ω : CoinSeq N ↦ ω i = .heads ∧ ω j = .heads)).card = 2 ^ (N - 2) := by
  let e : {ω : CoinSeq N // ω i = .heads ∧ ω j = .heads} ≃
      ({k : Fin N // k ≠ i ∧ k ≠ j} → Coin) :=
    { toFun := fun ω k ↦ ω.1 k.1
      invFun := fun f ↦
        ⟨fun k ↦ if hki : k = i then .heads else if hkj : k = j then .heads else f ⟨k, hki, hkj⟩,
          ⟨by simp, by simp [Ne.symm hij]⟩⟩
      left_inv := fun ω ↦ by
        ext k
        by_cases hki : k = i
        · subst hki
          simp [ω.2.1]
        · by_cases hkj : k = j
          · subst hkj
            simp [hki, ω.2.2]
          · simp [hki, hkj]
      right_inv := fun f ↦ by
        ext k
        simp [k.2.1, k.2.2] }
  have hsubcard : Fintype.card {k : Fin N // k ≠ i ∧ k ≠ j} = N - 2 := by
    have hfilt :
        (Finset.univ.filter (fun k : Fin N ↦ k ≠ i ∧ k ≠ j)) =
          (Finset.univ : Finset (Fin N)) \ {i, j} := by
      ext k
      simp [not_or]
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hij]
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, card_coin, hsubcard]

private lemma sum_groismanGreenCount (N : ℕ) :
    ∑ ω : CoinSeq N, (groismanGreenCount ω : ℝ) = (N : ℝ) * (2 : ℝ) ^ (N - 1) := by
  have hterm :
      ∀ ω : CoinSeq N,
        (groismanGreenCount ω : ℝ) =
          ∑ i : Fin N, if ω i = .heads then (1 : ℝ) else 0 := by
    intro ω
    rw [groismanGreenCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin N, (∑ ω : CoinSeq N, if ω i = .heads then (1 : ℝ) else 0) =
      (2 : ℝ) ^ (N - 1) := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_coinSeq_heads_at i,
      Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_groismanGreenCount_sq {N : ℕ} (hN : 1 ≤ N) :
    ∑ ω : CoinSeq N, (groismanGreenCount ω : ℝ) ^ 2 =
      (N : ℝ) * (2 : ℝ) ^ (N - 1) + (N : ℝ) * ((N : ℝ) - 1) * (2 : ℝ) ^ (N - 2) := by
  have hterm :
      ∀ ω : CoinSeq N,
        (groismanGreenCount ω : ℝ) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N,
            if ω i = .heads ∧ ω j = .heads then (1 : ℝ) else 0 := by
    intro ω
    have h1 :
        (groismanGreenCount ω : ℝ) =
          ∑ i : Fin N, if ω i = .heads then (1 : ℝ) else 0 := by
      rw [groismanGreenCount_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [h1, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hi : ω i = .heads <;> by_cases hj : ω j = .heads <;> simp [hi, hj]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (CoinSeq N)))]
  have hpair :
      ∀ i j : Fin N,
        (∑ ω : CoinSeq N, if ω i = .heads ∧ ω j = .heads then (1 : ℝ) else 0) =
          if j = i then (2 : ℝ) ^ (N - 1) else (2 : ℝ) ^ (N - 2) := by
    intro i j
    by_cases hij : j = i
    · subst hij
      simp only [and_self, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_coinSeq_heads_at j,
        Nat.cast_pow, Nat.cast_ofNat]
    · simp only [hij, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_coinSeq_heads_two (Ne.symm hij), Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hpair]
  have hsplit :
      ∀ i : Fin N,
        (∑ j : Fin N, if j = i then (2 : ℝ) ^ (N - 1) else (2 : ℝ) ^ (N - 2)) =
          (2 : ℝ) ^ (N - 1) + ((N : ℝ) - 1) * (2 : ℝ) ^ (N - 2) := by
    intro i
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin N ↦ if j = i then (2 : ℝ) ^ (N - 1) else (2 : ℝ) ^ (N - 2))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest :
        (∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
          if j = i then (2 : ℝ) ^ (N - 1) else (2 : ℝ) ^ (N - 2)) =
          ((N : ℝ) - 1) * (2 : ℝ) ^ (N - 2) := by
      have hcongr :
          (∑ j ∈ (Finset.univ : Finset (Fin N)).erase i,
            if j = i then (2 : ℝ) ^ (N - 1) else (2 : ℝ) ^ (N - 2)) =
            ∑ _ ∈ (Finset.univ : Finset (Fin N)).erase i, (2 : ℝ) ^ (N - 2) :=
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr fun hji ↦ (Finset.ne_of_mem_erase hj hji).elim
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
    rw [hrest]
  simp_rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma mean_sq_dev_greenShare {N : ℕ} (hN : 1 ≤ N) :
    (1 / (2 : ℝ) ^ N) * ∑ ω : CoinSeq N, ((groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2) ^ 2 =
      1 / (4 * (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hpow1 : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  have hexp :
      ∑ ω : CoinSeq N, ((groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2) ^ 2 =
        (∑ ω : CoinSeq N, (groismanGreenCount ω : ℝ) ^ 2) / (N : ℝ) ^ 2 -
          (∑ ω : CoinSeq N, (groismanGreenCount ω : ℝ)) / (N : ℝ) +
          (2 : ℝ) ^ N / 4 := by
    have hterm :
        ∀ ω : CoinSeq N,
          ((groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2) ^ 2 =
            (groismanGreenCount ω : ℝ) ^ 2 / (N : ℝ) ^ 2 -
              (groismanGreenCount ω : ℝ) / (N : ℝ) + 1 / 4 := by
      intro ω
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
      Finset.sum_const, Finset.card_univ, card_coinSeq, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    ring
  rw [hexp, sum_groismanGreenCount N, sum_groismanGreenCount_sq hN]
  rcases Nat.eq_or_lt_of_le hN with rfl | hN2
  · simp only [Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero, pow_one]
    norm_num
  · have hpow2 : (2 : ℝ) ^ N = 4 * (2 : ℝ) ^ (N - 2) := by
      have hsub : N = (N - 2) + 2 := by omega
      conv_lhs => rw [hsub, pow_add]
      norm_num
      ring
    have h2ne : (2 : ℝ) ^ (N - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hpow2]
    have hpow12 : (2 : ℝ) ^ (N - 1) = 2 * (2 : ℝ) ^ (N - 2) := by
      have hsub : N - 1 = (N - 2) + 1 := by omega
      rw [hsub, pow_succ']
    rw [hpow12]
    field_simp
    ring

/-! #### Groisman's three probability questions and the `1 / 3` limit -/

/-- **Groisman Question 1**: On any single toss `i : Fin N` in `CoinSeq N`, the induced
probability that the coin lands Heads is `1 / 2`. -/
theorem groisman_single_toss_heads_prob {N : ℕ} (i : Fin N) :
    inducedPointProb (fun ω : CoinSeq N ↦ ω i) .heads = 1 / 2 := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [inducedPointProb_def, card_coinSeq, card_coinSeq_heads_at i]
  have hpow : (2 : ℝ) ^ N = 2 * (2 : ℝ) ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ']
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, hpow]
  have hne : (2 : ℝ) ^ (N - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- Expected proportion of green balls in Groisman's box after `N` independent fair coin tosses:
`E[G / (G + R)] = (1 / 2^N) * ∑ ω : CoinSeq N, G(ω) / (G(ω) + R(ω))`. -/
noncomputable def groismanExpectedGreenShare (N : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ N) *
    ∑ ω : CoinSeq N,
      (groismanGreenCount ω : ℝ) / ((groismanGreenCount ω : ℝ) + (groismanRedCount ω : ℝ))

/-- Definitional formula for `groismanExpectedGreenShare`. -/
theorem groismanExpectedGreenShare_def (N : ℕ) :
    groismanExpectedGreenShare N =
      (1 / (2 : ℝ) ^ N) *
        ∑ ω : CoinSeq N,
          (groismanGreenCount ω : ℝ) /
            ((groismanGreenCount ω : ℝ) + (groismanRedCount ω : ℝ)) := by
  unfold groismanExpectedGreenShare
  rfl

/-- Exact binomial summation formula for `groismanExpectedGreenShare N`:
`groismanExpectedGreenShare N = (1 / 2^N) * ∑ k ∈ range (N + 1), C(N, k) * k / (2 * N - k)`. -/
theorem groismanExpectedGreenShare_eq_binomial (N : ℕ) :
    groismanExpectedGreenShare N =
      (1 / (2 : ℝ) ^ N) *
        ∑ k ∈ Finset.range (N + 1), (Nat.choose N k : ℝ) * (k : ℝ) / (2 * (N : ℝ) - (k : ℝ)) := by
  rw [groismanExpectedGreenShare_def]
  congr 1
  have hmaps :
      ∀ ω ∈ (Finset.univ : Finset (CoinSeq N)),
        groismanGreenCount ω ∈ Finset.range (N + 1) := by
    intro ω _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (groismanGreenCount_le ω))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm :
      ∀ ω ∈ Finset.univ.filter (fun ω : CoinSeq N ↦ groismanGreenCount ω = k),
        (groismanGreenCount ω : ℝ) /
          ((groismanGreenCount ω : ℝ) + (groismanRedCount ω : ℝ)) =
          (k : ℝ) / (2 * (N : ℝ) - (k : ℝ)) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    rw [groisman_total_balls_cast ω, hω]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_groismanGreenCount_eq_choose N k,
    nsmul_eq_mul, mul_div_assoc]

private lemma groismanExpectedGreenShare_abs_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |groismanExpectedGreenShare N - 1 / 3| ≤ 2 / (3 * Real.sqrt (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have h2Npos : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
  have h2Nne : (2 : ℝ) ^ N ≠ 0 := ne_of_gt h2Npos
  have hrewrite :
      groismanExpectedGreenShare N - 1 / 3 =
        (1 / (2 : ℝ) ^ N) *
          ∑ ω : CoinSeq N,
            (((groismanGreenCount ω : ℝ) / (N : ℝ)) /
              (2 - (groismanGreenCount ω : ℝ) / (N : ℝ)) - 1 / 3) := by
    rw [groismanExpectedGreenShare_def]
    have hsum1 :
        (1 / (2 : ℝ) ^ N) * ∑ _ : CoinSeq N, (1 / 3 : ℝ) = 1 / 3 := by
      rw [Finset.sum_const, Finset.card_univ, card_coinSeq, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      field_simp
    have hterm :
        ∀ ω : CoinSeq N,
          (groismanGreenCount ω : ℝ) /
            ((groismanGreenCount ω : ℝ) + (groismanRedCount ω : ℝ)) =
            ((groismanGreenCount ω : ℝ) / (N : ℝ)) /
              (2 - (groismanGreenCount ω : ℝ) / (N : ℝ)) := by
      intro ω
      rw [groisman_total_balls_cast ω]
      field_simp
    simp_rw [hterm]
    calc
      (1 / (2 : ℝ) ^ N) *
          ∑ ω : CoinSeq N,
            ((groismanGreenCount ω : ℝ) / (N : ℝ)) /
              (2 - (groismanGreenCount ω : ℝ) / (N : ℝ)) - 1 / 3
        = (1 / (2 : ℝ) ^ N) *
            (∑ ω : CoinSeq N,
              ((groismanGreenCount ω : ℝ) / (N : ℝ)) /
                (2 - (groismanGreenCount ω : ℝ) / (N : ℝ)) -
              ∑ _ : CoinSeq N, (1 / 3 : ℝ)) := by
          rw [mul_sub, hsum1]
      _ = (1 / (2 : ℝ) ^ N) *
            ∑ ω : CoinSeq N,
              (((groismanGreenCount ω : ℝ) / (N : ℝ)) /
                (2 - (groismanGreenCount ω : ℝ) / (N : ℝ)) - 1 / 3) := by
          rw [Finset.sum_sub_distrib]
  have hpointwise :
      ∀ ω : CoinSeq N,
        |((groismanGreenCount ω : ℝ) / (N : ℝ)) /
          (2 - (groismanGreenCount ω : ℝ) / (N : ℝ)) - 1 / 3| ≤
          (4 / 3) * |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2| := by
    intro ω
    set g : ℝ := (groismanGreenCount ω : ℝ) / (N : ℝ)
    have hg0 : 0 ≤ g := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
    have hg1 : g ≤ 1 := by
      rw [div_le_one hNpos]
      exact Nat.cast_le.mpr (groismanGreenCount_le ω)
    have hden_ge : (3 : ℝ) ≤ 3 * (2 - g) := by linarith
    have hden_pos : (0 : ℝ) < 3 * (2 - g) := by linarith
    have hden_ne : 2 - g ≠ 0 := by linarith
    have hid : g / (2 - g) - 1 / 3 = (4 * (g - 1 / 2)) / (3 * (2 - g)) := by
      field_simp
      ring
    rw [hid, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hden_pos]
    calc
      4 * |g - 1 / 2| / (3 * (2 - g)) ≤ 4 * |g - 1 / 2| / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = (4 / 3) * |g - 1 / 2| := by ring
  have hCS :
      ((1 / (2 : ℝ) ^ N) *
        ∑ ω : CoinSeq N, |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2|) ^ 2 ≤
        1 / (4 * (N : ℝ)) := by
    have hcs_raw :=
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (CoinSeq N))
        (fun ω ↦ |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, card_coinSeq, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, sq_abs] at hcs_raw
    calc
      ((1 / (2 : ℝ) ^ N) *
        ∑ ω : CoinSeq N, |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2|) ^ 2
        = ((∑ ω : CoinSeq N, |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2|) ^ 2) /
            ((2 : ℝ) ^ N) ^ 2 := by ring
      _ ≤ ((∑ ω : CoinSeq N, ((groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2) ^ 2) *
            (2 : ℝ) ^ N) / ((2 : ℝ) ^ N) ^ 2 :=
          div_le_div_of_nonneg_right hcs_raw (sq_nonneg _)
      _ = (1 / (2 : ℝ) ^ N) *
            ∑ ω : CoinSeq N, ((groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2) ^ 2 := by
          rw [sq, div_mul_eq_div_div, mul_div_cancel_right₀ _ h2Nne, one_div_mul_eq_div]
      _ = 1 / (4 * (N : ℝ)) := mean_sq_dev_greenShare hN
  have hL1 :
      (1 / (2 : ℝ) ^ N) *
        ∑ ω : CoinSeq N, |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2| ≤
        1 / (2 * Real.sqrt (N : ℝ)) := by
    have hnonneg :
        0 ≤ (1 / (2 : ℝ) ^ N) *
          ∑ ω : CoinSeq N, |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2| :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hrhs_nonneg : 0 ≤ 1 / (2 * Real.sqrt (N : ℝ)) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    have hsq_eq : 1 / (4 * (N : ℝ)) = (1 / (2 * Real.sqrt (N : ℝ))) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hNpos)]
      ring
    have hsqrt_eq : Real.sqrt (1 / (4 * (N : ℝ))) = 1 / (2 * Real.sqrt (N : ℝ)) := by
      rw [hsq_eq, Real.sqrt_sq hrhs_nonneg]
    calc
      (1 / (2 : ℝ) ^ N) *
          ∑ ω : CoinSeq N, |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2|
        = Real.sqrt (((1 / (2 : ℝ) ^ N) *
            ∑ ω : CoinSeq N, |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2|) ^ 2) :=
          (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt (1 / (4 * (N : ℝ))) := Real.sqrt_le_sqrt hCS
      _ = 1 / (2 * Real.sqrt (N : ℝ)) := hsqrt_eq
  rw [hrewrite, abs_mul, abs_of_pos (one_div_pos.mpr h2Npos)]
  calc
    (1 / (2 : ℝ) ^ N) *
        |∑ ω : CoinSeq N,
          (((groismanGreenCount ω : ℝ) / (N : ℝ)) /
            (2 - (groismanGreenCount ω : ℝ) / (N : ℝ)) - 1 / 3)|
      ≤ (1 / (2 : ℝ) ^ N) *
          ∑ ω : CoinSeq N,
            |((groismanGreenCount ω : ℝ) / (N : ℝ)) /
              (2 - (groismanGreenCount ω : ℝ) / (N : ℝ)) - 1 / 3| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
          (le_of_lt (one_div_pos.mpr h2Npos))
    _ ≤ (1 / (2 : ℝ) ^ N) *
          ∑ ω : CoinSeq N, (4 / 3) * |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2| :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ω _ ↦ hpointwise ω) (le_of_lt (one_div_pos.mpr h2Npos))
    _ = (4 / 3) *
          ((1 / (2 : ℝ) ^ N) *
            ∑ ω : CoinSeq N, |(groismanGreenCount ω : ℝ) / (N : ℝ) - 1 / 2|) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ (4 / 3) * (1 / (2 * Real.sqrt (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hL1 (by norm_num)
    _ = 2 / (3 * Real.sqrt (N : ℝ)) := by ring

/-- **Groisman Question 2 (asymptotic `1 / 3` limit)**: as the number of coin tosses `N → ∞`, the
expected proportion `groismanExpectedGreenShare N` of green balls in the box converges to
`1 / 3`. -/
theorem tendsto_groismanExpectedGreenShare :
    Filter.Tendsto groismanExpectedGreenShare Filter.atTop (nhds (1 / 3)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt :
      Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmul :
      Filter.Tendsto (fun N : ℕ ↦ (3 : ℝ) * Real.sqrt (N : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hsqrt
  have hbound :
      Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) / ((3 : ℝ) * Real.sqrt (N : ℝ))) Filter.atTop
        (nhds 0) :=
    tendsto_const_nhds.div_atTop hmul
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs]
  exact groismanExpectedGreenShare_abs_sub_le hN

/-- **Groisman Question 3 (`N = 1` single-toss case)**: for a single fair coin toss (`N = 1`),
the expected green ball share equals `1 / 2` (averaging `0 / 2 = 0` on Tails and `1 / 1 = 1` on
Heads). -/
theorem groismanExpectedGreenShare_one : groismanExpectedGreenShare 1 = 1 / 2 := by
  rw [groismanExpectedGreenShare_eq_binomial 1, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- **Groisman Question 3 (conditioning on drawing any ball for `N = 1`)**: because every single
coin toss deposits at least one ball in the box (`0 < G(ω) + R(ω)`), conditioning on drawing a
ball regardless of colour yields credence `1 / 2` that the coin landed Heads. -/
theorem groisman_one_toss_cond_heads_given_ball :
    inducedCondSampleGivenEvent
      (fun ω : CoinSeq 1 ↦ decide (0 < groismanGreenCount ω + groismanRedCount ω))
      {ω : CoinSeq 1 | ω 0 = .heads} {true} = 1 / 2 := by
  rw [inducedCondSampleGivenEvent_eq_card_div]
  have hc1 :
      (Finset.univ.filter
        (fun ω : CoinSeq 1 ↦
          decide (0 < groismanGreenCount ω + groismanRedCount ω) ∈ ({true} : Set Bool) ∧
            ω ∈ ({ω : CoinSeq 1 | ω 0 = .heads} : Set (CoinSeq 1)))).card = 1 := by
    have hsub :
        Finset.univ.filter
          (fun ω : CoinSeq 1 ↦
            decide (0 < groismanGreenCount ω + groismanRedCount ω) ∈ ({true} : Set Bool) ∧
              ω ∈ ({ω : CoinSeq 1 | ω 0 = .heads} : Set (CoinSeq 1))) =
          Finset.univ.filter (fun ω : CoinSeq 1 ↦ ω 0 = .heads) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
        decide_eq_true_eq, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_groismanGreenCount_add_redCount ω)
    rw [hsub, card_coinSeq_heads_at 0]
    norm_num
  have hc2 :
      (Finset.univ.filter
        (fun ω : CoinSeq 1 ↦
          decide (0 < groismanGreenCount ω + groismanRedCount ω) ∈
            ({true} : Set Bool))).card = 2 := by
    have huniv :
        Finset.univ.filter
          (fun ω : CoinSeq 1 ↦
            decide (0 < groismanGreenCount ω + groismanRedCount ω) ∈ ({true} : Set Bool)) =
          (Finset.univ : Finset (CoinSeq 1)) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
        decide_eq_true_eq, iff_true]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_groismanGreenCount_add_redCount ω)
    rw [huniv, Finset.card_univ, card_coinSeq]
    norm_num
  rw [hc1, hc2]
  norm_num

end Papers.arxiv_2403_16666
