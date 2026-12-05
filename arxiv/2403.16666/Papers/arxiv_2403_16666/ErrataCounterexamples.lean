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

public import Papers.arxiv_2403_16666.GrumpyAndAmbiguity

import Mathlib.Tactic.NormNum

/-!
# Counterexamples for Typographical Discrepancies in the Thirder Equations

This module formalizes explicit counterexamples documenting two typographical discrepancies in
Section 4 of Piva and Ruffolo (`arXiv:2403.16666v1`):

1. **Awakening map label swap**: In the literal printed definition of the Thirder awakening map
   $a : \Omega_{C,D} \to \mathcal{A}$, the outputs on
   $(T, \mathrm{Mo})$ and $(H, \mathrm{Tu})$ are printed as $S$ and $A$ respectively. Defining
   `thirderMapPrinted` by those literal printed clauses yields $p((T, \mathrm{Mo}) \mathbin{\&} A)
   = 0 \neq 1/4$ and $p((H, \mathrm{Tu}) \mathbin{\&} A) = 1/4 \neq 0$, whereas the subsequent
   joint probability display and experiment rules specify
   $p((T, \mathrm{Mo}) \mathbin{\&} A) = 1/4$ and $p((H, \mathrm{Tu}) \mathbin{\&} A) = 0$.
2. **Duplicate row labels in day-conditioned Thirder credences**: In the display of
   experimentalist credences, two entries are printed as
   $p(T \mathbin{\&} A \mid \mathrm{Tu}) = 0$, whereas the consistent Thirder conditional
   probability gives $p(T \mathbin{\&} A \mid \mathrm{Tu}) = 1/2 \neq 0$ (matching the Halfer
   Tuesday projection $p_T(T \mathbin{\&} (A_T = 1)) = 1/2$).
3. **Numerator label in Grumpy's Tails conditional credence**: In the second line of
   `\label{eq:credence_Grumpy}`, the numerator of $p(T \mid A)$ is printed as $p(T, H)$ followed
   by $= \frac{1/2}{3/4} = 2/3$; in the Grumpy model the mutually exclusive coin outcomes satisfy
   $p(T \cap H) = 0 \neq 1/2$, whereas the marginal probability from `\label{eq:marginals}` is
   $p(A, T) = 1/2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2403_16666.thirderMapPrinted`: literal printed Thirder awakening map on
  `CoinDay`.
- `Papers.arxiv_2403_16666.erratum_thirderMapPrinted_joint_tails_monday`,
  `Papers.arxiv_2403_16666.erratum_thirderMapPrinted_joint_heads_tuesday`,
  `Papers.arxiv_2403_16666.erratum_thirderMapPrinted_joint_tails_monday_asleep`,
  `Papers.arxiv_2403_16666.erratum_thirderMapPrinted_joint_heads_tuesday_asleep`,
  `Papers.arxiv_2403_16666.thirderMapPrinted_ne_thirderMap`: refutations of the printed joint
  probabilities under `thirderMapPrinted`.
- `Papers.arxiv_2403_16666.erratum_thirder_cond_tails_awake_tuesday`,
  `Papers.arxiv_2403_16666.erratum_thirder_cond_tails_asleep_tuesday`: refutations of the
  typographically duplicated Tuesday conditional probability entries.
- `Papers.arxiv_2403_16666.erratum_grumpy_tails_heads_inter_zero`: refutation of the
  typographical numerator $p(T, H) = 1/2$ in `\label{eq:credence_Grumpy}`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{def:function_coin_day}` and `\label{eq:thirder_probs}`: `thirderMapPrinted`,
  `erratum_thirderMapPrinted_joint_tails_monday`, `erratum_thirderMapPrinted_joint_heads_tuesday`.
- `\label{eq:joint_probs_thirder}`: `erratum_thirder_cond_tails_awake_tuesday`,
  `erratum_thirder_cond_tails_asleep_tuesday`.
- `\label{eq:credence_Grumpy}`: `erratum_grumpy_tails_heads_inter_zero`.

## Formalization Notes

None (this module formalizes the counterexamples recorded in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_16666

/-! ### Discrepancy 1: Printed Thirder awakening map vs. Thirder joint probabilities -/

/-- Literal printed awakening map `a : CoinDay → AwakeningStatus` from the Thirder section:
`(H, Mo) ↦ awake`, `(T, Mo) ↦ asleep`, `(H, Tu) ↦ awake`, `(T, Tu) ↦ awake`. -/
def thirderMapPrinted : CoinDay → AwakeningStatus
  | (.heads, .monday) => .awake
  | (.tails, .monday) => .asleep
  | (.heads, .tuesday) => .awake
  | (.tails, .tuesday) => .awake

/-- Definitional formula for `thirderMapPrinted`. -/
theorem thirderMapPrinted_def (cd : CoinDay) :
    thirderMapPrinted cd = match cd with
      | (.heads, .monday) => .awake
      | (.tails, .monday) => .asleep
      | (.heads, .tuesday) => .awake
      | (.tails, .tuesday) => .awake := by
  unfold thirderMapPrinted
  rfl

/-- Evaluation of `thirderMapPrinted` on `(Coin.heads, Day.monday)`. -/
@[simp]
theorem thirderMapPrinted_heads_monday : thirderMapPrinted (.heads, .monday) = .awake := by
  unfold thirderMapPrinted
  rfl

/-- Evaluation of `thirderMapPrinted` on `(Coin.tails, Day.monday)`. -/
@[simp]
theorem thirderMapPrinted_tails_monday : thirderMapPrinted (.tails, .monday) = .asleep := by
  unfold thirderMapPrinted
  rfl

/-- Evaluation of `thirderMapPrinted` on `(Coin.heads, Day.tuesday)`. -/
@[simp]
theorem thirderMapPrinted_heads_tuesday : thirderMapPrinted (.heads, .tuesday) = .awake := by
  unfold thirderMapPrinted
  rfl

/-- Evaluation of `thirderMapPrinted` on `(Coin.tails, Day.tuesday)`. -/
@[simp]
theorem thirderMapPrinted_tails_tuesday : thirderMapPrinted (.tails, .tuesday) = .awake := by
  unfold thirderMapPrinted
  rfl

private lemma thirderMapPrinted_joint_eq_div (cd : CoinDay) (a : AwakeningStatus) :
    inducedJointProb thirderMapPrinted {a} {cd} =
      ((Finset.univ.filter
        (fun ω : CoinDay ↦ thirderMapPrinted ω ∈ ({a} : Set AwakeningStatus) ∧
          ω ∈ ({cd} : Set CoinDay))).card : ℝ) / 4 := by
  rw [inducedJointProb_def, card_coinDay, Nat.cast_ofNat]

/-- Under the literal printed map `thirderMapPrinted`, the joint probability
`p((T, Mo) & A)` equals `0` and therefore differs from the printed `1 / 4`. -/
theorem erratum_thirderMapPrinted_joint_tails_monday :
    inducedJointProb thirderMapPrinted {.awake} {(.tails, .monday)} = 0 ∧
      inducedJointProb thirderMapPrinted {.awake} {(.tails, .monday)} ≠ (1 / 4 : ℝ) := by
  have h0 : inducedJointProb thirderMapPrinted {.awake} {(.tails, .monday)} = 0 := by
    rw [thirderMapPrinted_joint_eq_div]
    have hc : (Finset.univ.filter
        (fun ω : CoinDay ↦ thirderMapPrinted ω ∈ ({.awake} : Set AwakeningStatus) ∧
          ω ∈ ({(.tails, .monday)} : Set CoinDay))).card = 0 := by decide
    rw [hc]; norm_num
  refine ⟨h0, ?_⟩
  rw [h0]
  norm_num

/-- Under the literal printed map `thirderMapPrinted`, the joint probability
`p((H, Tu) & A)` equals `1 / 4` and therefore differs from the printed `0`. -/
theorem erratum_thirderMapPrinted_joint_heads_tuesday :
    inducedJointProb thirderMapPrinted {.awake} {(.heads, .tuesday)} = 1 / 4 ∧
      inducedJointProb thirderMapPrinted {.awake} {(.heads, .tuesday)} ≠ (0 : ℝ) := by
  have hq : inducedJointProb thirderMapPrinted {.awake} {(.heads, .tuesday)} = 1 / 4 := by
    rw [thirderMapPrinted_joint_eq_div]
    have hc : (Finset.univ.filter
        (fun ω : CoinDay ↦ thirderMapPrinted ω ∈ ({.awake} : Set AwakeningStatus) ∧
          ω ∈ ({(.heads, .tuesday)} : Set CoinDay))).card = 1 := by decide
    rw [hc]; norm_num
  refine ⟨hq, ?_⟩
  rw [hq]
  norm_num

/-- Under the literal printed map `thirderMapPrinted`, the complementary joint probability
`p((T, Mo) & S)` equals `1 / 4` rather than `0`. -/
theorem erratum_thirderMapPrinted_joint_tails_monday_asleep :
    inducedJointProb thirderMapPrinted {.asleep} {(.tails, .monday)} = 1 / 4 ∧
      inducedJointProb thirderMapPrinted {.asleep} {(.tails, .monday)} ≠ (0 : ℝ) := by
  have hq : inducedJointProb thirderMapPrinted {.asleep} {(.tails, .monday)} = 1 / 4 := by
    rw [thirderMapPrinted_joint_eq_div]
    have hc : (Finset.univ.filter
        (fun ω : CoinDay ↦ thirderMapPrinted ω ∈ ({.asleep} : Set AwakeningStatus) ∧
          ω ∈ ({(.tails, .monday)} : Set CoinDay))).card = 1 := by decide
    rw [hc]; norm_num
  refine ⟨hq, ?_⟩
  rw [hq]
  norm_num

/-- Under the literal printed map `thirderMapPrinted`, the complementary joint probability
`p((H, Tu) & S)` equals `0` rather than `1 / 4`. -/
theorem erratum_thirderMapPrinted_joint_heads_tuesday_asleep :
    inducedJointProb thirderMapPrinted {.asleep} {(.heads, .tuesday)} = 0 ∧
      inducedJointProb thirderMapPrinted {.asleep} {(.heads, .tuesday)} ≠ (1 / 4 : ℝ) := by
  have h0 : inducedJointProb thirderMapPrinted {.asleep} {(.heads, .tuesday)} = 0 := by
    rw [thirderMapPrinted_joint_eq_div]
    have hc : (Finset.univ.filter
        (fun ω : CoinDay ↦ thirderMapPrinted ω ∈ ({.asleep} : Set AwakeningStatus) ∧
          ω ∈ ({(.heads, .tuesday)} : Set CoinDay))).card = 0 := by decide
    rw [hc]; norm_num
  refine ⟨h0, ?_⟩
  rw [h0]
  norm_num

/-- The literal printed awakening map `thirderMapPrinted` differs from the consistent Thirder
awakening map `thirderMap`. -/
theorem thirderMapPrinted_ne_thirderMap : thirderMapPrinted ≠ thirderMap := by
  intro h
  have htm : thirderMapPrinted (.tails, .monday) = thirderMap (.tails, .monday) :=
    congrFun h (.tails, .monday)
  rw [thirderMapPrinted_tails_monday, thirderMap_tails_monday] at htm
  cases htm

/-! ### Discrepancy 2: Tuesday conditional credences for the Thirder experimentalists -/

/-- Under the consistent Thirder experimentalist conditional credence
`thirderCondCoinAwakeGivenDay`, the Tuesday probability `p(T & A | Tu)` equals `1 / 2` and
therefore differs from the value `0` printed in the Tuesday rows. -/
theorem erratum_thirder_cond_tails_awake_tuesday :
    thirderCondCoinAwakeGivenDay .tails .awake .tuesday = 1 / 2 ∧
      thirderCondCoinAwakeGivenDay .tails .awake .tuesday ≠ (0 : ℝ) := by
  refine ⟨thirder_cond_tails_awake_given_tuesday, ?_⟩
  rw [thirder_cond_tails_awake_given_tuesday]
  norm_num

/-- Under the consistent Thirder experimentalist conditional credence
`thirderCondCoinAwakeGivenDay`, the Tuesday probability `p(T & S | Tu)` equals `0` and
therefore differs from the value `1 / 2` printed on the third row. -/
theorem erratum_thirder_cond_tails_asleep_tuesday :
    thirderCondCoinAwakeGivenDay .tails .asleep .tuesday = 0 ∧
      thirderCondCoinAwakeGivenDay .tails .asleep .tuesday ≠ (1 / 2 : ℝ) := by
  refine ⟨thirder_cond_tails_asleep_given_tuesday, ?_⟩
  rw [thirder_cond_tails_asleep_given_tuesday]
  norm_num

/-! ### Discrepancy 3: Numerator label `p(T, H)` vs. `p(A, T)` in Grumpy's Tails credence -/

/-- Under Grumpy's causal joint probability mass function `grumpyJointPMF`, the event that the
coin lands both Tails and Heads is empty and has probability `0 ≠ 1 / 2`, whereas the marginal
probability `grumpyMarginalAwakeTails` (`p(A, T)`) equals `1 / 2` and dividing `0` by
`grumpyMarginalAwake` (`3 / 4`) yields `0 ≠ 2 / 3`. -/
theorem erratum_grumpy_tails_heads_inter_zero :
    ProbabilityTheory.finsetProb grumpyJointPMF
        (Finset.univ.filter (fun x : Coin × Day × AwakeningStatus ↦
          x.1 = .tails ∧ x.1 = .heads)) = 0 ∧
      ProbabilityTheory.finsetProb grumpyJointPMF
        (Finset.univ.filter (fun x : Coin × Day × AwakeningStatus ↦
          x.1 = .tails ∧ x.1 = .heads)) ≠ (1 / 2 : ℝ) ∧
      ProbabilityTheory.finsetProb grumpyJointPMF
          (Finset.univ.filter (fun x : Coin × Day × AwakeningStatus ↦
            x.1 = .tails ∧ x.1 = .heads)) / grumpyMarginalAwake ≠ (2 / 3 : ℝ) ∧
      grumpyMarginalAwakeTails = 1 / 2 := by
  have hempty :
      Finset.univ.filter (fun x : Coin × Day × AwakeningStatus ↦
        x.1 = .tails ∧ x.1 = .heads) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro ht hh
    rw [ht] at hh
    cases hh
  have h0 :
      ProbabilityTheory.finsetProb grumpyJointPMF
        (Finset.univ.filter (fun x : Coin × Day × AwakeningStatus ↦
          x.1 = .tails ∧ x.1 = .heads)) = 0 := by
    rw [hempty, ProbabilityTheory.finsetProb_empty]
  refine ⟨h0, ?_, ?_, grumpyMarginalAwakeTails_eq⟩
  · rw [h0]
    norm_num
  · rw [h0, zero_div]
    norm_num

end Papers.arxiv_2403_16666
