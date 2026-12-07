# Misère Cricket Pitch (`arXiv:2411.17518`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard J. Nowakowski and Ethan J. Saunders, *"Mis\`ere Cricket Pitch"*
(`arXiv:2411.17518`). All definitions, theorems, lemmas, corollaries, and examples are proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external
megatheorems. Four minor discrepancies in the source preprint are documented with formal
disproofs and adjusted formulations in [Formalization Notes](#formalization-notes).

## Formalization Notes

The following discrepancies were identified in `main.tex`
(`arXiv:2411.17518`, Richard J. Nowakowski & Ethan J. Saunders). Each is accompanied by a
formally verified counterexample or disproof and its amended statement in Lean 4 under standard
Lean axioms.

1. **Section 1.1, bullet example (`main.tex:241`, `2,1 ⊙ + ⊙ 1,2 ≠ 0`)**:
   Under the paper's roller-out bump indexing convention (`a_m ... a_1 ⊙ b_1 ... b_n`,
   `main.tex:252`), the position `2,1 ⊙` has `a_1 = 1` adjacent to the roller and `a_2 = 2`
   outward (`⟨[1, 2], []⟩`), so its Left options are `2 ⊙ ≡_B 0` and `⊙ 1 = -1`. In the
   Blocking universe `B`, the sum `2,1 ⊙ + ⊙ 1,2` is in fact misère-equivalent to `0`:
   - Disproof: `Papers.arxiv_2411_17518.two_one_left_add_one_two_right_equiv_zero`
     proves `SetTheory.PGame.MisereEquivOn SetTheory.PGame.blockingUniverse ((⟨[1, 2], []⟩).toPGame + (⟨[], [1, 2]⟩).toPGame) 0`.
   - Reversed ordering: for `1,2 ⊙ + ⊙ 2,1` (`⟨[2, 1], []⟩` and `⟨[], [2, 1]⟩`), the claimed
     non-equivalence holds (`Papers.arxiv_2411_17518.one_two_left_add_two_one_right_not_equiv_zero`).

2. **Section 2, Corollary ("Odd tails are removable", `main.tex:281–284`)**:
   The statement claims `o(α ⊙ β, γ) = o(α ⊙ β)` whenever every element of `γ` is odd, omitting
   the hypothesis `β ≠ []` that appears in Lemma 2 (`main.tex:275–277`). When `β` is empty,
   removing an odd tail changes the outcome (both when `α = []`, since `o(⊙ 1) = L ≠ N = o(⊙)`,
   and when `α ≠ []`, since `o(1 ⊙ 1) = P ≠ R = o(1 ⊙)`):
   - Disproofs and concrete witnesses: `Papers.arxiv_2411_17518.not_forall_odd_tail_removable`,
     `Papers.arxiv_2411_17518.not_forall_odd_tail_removable_nonempty_left`,
     `Papers.arxiv_2411_17518.odd_tail_removable_empty_counterexample`, and
     `Papers.arxiv_2411_17518.odd_tail_removable_empty_left_nonempty_counterexample`.
   - Adjusted formulation (adding `β ≠ []`, and symmetrically `α ≠ []` on the left):
     `Papers.arxiv_2411_17518.outcome_append_all_odd_right` and
     `Papers.arxiv_2411_17518.outcome_append_all_odd_left`.

3. **Section 1.1 (`main.tex:247`) vs. Section 4 (`main.tex:485`), second challenge board**:
   Section 1.1 asks for the winner of `6,4,2,1 ⊙ 1,3,5,7,8`, whereas Section 4 answers the
   altered board `6,4,2,1 ⊙ 2,3,5,7,8` and states that Left wins (`M(α) = 1`, `M(β) = ∞`).
   For the literal Section 1.1 board `6,4,2,1 ⊙ 1,3,5,7,8`, we have `M(α) = M(β) = 1`, so by
   Theorem 2(3) the outcome is `N` (next player wins) rather than `L`:
   - Literal Section 1.1 board (`o = N ≠ L`):
     `Papers.arxiv_2411_17518.challenge_example_two_sec1`.
   - Section 4 board (`o = L`):
     `Papers.arxiv_2411_17518.challenge_example_two_sec4`.

4. **Section 3, Theorem 3 (`main.tex:471`, `N if ℓ = s`)**:
   The middle branch of the outcome formula prints `ℓ = s` with an unbound symbol `s` in place
   of `ℓ = r`. The formalization proves the theorem with the intended condition `l = r`
   (`Papers.arxiv_2411_17518.disjunctive_sum_one_bump_outcome` and
   `Papers.arxiv_2411_17518.disjunctive_sum_one_bump_outcome_iff`).

## Source & Attribution

- **Title**: *Mis\`ere Cricket Pitch*
- **Author(s)**: Richard J. Nowakowski, Ethan J. Saunders
- **Copyright**: Copyright © 2024 Richard J. Nowakowski, Ethan J. Saunders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17518 (`arXiv:2411.17518v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

### Shared Foundations (`PaperLib/`)

- `PaperLib/SetTheory/Game/Misere.lean`: misère win predicates (`MisereWinsLeftFirst`,
  `MisereWinsRightFirst`), outcome classifier `misereOutcome`, misère universes
  `IsMisereUniverse`, and universe preorder/congruence `MisereLEOn`/`MisereEquivOn` on
  `SetTheory.PGame`.
- `PaperLib/SetTheory/Game/Blocking.lean`: hereditarily blocking pre-games `IsBlocking`,
  `blockingUniverse`, and proof that `blockingUniverse` is a misère universe
  (`isMisereUniverse_blockingUniverse`).

### Paper Formalization (`Papers/arxiv_2411_17518/`)

- `Papers/arxiv_2411_17518.lean`: umbrella module re-exporting the paper formalization.
- `Papers/arxiv_2411_17518/Defs.lean`: board carrier `CricketPitch` (roller-out bump lists
  `List ℕ+`), `rollLeft`/`rollRight`, `swap`, pre-game embedding `toPGame`, shortness
  `isShort_toPGame`, computable misère outcomes matching `SetTheory.PGame.misereOutcome`,
  reducedness `SeqIsReduced`/`IsReduced`, and the introductory move trace.
- `Papers/arxiv_2411_17518/OneSideAndOddTails.lean`: one-sided outcomes (Lemma 1), odd-bump and
  odd-tail removal with empty-base counterexamples (Lemma 2 and amended Corollary), and the
  first-pitch theorem (Theorem 1).
- `Papers/arxiv_2411_17518/SecondPitch.lean`: minimal-odd indices/values `minOddPos`/`minOddVal`,
  basic strategy moves `leftBasicMove`/`rightBasicMove`, complete outcome classification of
  nonempty reduced positions (Theorem 2), and the Sections 1.1 & 4 challenge boards.
- `Papers/arxiv_2411_17518/DisjunctiveSum.lean`: blocking-game membership (`isBlocking_toPGame`),
  one-bump reductions in the blocking universe (Lemma 3), disjunctive sums of one-bump positions
  (Theorem 3), and introductory examples.
- `Papers/arxiv_2411_17518/Examples.lean`: hereditary closure (`G^{LL} ⊆ G^L`, `G^{RR} ⊆ G^R`),
  Section 1.1 blocking-universe examples, refutation of `2,1 ⊙ + ⊙ 1,2 ≢ 0` and reversed
  non-equivalence `1,2 ⊙ + ⊙ 2,1 ≢ 0`, and universal refutations of unguarded odd-tail removal.

## Main Results Correspondence

| Paper Result (`main.tex`) | Lean Declaration (`Papers.arxiv_2411_17518`) |
|---|---|
| §1 Rules, move trace (`L205–212`) | `CricketPitch`, `CricketPitch.toPGame`, `intro_move_trace_example` |
| §1 Hereditary closure (`L214–215`) | `CricketPitch.toPGame_moveLeft_moveLeft`, `CricketPitch.toPGame_moveRight_moveRight` |
| §1 Subtract-2 failure in misère (`L220`) | `intro_subtraction_failure_example` |
| §1.1 Blocking universe (`L233`) | `SetTheory.PGame.isMisereUniverse_blockingUniverse`, `CricketPitch.isBlocking_toPGame` |
| §1.1 Examples (`L238–241`) | `one_left_add_one_right_equiv_zero`, `even_left_equiv_zero`, `even_right_equiv_zero`, `one_one_not_equiv_zero`, `even_both_not_equiv_zero`, `one_one_double_not_equiv_zero`, `even_both_double_not_equiv_zero`, `two_one_left_add_one_two_right_equiv_zero` (disproof; see `## Formalization Notes`), `one_two_left_add_two_one_right_not_equiv_zero` |
| Lemma 1 (`lem:one-side`, `L256–259`) | `outcome_left_only_eq_N_iff`, `outcome_left_only_eq_R_of_all_odd`, `outcome_right_only_eq_N_iff`, `outcome_right_only_eq_L_of_all_odd` |
| Lemma 2 (`lem:removeodd`, `L275–277`) | `outcome_append_odd_right`, `outcome_append_odd_left` |
| Corollary (`Odd tails are removable`, `L281–284`) | `outcome_append_all_odd_right`, `outcome_append_all_odd_left` (repaired with `β ≠ []`; disproofs `not_forall_odd_tail_removable`, `not_forall_odd_tail_removable_nonempty_left`, see `## Formalization Notes`) |
| Theorem 1 (`thm:1st pitch`, `L294–301`) | `first_pitch_RL`, `first_pitch_RN`, `first_pitch_NL`, `exists_reduced_of_NN` |
| §2.1 `m(γ)`, `M(γ)` & examples (`L324–330`) | `IsMinOddIndex`, `minOddPos`, `minOddVal`, `minOdd_example_one`, `minOdd_example_two` |
| §2.1 Basic strategy & Claim (`L346–354, 383`) | `CricketPitch.leftBasicMove`, `CricketPitch.rightBasicMove`, `leftBasicMove_winsRightFirst_eq_false`, `exists_even_lt_of_minOddVal_eq_top` |
| Theorem 2 (`thm:2nd pitch`, `L332–340`) | `second_pitch`, `second_pitch_L`, `second_pitch_R`, `second_pitch_N`, `second_pitch_P`, `second_pitch_iff` |
| Lemma 3 (`lem:reductions`, `L411–418`) | `even_leftBump_misereEquiv_zero`, `even_rightBump_misereEquiv_zero`, `odd_leftBump_misereEquiv_one`, `odd_rightBump_misereEquiv_one`, `one_rightBump_add_one_leftBump_misereEquiv_zero` |
| Theorem 3 (`thm:disj sum`, `L468–475`) | `disjunctive_sum_one_bump_outcome`, `disjunctive_sum_one_bump_outcome_iff` (with `ℓ = r`, see `## Formalization Notes`) |
| §1.1 & §4 Challenge boards (`L247, 484–485`) | `challenge_example_one`, `challenge_example_two_sec4`, `challenge_example_two_sec1` (see `## Formalization Notes`) |
