# Formalization of `arXiv:2406.14587v2`: *A counterexample to conjecture "Catch 22"*

Lean 4 formalization of *A counterexample to conjecture "Catch 22"* by Bogdan Butyrin, Vladimir
Gurvich, Anton Lutsenko, Mariya Naumova, and Maxim Peskin (`arXiv:2406.14587v2`, `math.CO`,
submitted 2024-06-19, revised 2024-12-23).

## Source & Attribution

- **Title**: *A counterexample to conjecture "Catch 22"*
- **Author(s)**: Bogdan Butyrin, Vladimir Gurvich, Anton Lutsenko, Mariya Naumova, Maxim Peskin
- **Copyright**: Copyright © 2024 Bogdan Butyrin, Vladimir Gurvich, Anton Lutsenko, Mariya Naumova, Maxim Peskin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14587 (`arXiv:2406.14587v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope

All definitions, constructions, structural reductions, propositions, theorems, examples, and
refutations in `main.tex` (up to `\end{document}`) are formalized
and verified with zero `sorry` placeholders.

Gurvich's Catch-22 conjecture (`Catch22Conjecture`) is formally refuted across all universe levels
by `Papers.arxiv_2406_14587.not_catch22Conjecture_univ`.

## Formalization Notes

Two verified discrepancies in the compiled preprint (`arXiv:2406.14587v2`) are formally verified
and repaired under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Terminal outcome transposition in Figure 2 (`main.tex:879–1012`, `arXiv:2406.14587v2`)**:
   In Figure 1 (`main.tex:780–812`), the terminal vertices satisfy $v_2 \to a_1$ and
   $v_3 \to a_2$. Across all `192` cells of Figure 2 (`main.tex:879–1012`), the printed
   terminal labels $a_1$ and $a_2$ are transposed relative to Figure 1, while the printed
   improving-player superscripts match the unswapped normal form generated from Figure 1 under the
   preferences `main.tex:850–852`. Evaluating the literal unswapped table (`fig2LiteralForm`)
   disagrees with `mainEval` at `111` of `192` profiles, creates `22` spurious Nash equilibria under
   `mainPref`, and places an improving-player superscript on a player's strictly top-ranked outcome
   at `59` cells (e.g., `(0, 2, 3)` and `(1, 3, 0)`).
   - [`Catch22Counterexample.lean`](Papers/arxiv_2406_14587/Catch22Counterexample.lean) proves
     `Papers.arxiv_2406_14587.swapTerminals_fig2LiteralOutcome_eq_mainEval` (transposing
     $a_1 \leftrightarrow a_2$ recovers `mainEval` at all `192` profiles),
     `Papers.arxiv_2406_14587.fig2PrintedImproves_iff_mainGame_improves` (printed improving
     superscripts match `mainGame` under `mainPref` across all `192 × 3` pairs),
     `Papers.arxiv_2406_14587.fig2LiteralOutcome_discrepancy_counts` (the exact `111`, `22`, and
     `59` counts), and `Papers.arxiv_2406_14587.fig2LiteralForm_has_nash_and_impossible_superscripts`
     (witnessing `(0, 2, 3)` and `(1, 3, 0)` on `fig2LiteralForm`).

2. **Implication direction between $\mathrm{CNJ}(C'_{22})$ and $\mathrm{CNJ}(C_{22})$
   (`main.tex:353`, `arXiv:2406.14587v2`)**:
   Line 353 describes $\mathrm{CNJ}(C'_{22})$ as stronger than $\mathrm{CNJ}(C_{22})$, whereas
   Section 4 (`main.tex:766, 835`) describes $\mathrm{CNJ}(C'_{22})$ as weaker than
   $\mathrm{CNJ}(C_{22})$. Every finite DG game satisfying `Catch22Property` automatically
   satisfies `MergedCatch22Property` (`GameTheory.GraphicalGame.Catch22Property.mergedCatch22Property`,
   and globally `GameTheory.GraphicalGame.Catch22Conjecture.conjectureC22Merged`), whereas `mainGame`
   satisfies `MergedCatch22Property` while refuting `Catch22Property`.
   - [`PartialResults.lean`](Papers/arxiv_2406_14587/PartialResults.lean) proves
     `Papers.arxiv_2406_14587.not_forall_mergedCatch22Property_imp_catch22Property` (paired in
     `Papers.arxiv_2406_14587.catch22Property_mergedCatch22Property_strict`), refuting the
     converse on finite DG games.

3. **Minor LaTeX typographical notes (`arXiv:2406.14587v2`)**:
   - `main.tex:1061` writes $C_i \wedge C_+$ for $C_- \wedge C_+$ (written $C_- \wedge C_+$ at
     `main.tex:1068`).
   - `main.tex:859–998` subtable headers in Figure 2 use TikZ internal node names (`v_2` for `u_3`,
     `w_1` for `v_2`, `w_2` for `v_3`) rather than the circle vertex labels (`u_3, v_2, v_3`) of
     Figure 1.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** The five open conjectures
  discussed in the paper—$\mathrm{CNJ}(C_0)$, $\mathrm{CNJ}(C'_0)$, $\mathrm{CNJ}(C'_{22})$,
  unique-cyclic $\mathrm{CNJ}(C_{22})$, and play-once Nash-solvability—are defined as canonical
  universe-polymorphic `Prop` statements in
  [`RankConditions.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/GraphicalGame/RankConditions.lean)
  and passed as explicit hypotheses rather than kernel axioms.

## Module Architecture

### Paper Modules (`Papers/arxiv_2406_14587/`)

- [`Papers/arxiv_2406_14587.lean`](Papers/arxiv_2406_14587/): Root umbrella importing all seven
  paper modules.
- [`SinkContraction.lean`](Papers/arxiv_2406_14587/SinkContraction.lean): Subsection 3.2 Remark 1 — existence of a
  reachable sink SCC and terminal play, sink SCC contraction `contractSink`, outcome equivalence,
  `ConditionC0` / `IsPlayOnce` preservation, equilibrium lifting, and `playOnceMeasure` decrease.
- [`PreTerminalReduction.lean`](Papers/arxiv_2406_14587/PreTerminalReduction.lean): Subsection 3.2 graph reductions —
  reachability pruning `restrictReachable`, bad terminal arc deletion `deleteBadTerminalEdge`, and
  forced-move contraction `contractForcedMove`.
- [`PlayOnceProposition.lean`](Papers/arxiv_2406_14587/PlayOnceProposition.lean): Subsection 3.2 Proposition 1 —
  thin-quiver normalization (`toThinGame`), strong induction on `playOnceMeasure`, and
  shortest-terminal-walk strategy proving pure Nash equilibrium existence for play-once (and
  strictly play-once) `n`-person DG games satisfying `ConditionC0`, real-payoff specialization,
  and a three-player cyclic strictly play-once non-vacuity witness.
- [`MainExampleData.lean`](Papers/arxiv_2406_14587/MainExampleData.lean): Section 4 Figure 1 — nine-vertex three-player
  game `mainGame`, strategy equivalences (`12 × 4 × 4 = 192` profiles), SCC decomposition into
  transient `{s_1}`, terminals `a_1, a_2`, and cycles `c_1, c_2, c_3`, computable evaluation
  `mainEval`, and strict preferences `mainPref`.
- [`BipolarSAT.lean`](Papers/arxiv_2406_14587/BipolarSAT.lean): Section 5 — tournament 3-cycle equivalence (Thomason,
  1986), $\frac{1}{2} n k (k - 1)$ pairwise preference variables, negative 3-CNF $C_-$, positive
  deviation CNF $C_+$, and bipolar SAT characterization of non-Nash-solvability for strategic and
  DG games (`bipolarGameCNF`, `dgBipolarCNF`).
- [`Catch22Counterexample.lean`](Papers/arxiv_2406_14587/Catch22Counterexample.lean): Section 4 Main Example & Figure 2 —
  rank vector `![1, 2, 1]`, exhaustive NE-freeness (`mainGame_ne_free`, `mainGame_payoff_ne_free`),
  universe-polymorphic refutation of Catch-22 (`not_catch22Conjecture_univ`), Nash-solvability
  after merging `c_1, c_2, c_3` (`isNashSolvable_mainGame_mergedNormalForm`), bipolar SAT
  satisfiability witness, and formal verification of the Figure 2 `a_1 ↔ a_2` table transposition.
- [`PartialResults.lean`](Papers/arxiv_2406_14587/PartialResults.lean): Sections 1, 2, 3.1, and 3.2 Remark 1 & Example 1 —
  SCC partition & condensation acyclicity, explicit simple-prefix + simple-cycle lasso
  stabilization (`play_lasso_stabilizes`), multi-vertex sink outcomes and Remark 1 contraction
  witness (`remark1_sink_contraction_witness`), tie-breaking, perturbation openness, and arbitrary
  outcome merging (`graphicalGame_tieBreaking_and_perturbation`, `isNashSolvable_arbitrary_merge`),
  rank `0` characterization, conjecture implications, strict play-once equivalence
  (`playOnceNashSolvableConjecture_iff_strict`), and the `main.tex:353` implication-direction
  comparison, symmetric DG digraph condition (`IsSymmetricDG`) and 4-edge cycle-outcome
  counterexample (`symCycleGame`, `symCycleForm`, `symCycleGame_play_periodic`), Theorem 1
  two-player DG Nash-solvability (`theorem1_two_player_dg_nash_solvable`) vs. `n = 3` failure, and
  the two-equilibrium blackmail example (`blackmailGame`, `blackmailGame_ne_iff`,
  `deleteBadTerminalEdge_blackmailGame_unique_ne`, `blackmailGame_deleted_existsUnique_ne`).

### Supporting Library Modules (`PaperLib/Optimization/GameTheory/GraphicalGame/`)

- [`GameForm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/GraphicalGame/GameForm.lean):
  Preference Nash equilibria, payoff Nash-solvability, tie-breaking, and openness of NE-freeness.
- [`Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/GraphicalGame/Defs.lean):
  Quiver-based `GraphicalGame ι V`, plays, stabilization, SCC outcome classification, normal forms,
  and play-once conditions.
- [`RankConditions.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/GraphicalGame/RankConditions.lean):
  Cyclic outcome merging, `playerRank`, `ConditionC0` / `ConditionC22`, contiguous lifting, and
  canonical open conjectures.
- [`TightGameForm.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/GraphicalGame/TightGameForm.lean):
  Two-player tightness, zero-sum saddle-point solvability, and Gurvich's equivalence theorem.
- [`TwoPlayer.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/GameTheory/GraphicalGame/TwoPlayer.lean):
  Two-person positional determinacy, normal-form tightness, and Nash-solvability.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2406_14587
```
