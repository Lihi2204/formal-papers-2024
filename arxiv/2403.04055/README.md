# Bounds for Rainbow-uncommon Graphs (`arXiv:2403.04055`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bounds for Rainbow-uncommon Graphs* by Blake Bates, Zhanar Berikkyzy,
Nick Chiem, Gabriel Elvin, Risa Fines, Maja Lie, Hanna Mikulás, Isaac Reiter, and Kevin Zhou
(`arXiv:2403.04055`, March 6, 2024).

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled LaTeX source
`rb_uncommon_graphs.tex` (`arXiv:2403.04055`, dated March 6, 2024)
together with the counterexamples and repairs formalized under standard Lean axioms.

### 1. Proof of Theorem 2 (`thm-exact`) for $t \in \{4, 5\}$ (`rb_uncommon_graphs.tex:451-452`)

- **Source statement**: Immediately following the proof of the main theorem of Section 2, lines
  451–452 state that Theorem 2 (`thm-exact`) follows from Proposition 1 (`prop-K3`) and by
  substituting $(t, r) = (4, 6)$ and $(t, r) = (5, 10)$ into Equation (`ineq_semifinal`) (line 441)
  and checking that both cases satisfy the inequality.
- **Note**: Equation (`ineq_semifinal`) is strictly negative at both $(t, r) = (4, 6)$ and
  $(t, r) = (5, 10)$, and in fact for all $10 \le r \le 21$ when $t = 5$:
  - At $t = 4, r = 6$, the left-hand side of (`ineq_semifinal`) evaluates to $-178{,}668 < 0$
    (`Papers.arxiv_2403_04055.semifinalPoly_four_six_neg`). For $t = 4$, the exact positivity
    threshold of (`ineq_semifinal`) is $r \ge 7$
    (`Papers.arxiv_2403_04055.semifinalPoly_four_pos_of_ge_seven`).
  - For $t = 5$, the left-hand side of (`ineq_semifinal`) is strictly negative for every integer
    $10 \le r \le 21$, evaluating to $-870{,}755{,}924{,}400 < 0$ at $r = 10$
    (`Papers.arxiv_2403_04055.semifinalPoly_five_neg_of_le_twentyOne`). For $t = 5$, the exact
    positivity threshold of (`ineq_semifinal`) is $r \ge 22$
    (`Papers.arxiv_2403_04055.semifinalPoly_five_pos_of_ge_twentyTwo`).
  - Furthermore, at $(t, r) = (5, 10)$ the failure is not merely an artifact of the lower-bound
    estimation in Lemma 3 (`num_Kts`): the explicit parallel $10$-coloring of $K_{10}$ constructed
    in Section 2 has **zero** rainbow copies of $K_5$ by a parity obstruction
    (`Papers.arxiv_2403_04055.rainbowCopyCount_completeFive_parallelTen_eq_zero`), so its exact
    rainbow copy count cannot satisfy the blow-up criterion (`eq-y-criterion`) either.
- **Formalization**: The statement of Theorem 2 (`thm-exact`) itself holds unconditionally for all
  $t \in \{3, 4, 5\}$ and $r \ge \binom{t}{2}$ (`Papers.arxiv_2403_04055.theorem_exact`). The
  remaining finite cases outside the positivity region of (`ineq_semifinal`) are proved using the
  same iterated blow-up criterion (`eq-y-criterion`) applied to injective edge-colorings of smaller
  base cliques (`Papers.arxiv_2403_04055.isRainbowUncommon_completeGraph_of_injective_bound`):
  - $t = 4, r = 6$: injective coloring of $K_4$ (already covered by Theorem 1,
    `Papers.arxiv_2403_04055.theorem_erdosHajnal_deSilva`);
  - $t = 5, 10 \le r \le 17$: injective coloring of $K_5$ (using $10 \le r$ colors);
  - $t = 5, 18 \le r \le 21$: injective coloring of $K_6$ (using $\binom{6}{2} = 15 \le r$ colors).

## Source & Attribution

- **Title**: *Bounds for Rainbow-uncommon Graphs*
- **Author(s)**: Blake Bates, Zhanar Berikkyzy, Nick Chiem, Gabriel Elvin, Risa Fines, Maja Lie, Hanna Mikulás, Isaac Reiter, Kevin Zhou
- **Copyright**: Copyright © 2024 Blake Bates, Zhanar Berikkyzy, Nick Chiem, Gabriel Elvin, Risa Fines, Maja Lie, Hanna Mikulás, Isaac Reiter, Kevin Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04055v1 (`arXiv:2403.04055v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every compiled definition, construction, lemma, proposition, theorem, and conjecture in
`rb_uncommon_graphs.tex` is formalized in
`namespace Papers.arxiv_2403_04055` using Mathlib's `SimpleGraph`, `SimpleGraph.Subgraph`,
`SimpleGraph.Copy`, `SimpleGraph.copyCount`, `SimpleGraph.TopEdgeLabeling`, `SimpleGraph.IsAcyclic`,
`Polynomial`, and `Filter`/`Asymptotics` APIs. All proofs are verified under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external theorem axioms.

During formalization, a proof discrepancy was identified in the derivation of Theorem 2
(`thm-exact`) for $t \in \{4, 5\}$ at `rb_uncommon_graphs.tex:451-452`. Both the counterexamples
and a complete proof of Theorem 2 via injective base-clique colorings are formalized; see
[Formalization Notes](#formalization-notes) for details.

## Module Map

- `Papers/arxiv-2403.04055.lean`: Top-level export module re-exporting all submodules below.
- `Papers/arxiv-2403.04055/Defs.lean`: Rainbow subgraphs, rainbow/non-rainbow copy counts,
  surjectivity equivalence for $M_{\mathrm{rb}}(H; n, r)$, exact complete-graph copy counts,
  eventual monotonicity and limit existence of $m_{\mathrm{rb}}(H; r)$, uniformly random
  expectation lower bound, rainbow-common/uncommon definitions, and Conjecture 1.
- `Papers/arxiv-2403.04055/Blowup.lean`: Iterated blow-up construction, Lemma 1 (`lem-main`),
  asymptotic random rainbow copy count (`eq-random`), blow-up uncommonness criterion
  (`eq-y-criterion`), injective base-clique blow-up criterion, and Theorem 1 (`thm-old`).
- `Papers/arxiv-2403.04055/ParallelColoring.lean`: Parallel $r$-colorings, explicit odd/even
  construction on $E(K_r)$, rainbow triangle count, Lemma 2 (`num_K4s`), Lemma 3 (`num_Kts`),
  rainbow $K_t$ lower bound, and the parity proof that the parallel $10$-coloring of $K_{10}$ has
  zero rainbow $K_5$ copies.
- `Papers/arxiv-2403.04055/MainTheorems.lean`: Proposition 1 (`prop-K3`), polynomial equivalence
  and leading-coefficient calculation (`ineq_complicated`–`ineq_final`), Section 2 main theorem
  (Theorem 4), Theorem 3 (`thm-weak`), exact positivity thresholds and counterexamples for
  $t = 4, 5$, and Theorem 2 (`thm-exact`).

## Paper-to-Lean Correspondence

| Source Reference (`rb_uncommon_graphs.tex`) | Lean Declaration (`Papers.arxiv_2403_04055`) | Module |
|---|---|---|
| Rainbow subgraph (lines 92–95) | `IsRainbow` | `Defs.lean` |
| $M_{\mathrm{rb}}(H; n, r)$, $m_{\mathrm{rb}}(H; n, r)$, $m_{\mathrm{rb}}(H; r)$ (lines 103–115) | `maxRainbowCopies`, `rainbowMultiplicityFrac`, `rainbowMultiplicityConst`, `tendsto_rainbowMultiplicityFrac` | `Defs.lean` |
| $r$-rainbow-common / uncommon (`eq-common`, lines 125–129) | `IsRainbowCommon`, `IsRainbowUncommon` | `Defs.lean` |
| Theorem 1 (`thm-old`, lines 133–135) | `theorem_erdosHajnal_deSilva` | `Blowup.lean` |
| Theorem 2 (`thm-exact`, lines 140–143) | `theorem_exact` | `MainTheorems.lean` |
| Theorem 3 (`thm-weak`, lines 146–149) | `theorem_weak` | `MainTheorems.lean` |
| Random rainbow count (`eq-random`, lines 161–164) | `expected_rainbow_copies_asymptotic` | `Blowup.lean` |
| Iterated blow-up (Section 2, lines 168–252) | `iteratedBlowup`, `iteratedBlowup_surjective` | `Blowup.lean` |
| Lemma 1 (`lem-main`, `eq-blowup`, `eq-solved-recurrence`, lines 259–270) | `blowup_rainbowCopyCount_recurrence`, `blowup_rainbowCopyCount_closed_form`, `blowup_rainbowCopyCount_asymptotic` | `Blowup.lean` |
| Blow-up criterion (`eq-y-criterion`, lines 321–325) | `isRainbowUncommon_of_blowup_criterion` | `Blowup.lean` |
| Proposition 1 (`prop-K3`, lines 333–335) | `prop_K3` | `MainTheorems.lean` |
| Parallel $r$-coloring (lines 342–394) | `IsParallelColoring`, `parallelColoring`, `parallelColoring_isParallelColoring` | `ParallelColoring.lean` |
| Lemma 2 (`num_K4s`, lines 404–405) | `lemma_num_K4s` | `ParallelColoring.lean` |
| Lemma 3 (`num_Kts`, lines 412–413) | `lemma_num_Kts` | `ParallelColoring.lean` |
| Theorem 4 (Section 2 main theorem, lines 421–423) | `theorem_main` | `MainTheorems.lean` |
| Polynomial reduction & leading coefficient (`ineq_complicated`–`ineq_final`, lines 429–448) | `semifinalPoly`, `ineq_complicated_iff_semifinalPoly_pos`, `semifinalPoly_coeff_gt_eq_zero`, `semifinalPoly_coeff_eq`, `exists_semifinalPoly_pos` | `MainTheorems.lean` |
| Formalization notes counterexamples & thresholds (lines 451–452; see `## Formalization Notes`) | `semifinalPoly_four_six_neg`, `semifinalPoly_four_pos_of_ge_seven`, `semifinalPoly_five_neg_of_le_twentyOne`, `semifinalPoly_five_pos_of_ge_twentyTwo`, `rainbowCopyCount_completeFive_parallelTen_eq_zero` | `MainTheorems.lean`, `ParallelColoring.lean` |
| Conjecture 1 (lines 465–469) | `IsRainbowCommonAll`, `rainbowCommonForestConjecture` | `Defs.lean` |
