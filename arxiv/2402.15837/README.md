# An $O(n \log n)$-Time Approximation Scheme for Geometric Many-to-Many Matching (`arXiv:2402.15837`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sayan Bandyapadhyay and Jie Xue, *"An $O(n \log n)$-Time Approximation Scheme for Geometric Many-to-Many Matching"* (`arXiv:2402.15837`).

All 17 compiled claims in `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) across all fixed dimensions $d \in \mathbb{N}$ and all $L_p$-norms ($1 \le p \le \infty$, including all real $p \ge 1$ and the Euclidean norm $p = 2$). Both external algorithmic ingredients cited by the paper—Chan–Har-Peled–Jones locality-sensitive orderings and fixed-dimension bounded integer linear programming—are also proved unconditionally under standard Lean axioms. For Observation 16 (`main.tex:673, 676-679`), the formalization includes a compiling counterexample to the literal rounded objective and proves the repaired rounded objective used to establish Lemma 12 and Theorem 1 (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *An $O(n \log n)$-Time Approximation Scheme for Geometric Many-to-Many Matching*
- **Author(s)**: Sayan Bandyapadhyay, Jie Xue
- **Copyright**: Copyright © 2024 Sayan Bandyapadhyay, Jie Xue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15837 (`arXiv:2402.15837v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live under `namespace Papers.arxiv_2402_15837` and are re-exported by `Papers.arxiv_2402_15837`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| **Theorem 1** (`thm-main`, L188) | `Papers.arxiv_2402_15837.geometric_many_to_many_matching_ptas`, `Papers.arxiv_2402_15837.geometric_many_to_many_matching_ptas_real_lp`, `Papers.arxiv_2402_15837.geometric_many_to_many_matching_ptas_euclidean`, `Papers.arxiv_2402_15837.geometric_many_to_many_matching_costIsBigO` | `MainTheorem.lean` |
| **Lemma 2** (`lem-anfn`, L222) | `Papers.arxiv_2402_15837.approxNearestForeignAlgo_spec` | `ApproxNearestForeign.lean` |
| **Lemma 3** (`lem-penalized`, L282) | `Papers.arxiv_2402_15837.completeToCover_exact_spec`, `Papers.arxiv_2402_15837.penOpt_eq_origOpt_exact` | `Defs.lean` |
| **Fact 4** (`fact-edgelen`, L312) | `Papers.arxiv_2402_15837.edgeLen_le_add_pen_of_isOptimalPen` | `Defs.lean` |
| **Lemma 5** (`lem-first`, L339) | `Papers.arxiv_2402_15837.firstReductionAlgo_spec` | `FirstReduction.lean` |
| **Observation 6** (`obs-unba`, L354) | `Papers.arxiv_2402_15837.pen_add_le_of_unbalanced` | `FirstReduction.lean` |
| **Observation 7** (`obs-largeIe`, L370) | `Papers.arxiv_2402_15837.card_sameCellShifts_ge` | `FirstReduction.lean` |
| **Observation 8** (`obs-onegoodidx`, L384) | `Papers.arxiv_2402_15837.exists_good_firstGridShift` | `FirstReduction.lean` |
| **Lemma 9** (`lem-second`, L444) | `Papers.arxiv_2402_15837.secondReductionAlgo_spec` | `SecondReduction.lean` |
| **Observation 10** (`obs-manycomp`, L460) | `Papers.arxiv_2402_15837.card_compatibleTuples_ge` | `SecondReduction.lean` |
| **Observation 11** (`obs-onegoodtuple`, L476) | `Papers.arxiv_2402_15837.exists_good_secondGridShift` | `SecondReduction.lean` |
| **Lemma 12** (`lem-restricted`, L526) | `Papers.arxiv_2402_15837.subproblemAlgo_spec` | `Subproblem.lean` |
| **Observation 13** (`obs-samecl`, L542) | `Papers.arxiv_2402_15837.same_color_of_same_subprobCell`, `Papers.arxiv_2402_15837.cl_eq_cellColor` | `SubproblemGrid.lean` |
| **Observation 14** (`obs-sgnf`, L555) | `Papers.arxiv_2402_15837.isValidPair_of_edges`, `Papers.arxiv_2402_15837.reconstructFromValidPair_spec` | `SubproblemGrid.lean`, `PairReconstruct.lean` |
| **Observation 15** (`obs-sgnfcost`, L598) | `Papers.arxiv_2402_15837.pairCost_approx_penCost`, `Papers.arxiv_2402_15837.penCost_le_of_pairCost_le` | `SubproblemGrid.lean` |
| **Observation 16** (L676) | `Papers.arxiv_2402_15837.repairedRoundedCost_approx`, `Papers.arxiv_2402_15837.literalRoundedCost_counterexample` | `SubproblemGrid.lean` |
| **Lemma 17** (L724) | `Papers.arxiv_2402_15837.completeToCover_approx_spec` | `Defs.lean` |

Supporting unconditional results proved in the package:

- `Papers.arxiv_2402_15837.lso_betweenness` (`LSO.lean`): unconditional Chan–Har-Peled–Jones locality-sensitive ordering theorem for all $L_p$-norms ($1 \le p \le \infty$).
- `Papers.arxiv_2402_15837.solveBoundedILP_spec` (`FixedDimILP.lean`): unconditional exact constant-time solver for bounded fixed-dimension integer linear programs via LP relaxation (`CslibFrontier.Algorithms.Lean.Simplex.LinearProgram.simplex_slackDictionary_spec`) and Cook–Gerards–Schrijver–Tardos proximity.
- `Papers.arxiv_2402_15837.geometric_many_to_many_matching_witness` (`MainTheorem.lean`): unconditional non-degenerate 4-point, 3-color, 2D Euclidean witness inhabiting all standing hypotheses of Theorem 1 with strictly positive optimal cost.

## Module Structure

- `Papers/arxiv_2402_15837.lean`: root umbrella re-exporting all submodules.
- `Papers/arxiv_2402_15837/Defs.lean`: `LpPoint d p` (`PiLp p (fun _ : Fin d => ℝ)`), bichromatic edge covers, shifted grids, penalized subproblems, Fact 4, Lemma 3, and Lemma 17.
- `Papers/arxiv_2402_15837/SortedSubset.lean`: pre-sorted coordinate and penalty indices (`SortedSubset`), merge-sort preprocessing, linear-time bucket scatter, and monotone group scanning.
- `Papers/arxiv_2402_15837/LSO.lean`: locality-sensitive ordering construction and betweenness guarantee (`lso_betweenness`).
- `Papers/arxiv_2402_15837/ApproxNearestForeign.lean`: approximate nearest foreign neighbor search (Lemma 2).
- `Papers/arxiv_2402_15837/FixedDimILP.lean`: exact fixed-dimension bounded ILP solver (`solveBoundedILP`).
- `Papers/arxiv_2402_15837/LocalPartition.lean`: linear-time local bucket partitioning, recursive subproblem dispatch, cost evaluation, and best-candidate selection.
- `Papers/arxiv_2402_15837/CoordRefine.lean`: $O(d \cdot |R|)$ multi-coordinate bucket refinement.
- `Papers/arxiv_2402_15837/FirstReduction.lean`: first shifted-grid reduction (Lemma 5, Observations 6–8).
- `Papers/arxiv_2402_15837/SecondReduction.lean`: second shifted-grid reduction (Lemma 9, Observations 10–11).
- `Papers/arxiv_2402_15837/SubproblemGrid.lean`: subproblem grid geometry, signature pairs, Observations 13–16, and the Observation 16 counterexample and repair.
- `Papers/arxiv_2402_15837/PairReconstruct.lean`: $O_{d,\varepsilon}(|Q|)$ edge reconstruction from valid signature pairs (Observation 14 converse).
- `Papers/arxiv_2402_15837/Subproblem.lean`: rounded fixed-dimension ILP subproblem algorithm (Lemma 12).
- `Papers/arxiv_2402_15837/MainTheorem.lean`: Section 3.4 end-to-end PTAS (Theorem 1), `Cslib.CostIsBigO` bound, and non-degenerate 2D witness.

## Formalization Notes

- **Weighting of edge and penalty terms in the rounded objective (`main.tex:673`, Observation 16 at `main.tex:676-679`, `arXiv:2402.15837`)**: In `main.tex:595`, the signature pair cost is defined with a factor $\frac{1}{2}$ on the ordered pair sum $\sum_{(C,C') \in \mathcal{C} \times \mathcal{C}}$ to account for double-counting unordered pairs:
  $$\mathsf{cost}(f, g) = \frac{1}{2} \sum_{(C,C')} f(C, C')\,\mathsf{dist}(C, C') + \sum_C g(C)\,\phi(C).$$
  When forming the rounded integer objective $\mathsf{cost}'(f, g)$ at `main.tex:673`, the factor $\frac{1}{2}$ on the first sum is omitted, giving
  $$\mathsf{cost}'(f, g) = \sum_{(C,C')} f(C, C') \left\lfloor \frac{\lceil 11/\varepsilon \rceil\,\mathsf{dist}(C, C')}{w / r} \right\rfloor + \sum_C g(C) \left\lfloor \frac{\lceil 11/\varepsilon \rceil\,\phi(C)}{w / r} \right\rfloor.$$
  Under this literal formula, edge terms receive twice the weight of unmatched-point penalty terms, so a minimizer of the literal $\mathsf{cost}'$ need not achieve a $(1 + \varepsilon/11)$-approximation to $\mathsf{cost}$. The theorem `Papers.arxiv_2402_15837.literalRoundedCost_counterexample` establishes a concrete 1D Euclidean instance ($d = 1$, $p = 2$, $\varepsilon = 1$, $\delta = 0$, $S = \{-1, 0, \frac{3}{2}, \frac{5}{2}\}$, $Q = \{0, \frac{3}{2}\}$) satisfying all standing hypotheses of Section 3.3 where the unique minimizer $(f_0, g_0)$ of `literalRoundedCost` satisfies $\mathsf{cost}(f_0, g_0) = 2 > \frac{18}{11} = (1 + \frac{1}{11})\,\mathsf{cost}(f_1, g_1)$. Restoring the relative factor of $2$ between the ordered pair sum and the penalty sum—namely
  $$\mathsf{repairedRoundedCost}(f, g) = \sum_{(C,C')} f(C, C') \left\lfloor \frac{\lceil 11/\varepsilon \rceil\,\mathsf{dist}(C, C')}{w / r} \right\rfloor + 2 \sum_C g(C) \left\lfloor \frac{\lceil 11/\varepsilon \rceil\,\phi(C)}{w / r} \right\rfloor$$
  (equivalently, summing once over unordered pairs $C < C'$ with coefficient $1$ alongside $g(C)$ with coefficient $1$, as in the ILP constructed in `Subproblem.lean`)—recovers the exact $(1 + \varepsilon/11)$-approximation (`Papers.arxiv_2402_15837.repairedRoundedCost_approx`), completing Lemma 12 and Theorem 1 without modifying any other constant.

- **Algorithmic cost model and external subroutines**: Running times are formalized explicitly via the `Cslib.Algorithms.Lean.TimeM ℕ` cost monad (with asymptotic big-O complexity via `Cslib.CostIsBigO`), matching the paper's word-RAM / real-RAM model. Both cited external results (Chan–Har-Peled–Jones locality-sensitive ordering in `LSO.lean` and fixed-dimension bounded ILP in `FixedDimILP.lean`, building on `CslibFrontier.Algorithms.Lean.Simplex.LinearProgram.simplex_slackDictionary_spec`) are proved unconditionally under standard Lean axioms.
