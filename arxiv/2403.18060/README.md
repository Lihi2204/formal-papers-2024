# The Cordiality Game and the Game Cordiality Number (`arXiv:2403.18060v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Lemma 2.1(i): Value of $c_g^*(P_3)$

- **Source location**: Elliot Krop, Aryan Mittal, and Michael C. Wigal, *The Cordiality Game and the Game Cordiality Number*, `arXiv:2403.18060v1` (DOI: `10.1007/s00373-024-02798-1`), Section 2, Lemma 2.1(i) (`\label{base}`, p. 3).
- **Statement in source**: Lemma 2.1(i) states $c_g(P_3) = c'_g(P_3) = c_g^*(P_3) = 0$.
- **Note**: While $c_g(P_3) = 0$ and $c'_g(P_3) = 0$ hold, the equality $c_g^*(P_3) = 0$ does not hold under the paper's definition of $c_g^*(G)$ (Section 1, p. 2: Impish moves first and may pass once during play while unlabeled vertices remain, so that Admirable moves twice consecutively). On $P_3 = v_1 v_2 v_3$ ($|E(P_3)| = 2$), Impish can guarantee a final cut discrepancy of $2$ as follows:
  1. On turn 1, Impish claims the center vertex $v_2$.
  2. On turn 2, Admirable must claim one of the endpoints ($v_1$ or $v_3$).
  3. On turn 3, the remaining endpoint is still unlabeled, so Impish passes, forcing Admirable to claim the other endpoint on turn 4.
  Thus Admirable ends with the set $\{v_1, v_3\}$ (and Impish with $\{v_2\}$), which cuts both edges $v_1 v_2$ and $v_2 v_3$ ($\phi(\{v_1, v_3\}) = 2$), giving cut discrepancy $|2\phi(\{v_1, v_3\}) - |E(P_3)|| = |4 - 2| = 2$.
- **Formalization**:
  - Counterexample to $c_g^*(P_3) = 0$: `Papers.arxiv_2403_18060.not_gameCordialityPassNumber_pathGraph_three_eq_zero : gameCordialityPassNumber (pathGraph 3) ≠ 0` in [`Paths.lean`](Papers/arxiv_2403_18060/Paths.lean).
  - Sharp value: `Papers.arxiv_2403_18060.gameCordialityPassNumber_pathGraph_three : gameCordialityPassNumber (pathGraph 3) = 2` (alongside `gameCordialityNumber_pathGraph_three` and `gameCordialityImpishNumber_pathGraph_three`, both equal to `0`) in [`Paths.lean`](Papers/arxiv_2403_18060/Paths.lean).

## Source & Attribution

- **Title**: *The Cordiality Game and the Game Cordiality Number*
- **Author(s)**: Elliot Krop, Aryan Mittal, Michael C. Wigal
- **Copyright**: Copyright © 2024 Elliot Krop, Aryan Mittal, Michael C. Wigal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18060 (`arXiv:2403.18060v1`); DOI: https://doi.org/10.1007/s00373-024-02798-1; Graphs and Combinatorics (Rank #209)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Elliot Krop, Aryan Mittal, and Michael C. Wigal, *The Cordiality Game and the Game Cordiality Number* (`arXiv:2403.18060v1`, published in *Graphs and Combinatorics*, DOI `10.1007/s00373-024-02798-1`), verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All declarations in `Papers/arxiv_2403_18060/` are isolated inside `namespace Papers.arxiv_2403_18060`.

- **Formalized results**:
  - **Section 1 (Definitions & Maker–Breaker formulation)**: the game cordiality number $c_g(G)$, Impish-starts game cordiality number $c'_g(G)$, pass-once game cordiality number $c^*_g(G)$, exact Maker–Breaker characterizations via balanced bipartition families $\mathcal{F}_k$, relationship to Cahit's cordial labelings ($c_g(G) \le 1 \implies G$ cordial), $c'_g(G) \le c^*_g(G)$, parity of $c_g(G)$, isomorphism invariance, and subgraph deletion bounds.
  - **Section 2 (Paths)**: exact values of $c_g(P_n)$, $c'_g(P_n)$, and $c^*_g(P_n)$ for $0 \le n \le 6$ (Lemma 2.1, including the exact value $c^*_g(P_3) = 2$ and counterexample to the $c^*_g(P_3) = 0$ clause recorded in `## Formalization Notes`), the 6-vertex inductive step, and the upper bound of **Theorem 2.2** ($c_g(P_n) \le (n-3)/3, (n-1)/3, (n+1)/3$ according to $n \bmod 3$).
  - **Section 3 (Trees)**: all seven even-order branch reductions (Cases 1–7), path characterization of trees of maximum degree at most $2$, **Theorem 3.1** ($c_g(T) \le |V(T)| / 2$ for every finite tree $T$), and the formal statement of **Conjecture 3.2** ($c_g(T) \le c_g(P_n)$).
  - **Section 4 (The Balance Game)**: the game balance number $b_g(G)$, its Maker–Breaker characterization, the inequality $b_g(G) \le c_g(G)$, **Theorem 4.1** ($b_g(P_n) \ge 0$ for all $n \ge 2$), and the formal statement of **Open Question 4.2** ($b_g(G) \ge 0$ for all graphs $G$).
- **Scope note**: Open Question 4.3 (whether the Maker–Breaker decision problems associated with the cordiality and balance games are PSPACE-complete) is a computational-complexity question and is not formalized.

## Module Structure

| Source Section | Lean Module | Key Declarations (`Papers.arxiv_2403_18060.*`) |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2403_18060.lean`](Papers/arxiv_2403_18060/) | Re-exports `Defs`, `Paths`, `TreeCases`, and `Trees` |
| Sections 1 & 4 (Definitions) | [`Defs.lean`](Papers/arxiv_2403_18060/Defs.lean) | `gameCordialityNumber`, `gameCordialityImpishNumber`, `gameCordialityPassNumber`, `gameBalanceNumber`, `cordialityWinningFamily`, `balanceWinningFamily`, `gameCordialityNumber_le_iff_makerWins`, `gameBalanceNumber_le_iff_makerWins`, `isCordial_of_gameCordialityNumber_le_one`, `gameCordialityImpishNumber_le_gameCordialityPassNumber`, `gameBalanceNumber_le_gameCordialityNumber`, `gameCordialityNumber_le_induce_sdiff_add` |
| Sections 2 & 4 (Paths & Balance) | [`Paths.lean`](Papers/arxiv_2403_18060/Paths.lean) | `gameCordialityNumber_pathGraph_zero`..`six`, `gameCordialityPassNumber_pathGraph_three`, `not_gameCordialityPassNumber_pathGraph_three_eq_zero`, `gameCordialityNumber_pathGraph_step`, `gameCordialityNumber_pathGraph_le` (Theorem 2.2), `gameBalanceNumber_pathGraph_nonneg_all` (Theorem 4.1), `GameBalanceNonnegQuestion` (Open Question 4.2) |
| Section 3 (Cases 1–7) | [`TreeCases.lean`](Papers/arxiv_2403_18060/TreeCases.lean) | `IsBranchAt`, `gameCordialityNumber_le_of_branch_model`, `gameCordialityNumber_le_of_branch_case1`..`gameCordialityNumber_le_of_branch_case7` |
| Section 3 (Tree Bound) | [`Trees.lean`](Papers/arxiv_2403_18060/Trees.lean) | `exists_iso_pathGraph_of_degree_le_two`, `two_mul_gameCordialityNumber_le_of_isTree`, `gameCordialityNumber_le_half_of_isTree` (Theorem 3.1), `TreeGameCordialityLePathConjecture` (Conjecture 3.2) |
