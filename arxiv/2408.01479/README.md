# On the Two Problems in Ramsey Achievement Games (`arXiv:2408.01479`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled results (lines 1–697 of `main.tex`, stopping at `\end{document}`) of Zhong Huang, Yusuke Kobayashi, Yaping Mao, Bo Ning, and Xiumin Wang, *"On the two problems in Ramsey achievement games"*.

## Scope

- **Source scope**: Covers every compiled definition, observation, conjecture, problem, claim, property, theorem, and corollary up to `\end{document}` in `main.tex` (`2024-08-02` arXiv staging). Uncompiled draft sections appearing after `\end{document}` are excluded.
- **Discrepancy handling**: The reversed logarithmic threshold inequality in the second sentence of Theorem `\label{th-Alon}` is documented with compiling counterexamples and proved in its corrected direction; see `## Formalization Notes`.

## Formalization Notes

Notes on statement discrepancies and minor proof omissions observed while formalizing the compiled text of `main.tex` (up to `\end{document}` at line 697; `2024-08-02` arXiv staging).

### Note

### 1. Reversed inequality in Theorem `\label{th-Alon}` (`main.tex` lines 452–453)

- **Source statement**: After proving that Balancer wins on an even-cardinality hypergraph $H = (V, E)$ ($E = \{e_1, \ldots, e_m\}$) when $\sum_{i=1}^m e^{-b_i^2 / (2 |e_i|)} \le 1/2$, the second sentence of Theorem `\label{th-Alon}` writes:
  > In particular, Balancer has a winning strategy if $b_j \le \sqrt{2\ln(2m)|e_j|}$ for $j = 1, \ldots, m$.
- **Note**: Forcing $e^{-b_j^2 / (2 |e_j|)} \le 1/(2m)$ requires the opposite inequality $b_j \ge \sqrt{2 \ln(2m) |e_j|}$ (`\sqrt{2 \ln(2m) |e_j|} ≤ b_j`). Small tolerances $b_j \le \sqrt{2 \ln(2m) |e_j|}$ permit Unbalancer to create larger discrepancies (for instance $b_j = 0$ would otherwise always allow Balancer to keep every discrepancy equal to $0$).
- **Formalization repair & counterexamples**:
  - Corrected theorem: `Papers.arxiv_2408_01479.th_alon_sqrt` and `Papers.arxiv_2408_01479.th_alon_hypergraph_sqrt` in `Papers/arxiv_2408_01479/StarTightBounds.lean` (via `Combinatorics.balancerWins_of_sqrt_two_mul_log_le` in `PaperLib/Combinatorics/PositionalGame/DiscrepancyGame.lean`) prove the theorem under the corrected lower bound $\sqrt{2 \ln(2m) |e_j|} \le b_j$.
  - Compiling counterexamples to the printed reversed inequality: `Papers.arxiv_2408_01479.th_alon_reversed_sqrt_counterexample` and `Papers.arxiv_2408_01479.th_alon_hypergraph_reversed_sqrt_counterexample` in `Papers/arxiv_2408_01479/StarTightBounds.lean` (wrapping `Combinatorics.not_balancerWins_reversed_sqrt_fin_four`) exhibit $V = \{0, 1, 2, 3\}$ ($|V| = 4$ even), hyperedges $e_0 = \{0, 1\}$, $e_1 = \{0, 2\}$, and $b_0 = b_1 = 1 \le \sqrt{4 \ln 4}$, where Unbalancer forces discrepancy $\pm 2$ on at least one edge.

### Proof Notes & Minor Source Typos

- **Claim `\label{clm:star05}` algebra display (`main.tex` lines 423–426)**: The displayed calculation prints `+ 1` in place of `+ p` on line 423 and writes `(2p + q - 4p^2)\epsilon` (followed by `(3p - 4p^2)\epsilon`) instead of `(2q - 2p^2)\epsilon` (expanding line 424's product over the common denominator `2p(q + 2p) + 2p\epsilon`; subtracting the denominator's `2p\epsilon` term then yields `(2q - 2p^2 - 2p)\epsilon - 2p\epsilon^2 \le 0`). Under the standing hypothesis $1 \le q \le p$, this bound holds cleanly and yields $d_B(v) < n$ (`Papers.arxiv_2408_01479.blue_degree_lt_of_bound`).
- **Theorem `\label{th-Star-bounds}` parity reduction (`main.tex` lines 468–478)**: In the even-$\binom{N}{2}$ branch of the proof, after Alice claims $e$, the source drops two edges $\{e, f\}$ and applies Theorem `\label{th-Alon}` assuming Bob moves first on $K_N \setminus \{e, f\}$ (whereas after $\{e, f\}$ are both claimed, Alice is next to move). In `Papers.arxiv_2408_01479.star_not_biasedWeakGraphWins_of_le_bound`, we bypass the parity split by applying the one-sided discrepancy bound `Combinatorics.balancerLowerWins_of_sum_exp_le_one` directly on $E(K_N) \setminus \{e_1\}$, where Bob moves first regardless of the parity of $\binom{N}{2}$.
- **Theorem `\label{thm:pn-1}`, $n = 5$ move notation (`main.tex` line 507)**: The source writes $\{f_2^2, f_2^3\}$ in the second branch of $n = 5$; the actual unavailable edges from $\{v_1v_3, v_1v_4, v_2v_3, v_2v_4\}$ are Bob's prior moves $\{f_2, f_3\}$, leaving at least two uncolored choices (`Papers.arxiv_2408_01479.biasedStrongGraphWins_five_pathGraph_five`).
- **Theorem `\label{thm:pn-1}`, $K_5$ endgame (`main.tex` lines 565–566 and 590)**: Lines 565–566 list five canonical edges for $f_{n-4}$ by symmetry, omitting $f_{n-4} = t_1 t_2$, $f_{n-4} = t_1 t_5$ (when $a_{n-4}^1 = 0$), and edges meeting interior vertices of $P_{n-3}$, all of which are handled by the $f_{n-4} = t_2 t_5$ branch since none of the seven edges $\{t_1 t_3, t_1 t_4, t_2 t_3, t_2 t_4, t_3 t_4, t_3 t_5, t_4 t_5\}$ is blocked; line 590 (`f_{n-4} = t_3 t_4`, `f_{n-3} = t_1 t_3`) also lists $t_1 t_3$ among candidates for $e_{n-1}$, whereas the remaining uncolored candidates $\{t_1 t_4, t_2 t_3, t_2 t_4\} \setminus \{f_{n-2}\}$ suffice (`Papers.arxiv_2408_01479.path_k5_endgame_wins`).

## Source & Attribution

- **Title**: *On the two problems in Ramsey achievement games*
- **Author(s)**: Zhong Huang, Yusuke Kobayashi, Yaping Mao, Bo Ning, Xiumin Wang
- **Copyright**: Copyright © 2024 Zhong Huang, Yusuke Kobayashi, Yaping Mao, Bo Ning, Xiumin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01479 (`arXiv:2408.01479v1`, 2024-08-02 staging); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

Shared game-theoretic foundations live in `PaperLib/Combinatorics/PositionalGame/`:

- `PaperLib.Combinatorics.PositionalGame.BiasedAchievement`: inductive `(p, q)`-biased strong and weak positional games (`BiasedStrongWins`, `BiasedWeakWins`), `(1, 1)` bridges to `MoverWins` and `MakerWins`, strategy invariants, graph achievement numbers (`biasedAchievementNum`, `biasedWeakAchievementNum`, `achievementNum`, `weakAchievementNum`), isomorphism invariance, `HararyTreeConjecture`, and `IsHararyEqualAchievementGraph`.
- `PaperLib.Combinatorics.PositionalGame.DiscrepancyGame`: positional discrepancy games (`BalancerWins`, `BalancerLowerWins`), invariant principles, Maker–Breaker obstruction bridges, and elementary hyperbolic-cosine potential proofs of AKSS05 (`balancerWins_of_sum_exp_le_half`, `balancerWins_of_sqrt_two_mul_log_le`, `balancerLowerWins_of_sum_exp_le_one`).

Paper-specific formalizations live under `Papers.arxiv_2408_01479`:

- `Papers/arxiv_2408_01479.lean`: public root re-export of all paper modules.
- `Papers/arxiv_2408_01479/Basic.lean`: Observation `\label{obs}`, Conjecture `\label{conj-1}`, Problem `\label{prob1}`, edge board `completeEdgeBoard`, monochromatic vertex degrees `colorDegree`, handshaking, and star/path embedding characterizations.
- `Papers/arxiv_2408_01479/TreeBounds.lean`: DFS-ordered tree prefix extension, Theorem `\label{th-trees}`, and Corollary `\label{cor3-1}`.
- `Papers/arxiv_2408_01479/StarLowerBound.lean`: Claims `\label{claim1}`, `\label{clm:star02}`–`\label{clm:star05}`, and Theorem `\label{th-Lower}`.
- `Papers/arxiv_2408_01479/StarTightBounds.lean`: Theorem `\label{th-Alon}` specializations, counterexamples to the reversed logarithmic inequality, and Theorem `\label{th-Star-bounds}`.
- `Papers/arxiv_2408_01479/PathSmall.lean`: exact values `a(P_3) = 3`, `a(P_4) = 5`, `a(P_5) = 5`, 4-vertex tree classification (`P_4` vs `K_{1, 3}`), and `a(K_{1, 3}) = 5`.
- `Papers/arxiv_2408_01479/PathExact.lean`: inductive `P_{p+1}` strategy, `K_5` endgame, Theorem `\label{thm:pn-1}`, Corollary `\label{cor-path}`, and Corollary `\label{cor3}`.

## Result Correspondence

| Source item | `main.tex` | Lean declaration(s) in `Papers.arxiv_2408_01479` / `Combinatorics` |
|:--- |:--- |:--- |
| Conjecture `\label{conj-1}` | L148–152 | `hararyTreeConjecture` (`Combinatorics.HararyTreeConjecture`) |
| Observation `\label{obs}` | L157–159 | `obs_weak_le_strong`, `obs_biased_weak_le_strong` |
| Problem `\label{prob1}` | L162–164 | `isHararyEqualAchievementGraph` (`Combinatorics.IsHararyEqualAchievementGraph`) |
| Definitions 1 & 2 | L169–176 | `Combinatorics.BiasedStrongGraphWins`, `Combinatorics.biasedAchievementNum` |
| Theorem `\label{th-trees}` | L207–213 | `tree_biasedAchievementNum_bounds`, `tree_biasedStrongGraphWins` |
| Claim `\label{clm:tree}` | L226–229 | `tree_step_claim`, `tree_multi_step_claim` |
| Corollary `\label{cor3-1}` | L254–258 | `tree_achievementNum_bounds`, `tree_achievementNum_bounds_of_hasNoIsolatedVertices` |
| Theorem `\label{th-Lower}` | L264–270 | `star_biasedAchievementNum_lower`, `star_not_biasedWeakGraphWins_of_le` |
| Claim `\label{claim1}` | L276–279 | `exists_alpha_gt_one` |
| Claims `\label{clm:star02}`–`\label{clm:star05}` | L326–408 | `potential_sum_strict_decrease`, `starLowerInvariant_potential_le`, `starLowerInvariant_degree_diff_le_after_alice`, `blue_degree_lt_of_bound` |
| Theorem `\label{th-Alon}` | L447–454 | `th_alon`, `th_alon_sqrt` (corrected `≥`), `th_alon_hypergraph`, `th_alon_reversed_sqrt_counterexample` |
| Theorem `\label{th-Star-bounds}` | L461–466 | `star_tight_bounds`, `star_tight_bounds_weak_and_strong` |
| Theorem `\label{thm:pn-1}` | L489–499 | `path_achievementNum_exact`, `achievementNum_pathGraph_three`, `achievementNum_pathGraph_four`, `achievementNum_pathGraph_five` |
| Property `\label{p1}` | L520–522 | `IsPathPrefixState`, `isPathPrefixState_one`, `path_prefix_step`, `path_prefix_reachable`, `path_k5_endgame_wins` |
| Corollary `\label{cor-path}` | L595–598 | `hararyTreeMinConjecture_proved`, `hararyTreeMinConjecture_forall_type` |
| Corollary `\label{cor3}` | L607–609 | `path_equal_achievement`, `path_equal_achievement_of_ge_three` |
