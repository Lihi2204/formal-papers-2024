# Strategies in a Misère Two-Player Tree Search Game (`arXiv:2411.10502`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Andrews, *Strategies in a misère two-player tree search game* (`arXiv:2411.10502`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All numbered main theorems and propositions (Theorems 1.1–1.3 and Propositions 3.1–3.7) of Ben Andrews, *Strategies in a misère two-player tree search game* (`arXiv:2411.10502`), hold as stated. Below we record five localized calculation and indexing discrepancies encountered in `main.tex`, together with the corresponding Lean counterexamples and repairs in `Papers/arxiv_2411_10502/`.

### 1. Suboptimal `(4k_1 + 3, 4k_2 + 3)` Split Formula in Proof of Theorem 1.1 (`main.tex`, line 212)

- **Source text**: In the inductive step for $n = 4k + 3$ (Section 2, `main.tex`, line 212), when player 1 splits the path into components of sizes $4k_1 + 3$ and $4k_2 + 3$ with $k_1 + k_2 = k - 1$, the winning probability $\frac{2(k_1 + k_2) + 2}{4k + 3}$ is simplified to $\frac{2k - 2}{4k + 3}$.
- **Mathematical note**: Substituting $k_1 + k_2 = k - 1$ into $2(k_1 + k_2) + 2$ yields $2(k - 1) + 2 = 2k$, so the winning probability for this split is $\frac{2k}{4k + 3}$ rather than $\frac{2k - 2}{4k + 3}$. Because $\frac{2k}{4k + 3} < \frac{2k + 2}{4k + 3}$, this branch remains strictly suboptimal and Theorem 1.1 is unaffected.
- **Lean verification**: `Papers.arxiv_2411_10502.optimalMoveProb_pathGraph_seven_three` (`TwoPlayerPath.lean`) verifies on `pathGraph 7` ($k = 1$, guessing the middle vertex `⟨3, _⟩` to split into two paths of size $3$) that `optimalMoveProb (isTree_pathGraph 7) ⟨3, _⟩ = 2 / 7 ≠ (2 * 1 - 2) / (4 * 1 + 3)`.

### 2. Two-Sided Error Terms and Shifted Polynomial in Proof of Proposition 3.4 (`main.tex`, lines 350–391)

- **Source text**:
  1. For $(p_k)$ (`main.tex`, lines 350–366), the step increase $\frac{A_{k+1} - A_k}{k+1} - \frac{A_k - A_{k-1}}{k} = \frac{2 - 6a}{k(k+1)}$ is compared against the unscaled numerator error $b_{k-1}(k^2 + 7k + 6) + b_{k-2}(k^2 + 5k)$ at index $k$ only (omitting division by $k$ and the error from $p_{k+1}$ at index $k + 1$), and on lines 354–361 the shifted quadratic $(k + 2)^2 + 7(k + 2) + 6 = k^2 + 11k + 24$ is expanded as $k^2 + 9k + 14$, claiming the two-step multiplier $\frac{4((k+2)^2 + 7(k+2) + 6)(k^2 + 5k + 6)}{(k+3)(k^2 + 7k + 6)(k^2 + k)} < 1$ holds for $k \ge 6$ (it equals $\frac{8}{7} > 1$ at $k = 6$ and becomes $< 1$ for $k \ge 8$).
  2. For $(q_k)$ (`main.tex`, lines 373–391), the step increase $\frac{3 - 10a}{k(k+1)}$ is compared against the single-index error $\frac{2}{k^2} b_{k-2}(k^2 + 5k)$ rather than the two-sided sum $\frac{2}{k^2} b_{k-2}(k^2 + 5k) + \frac{2}{(k+1)^2} b_{k-1}((k+1)^2 + 5(k+1))$.
- **Lean verification and repair**: `Papers.arxiv_2411_10502.pError_step_ratio_at_six` (`RecurrenceMonotonicity.lean`) records the exact value $8 / 7$ at $k = 6$ for the true shifted quadratic, while `two_sub_six_mul_limitConst_gt`, `two_sided_q_error_lt`, `strictMonoOn_pathFirstSeq`, and `strictMonoOn_pathSecondSeq` (`RecurrenceMonotonicity.lean`) prove the full two-sided error bounds for $k \ge 22$ and establish Proposition 3.4 as stated for all $n \ge 9$.

### 3. Asymptotic Difference Constant, Value of $b_2$, and Base Cases $P(3), P(4)$ in Proof of Proposition 3.5 (`main.tex`, lines 416–424)

- **Source text**: In comparing $F(2) - F(1) = 1 - 2\left(\frac{s_{k-1}}{k} - \frac{s_{k-2}}{k-1}\right)$ (`main.tex`, line 416), the main term is expanded as $1 - 2(a(k+5) - 2 - a(k+4) - 2) = 1 - 2(a - 4) \approx 8.4$ (distributing the minus sign onto $a(k+4)$ but not onto $-2$), the factor of $2$ in front of the approximation error is omitted in $P(k)$, line 424 lists $b_2 = \frac{1}{120}$, and $P(3), P(4)$ are claimed to hold from $k = 3$ onwards.
- **Mathematical note**: Since $(a(k+5) - 2) - (a(k+4) - 2) = a$, the true main term is $1 - 2a \approx 0.40111$, the two-sided error bound on $2\left|\left(\frac{s_{k-1}}{k} - \frac{A_{k-1}}{k}\right) - \left(\frac{s_{k-2}}{k-1} - \frac{A_{k-2}}{k-1}\right)\right|$ is $2(b_{k-2}(k+5) + b_{k-3}(k+4))$, and from $a_2 = \frac{7}{24}, a_3 = \frac{11}{36}, a_4 = \frac{3}{10}$ one has $b_2 = \max\left\{\frac{1}{72}, \frac{1}{180}, \frac{1}{120}\right\} = \frac{1}{72} \ne \frac{1}{120}$. At $k = 3$ (even without the factor of $2$, $8b_1 + 7b_0 = \frac{31}{63} \approx 0.492 > 1 - 2a$) and $k = 4$, the asymptotic bound $1 - 2a > 2(b_{k-2}(k+5) + b_{k-3}(k+4))$ does not yet hold; it holds cleanly for all $k \ge 10$ (well before $k \ge 24$, where Proposition 3.5 invokes it).
- **Lean verification and repair**: `bSeq_two_eq_and_ne`, `one_sub_two_mul_limitConst_le_three`, `one_sub_two_mul_limitConst_le_four`, and `one_sub_two_mul_limitConst_lt_three_single` (`RecurrenceMonotonicity.lean`) verify $b_2 = \frac{1}{72}$ and the failure at $k = 3, 4$; `one_sub_two_mul_limitConst_gt` proves the amended inequality $2(b_{k-2}(k+5) + b_{k-3}(k+4)) < 1 - 2a$ for all $k \ge 10$, and `isOptimalExploitativeMove_pathGraph` (`ExploitativePath.lean`) proves Proposition 3.5 for every $n \ge 2$.

### 4. Outer Path Length After Cutting a Spider Leg in Section 5.1.1 (`main.tex`, line 575)

- **Source text**: In Section 5.1.1 (`main.tex`, line 575), when a player guesses the $c$-th vertex from the end of leg $i$ ($1 \le c \le \lambda_i$) of an $n$-vertex spider graph, the text states that with probability $\frac{c - 1}{n}$ the poisoned vertex lies further towards the end of the leg and "the game reduces to a path of length $c$." (Elsewhere in the paper, e.g., lines 114 and 577, a path with $m$ vertices is referred to as having length $m$.)
- **Mathematical note**: Deleting the $c$-th vertex from the end of leg $i$ partitions the $\lambda_i$ vertices of that leg into $\lambda_i - c$ vertices closer to the root, the $1$ deleted vertex, and $c - 1$ vertices strictly closer to the leaf. Thus the outer component has $c - 1$ vertices (`SimpleGraph.pathGraph (c - 1)`), matching the numerator $c - 1$ of the transition probability $\frac{c - 1}{n}$ (and vanishing when $c = 1$).
- **Lean verification and repair**: `spiderGraphInduceComplSomeIso` and `moveProbOf_spiderGraph_cutFromEnd` (`SpiderNimCoupling.lean`) prove the exact decomposition onto `spiderGraph (Function.update legs i (legs i - c)) ⊕g pathGraph (c - 1)`, and `spiderGraph_cut_erratum_counterexample` (`SpiderNimCoupling.lean`) verifies on the $3$-vertex spider with a single leg of length $2$ at $c = 2$ that the true two-player move value is $\frac{2}{3}$ (corresponding to outer component `pathGraph 1`), whereas substituting `pathGraph 2` yields $\frac{1}{2} \ne \frac{2}{3}$.

### 5. Floating-Point Drift in the Appendix Table for $a$ and $2a$ (`main.tex`, lines 714–742)

- **Source text**: The Appendix table (`main.tex`, lines 714–742) computes $a_n$ up to $n = 10^6$ in standard floating-point arithmetic and reports $a \approx 0.29944452190971205$ to 17 decimal places and $2a \approx 0.598889043819424$ (15 decimal places).
- **Mathematical note**: Exact rational evaluation at $k = 44$ together with Proposition 3.3 (`|a - a_{44}| \le b_{43} < 2.2 \times 10^{-29}`) shows
  $$0.299444521909711417123228 < a < 0.299444521909711417123229,$$
  so $a \approx 0.29944452190971142$ and $2a \approx 0.598889043819423$ (matching the 10-decimal value $0.5988890438$ stated in Theorem 1.2; the drift in digits 15–17 of the Appendix table arises from accumulated IEEE-754 rounding over $10^6$ steps).
- **Lean verification**: `limitConst_bounds`, `two_mul_limitConst_approx_ten`, `two_mul_limitConst_approx_fifteen`, `limitConst_lt_appendix`, and `not_two_mul_limitConst_approx_fifteen_appendix` (`RecurrenceConvergence.lean`).

## Source & Attribution

- **Title**: *Strategies in a misère two-player tree search game* (arXiv metadata title: *Strategies in a misère two-player tree searching game*)
- **Author(s)**: Ben Andrews
- **Copyright**: Copyright © 2025 Ben Andrews (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10502 (`arXiv:2411.10502v2`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and theorems in `arXiv:2411.10502` are formalized inside `namespace Papers.arxiv_2411_10502` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses:

- **Section 1 & Game Semantics (`TreeGameDefs`, `GameValueDefs`, `StrategyProfiles`, `SecretMineSampleSpace`)**: Finite trees (`SimpleGraph.IsTree`), uniform secret-mine distributions (`ProbabilityTheory.uniformPMF`), vertex-deletion branch components (`TauCeti.IsTree.neighborSetEquivConnectedComponentCompl`), two-player optimal values (`optimalWinProb`, `optimalMoveProb`), exploitative-vs-random values (`exploitativeFirstProb`, `exploitativeSecondProb`, `exploitativeMoveProb`), history-dependent randomized strategy profiles (`TreeStrategy`), Bellman optimality characterizations, and expectation identities over a uniformly chosen secret poisoned vertex.
- **Section 2 & Theorem 1.1 (`TwoPlayerPath`)**: Exact winning probabilities on `SimpleGraph.pathGraph n` in all residue classes modulo `4` (Eq. (1)–Eq. (3)), complete characterization of optimal first-player guesses in each residue class, and multi-turn strategy optimality.
- **Section 3.1, Theorem 1.2 & Propositions 3.1–3.6 (`RecurrenceSequences`, `RecurrenceConvergence`, `RecurrenceMonotonicity`, `ExploitativePath`)**:
  - Proposition 3.1 third-order weighted-sum recurrence $s_n = s_{n-1} + \frac{2}{n-2} s_{n-3} + 2$ (Eq. (4)) and Proposition 3.2 one-parameter quadratic family $a^* n^2 + (7a^* - 2)n + (6a^* - 2)$.
  - Proposition 3.3 contraction $b_{k-1} \le \frac{4}{k+1} b_{k-3}$, factorial/double-factorial bounds, Cauchy convergence of $(a_k)$ to `limitConst`, 24-decimal rational bracketing of `limitConst`, and 10- and 15-decimal certifications of $2a \approx 0.5988890438$.
  - Proposition 3.4 strict monotonicity of $(p_n)$ and $(q_n)$ on $[9, \infty)$, complete rank order of $(q_n)$, Proposition 3.5 / Theorem 1.2 optimality of guessing $2$ or $n - 1$ (both per-turn and across all reachable subgames of `MS(P_n)`), and Proposition 3.6 convergence $\lim_{n \to \infty} P(P_n) = \lim_{n \to \infty} Q(P_n) = 2a$.
- **Section 3.2 & Proposition 3.7 (`PetkovsekNormalForm`, `HypergeometricNonexistence`, `PathHypergeometric`)**: Petkovšek normal form for rational functions over an arbitrary field, full 6-case Petkovšek `Hyper` classification proving over any characteristic-zero field that `quadraticRecSeq aStar` is the unique hypergeometric family solving Eq. (4) (`Seq.IsHypergeometric`), and non-hypergeometricity of $(s_n)$, $(q_n)$, and $(p_n)$.
- **Section 4 & Theorem 1.3 (`StarGames`)**: Exact two-player and exploitative solutions on `SimpleGraph.starGraph`, strict inequality $\text{optimalWinProb}(P_n) < \text{optimalWinProb}(S_n)$ for $n \ge 4$, limits $\lim_{n \to \infty} P(S_n) = \lim_{n \to \infty} Q(S_n) = 1$, and extremality $P(T) \le P(S_n)$, $Q(T) \le Q(S_n)$ across all $n$-vertex trees $T$.
- **Section 5.1.1 (`SpiderNimCoupling`)**: Vertex-deletion graph isomorphisms and Nim-style transition probability identities on `SimpleGraph.spiderGraph legs` for both root cuts and leg cuts. (Narrative remarks in Section 5.1.2 / 5.2 discussing open directions on caterpillar graphs, general graphs, and multi-player variants do not state mathematical theorems.)

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2411_10502/TreeGameDefs.lean` | Tree degree sum, path/star vertex-deletion graph isomorphisms, well-founded tree recursion (`treeRecGen`, `treeRec`), uniform conditioning (`ProbabilityTheory.uniformPMF`), and single-step transition operator `moveProbOf`. |
| `Papers/arxiv_2411_10502/GameValueDefs.lean` | Recursive game values and optimal-move predicates for two optimal players (`optimalWinProb`, `optimalMoveProb`, `IsOptimalTwoPlayerMove`) and exploitative-vs-random play (`exploitativeFirstProb`, `exploitativeSecondProb`, `exploitativeMoveProb`, `IsOptimalExploitativeMove`). |
| `Papers/arxiv_2411_10502/StrategyProfiles.lean` | History-dependent randomized `TreeStrategy`, multi-turn play against `R` and between two strategies, and Bellman optimality characterizations. |
| `Papers/arxiv_2411_10502/SecretMineSampleSpace.lean` | Conditional win probabilities given a fixed poisoned vertex and expectation equivalence over `ProbabilityTheory.uniformPMF (Fin m)`. |
| `Papers/arxiv_2411_10502/TwoPlayerPath.lean` | Section 2 & Theorem 1.1: exact winning probabilities and optimal guesses on `pathGraph n` modulo `4`. |
| `Papers/arxiv_2411_10502/RecurrenceSequences.lean` | Sequences `(p_n)`, `(q_n)`, `(s_n)`, Proposition 3.1 recurrence (`pathWeightedSum_rec`), Proposition 3.2 quadratic family (`quadraticSolution_rec`), and exact rational states up to `n = 45`. |
| `Papers/arxiv_2411_10502/RecurrenceConvergence.lean` | Proposition 3.3 contraction bounds on `(a_k)` and `(b_k)`, limit `limitConst`, 24-decimal rational certification, and 10/15-decimal approximations for `2 * limitConst`. |
| `Papers/arxiv_2411_10502/RecurrenceMonotonicity.lean` | Proposition 3.4 strict monotonicity on `[9, ∞)`, strategy-comparison error bound (`k ≥ 10`), and Proposition 3.6 limits `2 * limitConst`. |
| `Papers/arxiv_2411_10502/ExploitativePath.lean` | Game-to-recurrence correspondence on `pathGraph n`, rank order of `(q_n)`, Proposition 3.5 & Theorem 1.2 single-move and reachable-subgame strategy optimality, and game-value limits. |
| `Papers/arxiv_2411_10502/PetkovsekNormalForm.lean` | `IsSearchSumRecurrence`, `quadraticRecSeq` sufficiency, and `exists_petkovsekNormalForm` over an arbitrary field. |
| `Papers/arxiv_2411_10502/HypergeometricNonexistence.lean` | Proposition 3.7: uniqueness of the quadratic family among hypergeometric solutions of the search-sum recurrence over any characteristic-zero field. |
| `Papers/arxiv_2411_10502/PathHypergeometric.lean` | Non-hypergeometricity of `pathWeightedSum` (`s_n`), `pathSecondSeq` (`q_n`), and `pathFirstSeq` (`p_n`). |
| `Papers/arxiv_2411_10502/StarGames.lean` | Section 4 & Theorem 1.3: two-player and exploitative solutions on `starGraph`, strict gap with `pathGraph` for `n ≥ 4`, and star extremality across all finite trees. |
| `Papers/arxiv_2411_10502/SpiderNimCoupling.lean` | Section 5.1.1: root-cut and leg-cut graph isomorphisms and Nim-style continuation formulas on `spiderGraph legs`. |
| `Papers/arxiv_2411_10502.lean` | Public umbrella module re-exporting all modules above. |

See `## Formalization Notes` for formalization notes on intermediate calculations and numerical tables in `arXiv:2411.10502`.
