# A Short Note on Spanning Even Trees (`arXiv:2408.07056v1`)

Lean 4 formalization of the paper *"A short note on spanning even trees"* by Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu, and Jun Yue (`arXiv:2408.07056v1`).

## Source & Attribution

- **Title**: *A short note on spanning even trees*
- **Authors**: Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu, and Jun Yue
- **Copyright**: Copyright © 2024 Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu, and Jun Yue, retained under the source license
- **Source**: https://arxiv.org/abs/2408.07056 (`arXiv:2408.07056v1`, 13 August 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original source paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2408_07056.lean` and `Papers/arxiv_2408_07056/*.lean`) and companion documentation (`README.md`, including `README.md#formalization-notes`) are an AI-generated mathematical formalization adapted from `arXiv:2408.07056v1`, translating the paper's definitions, statements, counterexamples, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

A tree $T$ is called **even** if every pair of leaves (vertices of degree $1$) is joined by a path of even length. Jackson and Yoshimoto (*J. Graph Theory* **107**(1), 95–106, 2024) conjectured that every finite $r$-regular nonbipartite connected simple graph contains a spanning even tree, and proved the conjecture when the graph contains a $2$-factor (which covers all even $r$ via Petersen's $2$-factor theorem). Ai, Gao, Liu, and Yue (`arXiv:2408.07056v1`) resolved the remaining odd-$r$ case by replacing $2$-factors with component-regular $\{1, 2\}$-factors ("good $\{1, 2\}$-factors") and inductively extending a "good even tree" — an even subtree $T$ whose vertex-deleted complement $G - V(T)$ admits a component-regular $\{1, 2\}$-factor — to a spanning even tree.

Every theorem, lemma, corollary, definition, claim, and counterexample figure in `arXiv:2408.07056v1` (along with the cited external theorems of Petersen, Kano, and Jackson–Yoshimoto) is formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or `megatheorem` axioms and zero conditional or open-conjecture hypotheses. All paper-specific declarations reside inside `namespace Papers.arxiv_2408_07056`.

## Module Structure

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2408_07056.lean` | Top-level paper umbrella re-exporting all seven modules of `arXiv:2408.07056v1`. |
| `Papers/arxiv_2408_07056/Defs.lean` | Section 1 definitions and preliminary tools: `Papers.arxiv_2408_07056.IsEvenTree` (walk, distance, degree, and bipartition characterizations), `Papers.arxiv_2408_07056.IsSpanningEvenTree`, `Papers.arxiv_2408_07056.IsGoodEvenTree`, reachability-closed restriction of component-regular factors, Kano's $\{k - 1, k\}$-factor theorem (, `Papers.arxiv_2408_07056.kano_componentRegularFactor`), Petersen's $2$-factor theorem (, `Papers.arxiv_2408_07056.petersen_two_factor`), $\{1, 2\}$-factors with a $2$-regular component, and independent-set boundary expansion. |
| `Papers/arxiv_2408_07056/Counterexample.lean` | Explicit $16$-vertex $3$-regular connected nonbipartite simple graph without a $2$-factor from Figure 1 (, `Papers.arxiv_2408_07056.cubicBridgeCounterexample`, `Papers.arxiv_2408_07056.cubicBridgeCounterexample_props`). |
| `Papers/arxiv_2408_07056/TreeGluing.lean` | Subgraph bipartitions (`Papers.arxiv_2408_07056.IsBipartiteOn`), bridge gluing (`Papers.arxiv_2408_07056.bridgeJoin`), pendant-leaf attachment (`Papers.arxiv_2408_07056.attachLeaf`), and leaf deletion (`Papers.arxiv_2408_07056.deleteVerts_singleton_of_leaf`). |
| `Papers/arxiv_2408_07056/ComponentSurgery.lean` | $\{1, 2\}$-component dichotomy into single edges and cycles (`Papers.arxiv_2408_07056.connectedComponent_dichotomy`), atomic component deletions (`e_1`, `e_2`), and inductive open-tip and erased-tip bipartite component chains. |
| `Papers/arxiv_2408_07056/GoodEvenTree.lean` | Proof of Theorem 2.1: existence of a good even tree in every finite $r$-regular nonbipartite connected simple graph with $r$ odd (`Papers.arxiv_2408_07056.exists_isGoodEvenTree_of_isRegularOfDegree_odd`). |
| `Papers/arxiv_2408_07056/AdditiveChains.lean` | Proof of Claim 1 (`\label{X_{0}}`, `Papers.arxiv_2408_07056.not_adj_left_and_exists_adj_right_of_maximal_isGoodEvenTree`) and the erased-chain, odd-cycle, and two-arm additive-chain contradiction surgeries (`Papers.arxiv_2408_07056.contradict_max_via_erased_addChain_chord`, `Papers.arxiv_2408_07056.contradict_max_via_open_addChain_oddCycle`, `Papers.arxiv_2408_07056.contradict_max_via_two_arm_addChains`). |
| `Papers/arxiv_2408_07056/SpanningEvenTree.lean` | Good-to-spanning extension (`Papers.arxiv_2408_07056.exists_isSpanningEvenTree_of_exists_isGoodEvenTree`), Jackson and Yoshimoto's $2$-factor theorem (`Papers.arxiv_2408_07056.exists_isSpanningEvenTree_of_isKFactor_two`), Theorem 2.2 (, `Papers.arxiv_2408_07056.exists_isSpanningEvenTree_of_isRegularOfDegree_odd`), the full Jackson–Yoshimoto conjecture (, `Papers.arxiv_2408_07056.exists_isSpanningEvenTree_of_isRegularOfDegree`), and joint instantiation on Figure 1 (`Papers.arxiv_2408_07056.cubicBridgeCounterexample_spanningEvenTree_without_twoFactor`). |

Reusable graph-factor infrastructure developed alongside this formalization resides in `PaperLib/Combinatorics/GraphFactor/`:
- `PaperLib/Combinatorics/GraphFactor/PetersenTwoFactor.lean`: component-regular subgraphs (`SimpleGraph.IsComponentRegularNcard`, `SimpleGraph.IsComponentRegularFactor`), component-regular `{1, 2}`-factors in regular graphs (`SimpleGraph.exists_isComponentRegularFactor_one_two_of_isRegularOfDegree`), permutation factors, and Petersen's $2$-factor, $2$-factorization, and even-factor theorems.
- `PaperLib/Combinatorics/GraphFactor/LovaszOddComponents.lean`, `PaperLib/Combinatorics/GraphFactor/LovaszBlowup.lean`, `PaperLib/Combinatorics/GraphFactor/LovaszFactor.lean`: ordered cross-edge counts, twin-copy blow-ups, Lovász's $(g, f)$-factor theorem, and Tutte's $f$-factor theorem.
- `PaperLib/Combinatorics/GraphFactor/KanoLeafBlock.lean`, `PaperLib/Combinatorics/GraphFactor/KanoFactor.lean`: minimal bridgeless leaf-block extraction, middle-band pending-bridge $(g, f)$-factors, and Kano's component-regular $\{k - 1, k\}$-factor theorem for odd-regular graphs (, `SimpleGraph.exists_isComponentRegularFactor_kano`).

## Boundary-Condition Notes

Three minor boundary conditions in Section 1 of `arXiv:2408.07056v1` ($k \ge 1$ in Lemma 1.4, $r \ge 3$ in Corollary 1.5, and $Y \ne \emptyset$ in Lemma 1.6) are made explicit in Lean and documented with finite counterexamples in `README.md#formalization-notes`. None of these boundary cases arises in the main theorems (Theorem 2.1, Theorem 2.2, and Conjecture 1.1), whose statements match the source hypotheses faithfully.

## Formalization Notes

### Source Statement Notes and Boundary Conditions (`arXiv:2408.07056v1`)

All notes below refer to the compiled LaTeX source of Jiangdong Ai, Zhipeng Gao, Xiangzhou Liu, and Jun Yue, *"A short note on spanning even trees"*, `arXiv:2408.07056v1` (`main.tex`). The main results of the paper — Theorem 2.1, Theorem 2.2, and the resolution of Conjecture 1.1 — hold unconditionally as stated. Three preliminary statements in Section 1 omit routine boundary hypotheses ($k \ge 1$, $r \ge 3$, and $Y \ne \emptyset$) that are automatically satisfied wherever those lemmas are invoked.

---

### 1. Lemma 1.4 (, `arXiv:2408.07056v1`, `main.tex` lines 156–158): Degree Positivity $k \ge 1$

- **Compiled source statement (`arXiv:2408.07056v1`, `main.tex` lines 156–158, citing Petersen 1891)**:
  > *"Every $2k$-regular graph contains a $2$-factor."*
- **Statement discrepancy**:
  When $k = 0$, a $0$-regular nonempty graph has no edges and therefore cannot admit a $2$-regular spanning subgraph ($2$-factor). Petersen's theorem holds for positive integers $k \ge 1$.
- **Lean counterexample at $k = 0$**:
  `Papers.arxiv_2408_07056.not_exists_isKFactor_two_zero_mul_bot_fin_two` in `Papers/arxiv_2408_07056/Defs.lean` (wrapping `SimpleGraph.not_exists_isKFactor_two_bot_fin_two`) verifies on the edgeless graph `(⊥ : SimpleGraph (Fin 2))` that $G$ is $(2 \cdot 0)$-regular yet admits no $2$-factor.
- **Repaired Lean statement and impact on main theorems**:
  `Papers.arxiv_2408_07056.petersen_two_factor` in `Papers/arxiv_2408_07056/Defs.lean` (delegating to `SimpleGraph.exists_isKFactor_two_of_isRegularOfDegree_two_mul`) adds the sharp hypothesis `0 < k`. In Corollary 1.5 (`3 ≤ r` odd, where $r - 1 = 2k \ge 2$) and Conjecture 1.1 (nonbipartite even-$r$-regular graphs, where `Papers.arxiv_2408_07056.two_le_of_isRegularOfDegree_of_not_isBipartite` gives $2k = r \ge 2$), `0 < k` holds automatically.

---

### 2. Corollary 1.5 (, `arXiv:2408.07056v1`, `main.tex` lines 168–175): Degree Threshold $r \ge 3$

- **Compiled source statement (`arXiv:2408.07056v1`, `main.tex` lines 168–170)**:
  > *"Let $G$ be an $r$-regular connected graph where $r$ is odd, then it has a good $\{1,2\}$-factor $F$ with at least one $2$-regular component."*
- **Statement discrepancy**:
  When $r = 1$, the unique $1$-regular connected simple graph (up to isomorphism) is $K_2$, in which every vertex has ambient degree $1$; consequently no subgraph of $K_2$ can have a $2$-regular connected component. In the proof (`main.tex` lines 171–174), deleting a perfect matching $F$ from $G$ leaves an $(r - 1)$-regular graph $G'$, and invoking Lemma 1.4 (, Petersen's $2$-factor theorem for $2k$-regular graphs) requires $r - 1 = 2k \ge 2$, i.e., $r \ge 3$.
- **Lean counterexample at $r = 1$**:
  `Papers.arxiv_2408_07056.not_exists_two_regular_component_top_fin_two` in `Papers/arxiv_2408_07056/Defs.lean` verifies on `(⊤ : SimpleGraph (Fin 2))` ($K_2$, loopless finite simple graph) that $G$ is connected and $1$-regular with $1$ odd, yet admits no component-regular $\{1, 2\}$-factor having a $2$-regular connected component.
- **Repaired Lean statement and impact on main theorems**:
  `Papers.arxiv_2408_07056.exists_isComponentRegularFactor_one_two_and_two_regular_component` in `Papers/arxiv_2408_07056/Defs.lean` adds the sharp hypothesis `3 ≤ r`. In Theorem 2.1, $G$ is also assumed nonbipartite, which automatically forces $r \ge 3$ for odd $r$ (`Papers.arxiv_2408_07056.three_le_of_odd_of_isRegularOfDegree_of_not_isBipartite`), so Theorem 2.1 and Theorem 2.2 require no additional assumption.

---

### 3. Lemma 1.6 (, `arXiv:2408.07056v1`, `main.tex` lines 179–181): Nonemptiness of the Independent Set $Y$

- **Compiled source statement (`arXiv:2408.07056v1`, `main.tex` lines 179–181, citing Jackson and Yoshimoto 2024)**:
  > *"Let $G$ be an $r$-regular nonbipartite connected graph and $Y \subset V(G)$ with $E(Y) = \emptyset$. Then for any $X \subset V(G) \setminus Y$ with $|X| \le |Y|$, $E(Y, V(G) \setminus (X \cup Y)) \neq \emptyset$."*
- **Statement discrepancy**:
  Whether $\subset$ is read as $\subseteq$ or $\subsetneq$, taking $Y = \emptyset$ and $X = \emptyset$ in any $r$-regular nonbipartite connected graph (such as $K_4$, where $|V(G)| = 4 > 0$) satisfies $Y \subsetneq V(G)$, $E(Y) = \emptyset$, $X \subsetneq V(G) \setminus Y$, and $|X| = 0 \le 0 = |Y|$, while $E(Y, V(G) \setminus (X \cup Y)) = \emptyset$ has no edges because $Y$ is empty. (In Jackson and Yoshimoto, *J. Graph Theory* **107**(1), 2024, the corresponding statement assumes $Y \ne \emptyset$.)
- **Lean counterexample at $Y = \emptyset$**:
  `Papers.arxiv_2408_07056.not_exists_adj_compl_union_empty_top_fin_four` in `Papers/arxiv_2408_07056/Defs.lean` verifies on $G = K_4$ (`(⊤ : SimpleGraph (Fin 4))`, $3$-regular, nonbipartite, connected) with $Y = \emptyset$ and $X = \emptyset$ that $Y \subsetneq V(G)$ is an independent set and $X \subsetneq V(G) \setminus Y$ is disjoint from $Y$ with $|X| \le |Y|$, yet no edge of $G$ has an endpoint in $Y$.
- **Repaired Lean statement and impact on main theorems**:
  `Papers.arxiv_2408_07056.exists_adj_compl_union_of_isIndepSet` in `Papers/arxiv_2408_07056/Defs.lean` adds `Y.Nonempty` (while relaxing strict subset inclusions to arbitrary `Disjoint X Y`). At all three call sites in Section 2 (`main.tex` lines 209, 221, and 276), $Y$ is either one color class $Y_1$ of an even cycle $F_1$ or a nonempty union $\bigcup_{i=1}^t Y_i$ of nonempty color classes ($t \ge 1$), so `Y.Nonempty` holds unconditionally in Theorem 2.1 and Theorem 2.2.
