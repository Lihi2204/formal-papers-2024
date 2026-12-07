# On the $\Delta$-Edge Stability Number of Graphs (`arXiv:2403.05254v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source examined: Saieed Akbari, Reza Hosseini Dolatabadi, Mohsen Jamaali, Sandi Klavžar, and Nazanin Movarraei, *On the $\Delta$-edge stability number of graphs*, `arXiv:2403.05254v2` (compiled `main.tex`).

Three corollaries in `arXiv:2403.05254v2` omit hypotheses needed to exclude small odd-order regular exceptions or disconnected graphs. Each discrepancy is verified with a compiling counterexample on canonical `SimpleGraph` carriers satisfying all standing and local assumptions of `arXiv:2403.05254v2`, paired with the sharp amended theorem.

---

### 1. Corollary 4.3 (`main.tex:323–328`) and Prose (`main.tex:483–486`)

- **Compiled statement (`main.tex:323–328`)**: If $G$ is a connected graph of order $n$ and of even maximum degree $k \ge 4$, then
  $$\mathrm{es}_\Delta(G) \le \left(1 - \frac{k^2 + 4}{2(k^2 + k + 2)}\right) n.$$
- **Issue**: Corollary 4.2 gives $\mathrm{es}_\Delta(G) \le \max\bigl\{\bigl(1 - \frac{k^2 + 4}{2(k^2 + k + 2)}\bigr)n, \frac{n + 1}{2}\bigr\}$ for connected $k$-regular graphs. For odd-order $k$-regular graphs with $(k - 2)n < k^2 + k + 2$, the term $\frac{n + 1}{2}$ strictly exceeds $\bigl(1 - \frac{k^2 + 4}{2(k^2 + k + 2)}\bigr)n$. For $k = 4$, $G = K_5$ (`⊤ : SimpleGraph (Fin 5)`) is connected, $4$-regular, of order $n = 5$, with $\alpha'(K_5) = 2$ and $\mathrm{es}_\Delta(K_5) = 3 > \frac{30}{11} = \bigl(1 - \frac{20}{44}\bigr) \cdot 5$. (Similarly, the transitional prose remark at `main.tex:483–486` writing $\mathrm{es}_\Delta(G) \le \frac{n + 1}{2}$ for even $k > 2$ does not hold for the paper's own $2$-connected $4$-regular family $G_m$ of Figure 1, which has order $n = 11m$ and $\mathrm{es}_\Delta(G_m) = 6m = \frac{6}{11}n > \frac{n + 1}{2}$ for $m \ge 2$; Corollary 4.5 itself remains valid as stated because $1 - \frac{k^2 + 4}{2(k^2 + k + 2)} < \frac{5}{9}$ for every even $k \ge 2$.)
- **Formalized counterexample and adjusted formulation (`Papers/arxiv-2403.05254/RegularCase.lean`)**:
  - Counterexample on $K_5$: `Papers.arxiv_2403_05254.counterexample_even_maxDegree_ge_four_small_odd` (and characterization of all small odd-order regular exceptions in `not_edgeStability_le_of_regular_odd_card_lt`).
  - Adjusted formulation: `Papers.arxiv_2403_05254.edgeStability_le_of_connected_even_maxDegree` proves the bound under the necessary and sufficient side condition `¬ G.IsRegularOfDegree k ∨ Even (Fintype.card V) ∨ k ^ 2 + k + 2 ≤ (k - 2) * Fintype.card V` (in particular unconditionally whenever $G$ is non-regular, since $R(G)$ then has even order $2^{\Delta(G) - \delta(G)} n$, and whenever $(k - 2)n \ge k^2 + k + 2$ via `edgeStability_le_of_connected_even_maxDegree_of_order_ge`).

---

### 2. Corollary 4.4 (`main.tex:468–473`)

- **Compiled statement (`main.tex:468–473`)**: For each $\varepsilon > 0$ and sufficiently large $n$, for every graph $G$ of order $n$ with odd maximum degree $k$,
  $$\mathrm{es}_\Delta(G) \le \left(\frac{k^3 + k^2 - 6k + 2}{2(k^3 - 3k)} + \varepsilon\right) n.$$
- **Issue**: Corollary 4.2 (odd case) requires $G$ to be connected (and $k \ge 3$; for $k = 1$ the denominator $2(k^3 - 3k)$ evaluates to $-4$ (changing sign), though a connected graph with $\Delta(G) = 1$ has order $n = 2$). Without connectedness, taking $m$ vertex-disjoint copies of the connected $3$-regular Henning–Yeo tight graph $H$ (order $16$, $\alpha'(H) = 7$, $\mathrm{es}_\Delta(H) = 9$) produces arbitrarily large $3$-regular graphs $G_m$ of order $n = 16m$ with $\mathrm{es}_\Delta(G_m) = 9m = \frac{9}{16}n$, strictly exceeding $\bigl(\frac{5}{9} + \varepsilon\bigr)n$ for every $0 < \varepsilon < \frac{1}{144}$.
- **Formalized counterexample and adjusted formulation (`Papers/arxiv-2403.05254/RegularCase.lean`)**:
  - Arbitrarily large disconnected counterexample family ($k = 3$): `Papers.arxiv_2403_05254.counterexample_odd_maxDegree_disconnected`.
  - Repaired connected statement: `Papers.arxiv_2403_05254.edgeStability_le_odd_maxDegree_asymptotic`, proving the bound uniformly for all connected graphs $G$ of odd maximum degree on $n \ge N_0(\varepsilon)$ vertices.

---

### 3. Corollary 5.7 (`main.tex:673–675`)

- **Compiled statement (`main.tex:673–675`)**: If $G$ is a graph of order $n$ and size at least $\frac{n(n - 2)}{6}$, then $\mathrm{es}_\Delta(G) \le \lceil \frac{n}{2} \rceil$.
- **Issue**: The derivation via $\Delta(G) \ge \frac{2|E(G)|}{n}$ invokes the connected maximum-degree bound (Theorem 5.5, `main.tex:564–587`), so connectedness of $G$ is required. For the disconnected graph $G = K_3 \sqcup K_3$ (`Fin 2 × Fin 3`), $n = 6$ and $|E(G)| = 6 \ge \frac{6(6 - 2)}{6} = 4$, whereas $\mathrm{es}_\Delta(K_3 \sqcup K_3) = 4 > 3 = \lceil \frac{6}{2} \rceil$.
- **Formalized counterexample and adjusted formulation (`Papers/arxiv-2403.05254/HalfOrderBounds.lean`)**:
  - Disconnected counterexample on $K_3 \sqcup K_3$: `Papers.arxiv_2403_05254.counterexample_size_bound_disconnected`.
  - Repaired connected statement: `Papers.arxiv_2403_05254.edgeStability_le_ceil_half_card_of_connected_card_edgeFinset_ge`, adding `G.Connected`.

## Source & Attribution

- **Title**: *On the $\Delta$-edge stability number of graphs*
- **Author(s)**: Saieed Akbari, Reza Hosseini Dolatabadi, Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei
- **Copyright**: Copyright © 2025 Saieed Akbari, Reza Hosseini Dolatabadi, Mohsen Jamaali, Sandi Klavžar, Nazanin Movarraei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.05254 (`arXiv:2403.05254v2`); DOI: https://doi.org/10.1016/j.ejc.2025.104167; *European Journal of Combinatorics* 127 (2025), Paper 104167
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Verification Scope

This directory formalizes `arXiv:2403.05254v2` in Lean 4 inside `namespace Papers.arxiv_2403_05254` on canonical Mathlib `SimpleGraph` carriers, exported through `Papers/arxiv-2403.05254.lean`.

- **Axiom footprint**: Verified exclusively under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms (`lake exe axioms --module 'Papers.arxiv_2403_05254'`).
- **Formalization notes**: Corollaries 4.3, 4.4, and 5.7 in `arXiv:2403.05254v2` omit hypotheses needed to rule out small odd-order regular graphs ($K_5$) or disconnected graphs ($m \cdot H_{16}$ and $K_3 \sqcup K_3$). Both the compiling counterexamples and the sharp amended theorems are proved and documented in `## Formalization Notes`.

---

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2403.05254/Defs.lean` | Core vertices `core`, edge-induced subgraph `edgeInducedGraph`, mitigating sets `IsMitigatingSet`, $\Delta$-edge stability number `edgeStability`, bridges to canonical `SimpleGraph.setClosedNeighborSet` and `SimpleGraph.IsClassOne`, and Theorem 1.1 (`edgeStability_eq_card_core_sub_maxMatchingSize`). |
| `Papers/arxiv-2403.05254/MitigatingSets.lean` | Theorem 2.1 (i)–(ii): existence of a minimum mitigating set whose edge-induced subgraph has every connected component isomorphic to $P_2$ or $P_3$, independence-number bound $\mathrm{es}_\Delta(G) \le n - \alpha(G)$, and sharpness witnesses. |
| `Papers/arxiv-2403.05254/MinimumMitigating.lean` | Lemma 2.2 (relative Tutte characterization of matchings saturating $A \subseteq V(G)$) and Theorem 2.3 (three-way equivalence characterizing when $G$ admits a minimum mitigating set that is a matching). |
| `Papers/arxiv-2403.05254/Regularization.lean` | Iterated regularization $R(G)$ (`regularization`), Lemma 3.1 (`card_div_edgeStability_regularization_le`), Theorem 3.2 (`edgeStability_le_of_regular_bound`), and Theorem 3.3 (`edgeStability_le_of_oddGirth_eq`, odd girth bound $\mathrm{es}_\Delta(G) \le \frac{k + 1}{2k + 1}n$). |
| `Papers/arxiv-2403.05254/FourRegularTight.lean` | Figure 1 construction (`fourRegularTightGraph`): $2$-connected $4$-regular graphs $G_k$ of order $11k$ ($k \ge 2$) attaining $\alpha'(G_k) = 5k$ and $\mathrm{es}_\Delta(G_k) = 6k = \frac{6}{11}n$. |
| `Papers/arxiv-2403.05254/RegularCase.lean` | Theorem 4.1 (Henning–Yeo regular matching bounds and tightness), Corollary 4.2 (regular $\Delta$-edge stability bounds and tightness), counterexamples and adjusted formulations for Corollaries 4.3 and 4.4, monotonicity and limit of $f(k)$, and Corollary 4.5 ($\mathrm{es}_\Delta(G) \le (\frac{5}{9} + \varepsilon)n$ for large connected graphs). |
| `Papers/arxiv-2403.05254/HalfOrderBounds.lean` | Corollary 5.1 (bipartite bound), Theorem 5.2 (proper $\Delta$-edge-coloring of $G[\mathrm{core}(G)]$ implies core-saturating matching), Corollary 5.3 (Class 1 core and Class 1 graph bounds), Lemma 5.4 (factor-critical components of largest Tutte violators), Theorem 5.5 ($\Delta \ge \frac{n - 2}{3}$ implies $\mathrm{es}_\Delta(G) \le \lceil n / 2 \rceil$), Remark 5.6 / Figure 2 ($G_t$ sharpness family), and Corollary 5.7 ($K_3 \sqcup K_3$ disconnected counterexample and connected repair). |

---

## Reusable `PaperLib` Foundations

General matching-theoretic foundations developed or used across this formalization live in `PaperLib/Combinatorics/SimpleGraph/Matching/`:

- `PaperLib.Combinatorics.SimpleGraph.Matching.TutteBerge`: Tutte–Berge deficiency formula, relative odd-component barrier characterization for subset-saturating matchings, and factor-criticality of components for maximal Tutte violators.
- `PaperLib.Combinatorics.SimpleGraph.Matching.RegularBounds`: Petersen–Hall spanning $\{1, 2\}$-factor existence and Henning–Yeo matching lower bounds for connected $k$-regular graphs.
- `PaperLib.Combinatorics.SimpleGraph.Matching.RegularTightness`: Tightness families attaining equality in both the even-$k$ and odd-$k$ Henning–Yeo bounds.
