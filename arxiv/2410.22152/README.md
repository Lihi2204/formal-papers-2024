# Critical Site Percolation and Cutsets (`arXiv:2410.22152`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of
Zhongyang Li's paper *Critical site percolation and cutsets* (`arXiv:2410.22152`).

## Formalization Notes

Source: Zhongyang Li, *"Critical site percolation and cutsets"*, `arXiv:2410.22152`
(DOI: `10.1214/25-ecp679`, `percLP.tex`).

All main definitions, lemma statements, and theorem statements in `arXiv:2410.22152` hold as stated.
We record one minor exponent note in an intermediate display inside the proof of Theorem 3.4; the
resulting threshold bound $p_{\mathrm{cut}, E}'(G) \le \sqrt{2} / 2$ and Theorem 3.4 itself are
completely unaffected.

---

### 1. Proof of Theorem 3.4 (`percLP.tex`, Section 3, lines 558–567)

- **Source location**: `percLP.tex`, lines 558–567 (`arXiv:2410.22152`).
- **Source proof display**: For the bipartite diamond-chain graph $G$ of Figure 3.1 with root
  $x = (0, 0)$, an edge cutset $\Pi_E$ separating $x$ from $\infty$ with minimal separated black
  index $N = N(\Pi_E) \ge 1$, and an edge $e = (z_m, z_{m+1}) \in \tilde{F}_N$ where
  $m \in \{2N - 2, 2N - 1\}$, lines 560 and 567 write
  $$\mathbb{P}_p(A(x, e, \Pi_E)) \ge p^{2N - 1}, \qquad
    \sum_{e \in \Pi_E} \mathbb{P}_p(A(x, e, \Pi_E)) \ge 2^{N - 1} p^{2N - 1}.$$
- **Mathematical note**: A simple path from $x = (0, 0)$ to $z_m$ has $m + 1$ vertices, and by
  Definition 3.1 (`percLP.tex`, line 493) the event $A(x, e, \Pi_E)$ requires both endpoints $z_m$
  and $z_{m+1}$ of $e$ to be open, involving $m + 2 \in \{2N, 2N + 1\}$ distinct open vertices. For
  $N = 1$ and the singleton edge cutset $\Pi_E = \{\langle (0, 0), (1, y_{0, 1}) \rangle\}$ (which
  separates $(0, 0)$ from $\infty$ with $N(\Pi_E) = 1$), $A(x, e, \Pi_E)$ occurs if and only if both
  $(0, 0)$ and $(1, y_{0, 1})$ are open, so
  $$\sum_{e \in \Pi_E} \mathbb{P}_p(A(x, e, \Pi_E)) = p^2,$$
  which at $p = 1/2$ equals $1/4 < 2^{1 - 1}(1/2)^{2(1) - 1} = 1/2$.
- **Lean counterexample on the paper's graph (`Papers/arxiv_2410_22152/EdgeCut.lean`)**:
  - `Papers.arxiv_2410_22152.isEdgeCutsetSeparatingInfinity_singleton_origin_white_zero`
  - `Papers.arxiv_2410_22152.diamondCutIndex_singleton_origin_white_zero`
  - `Papers.arxiv_2410_22152.edgeCutSum_diamondChainGraph_singleton_origin`
  - `Papers.arxiv_2410_22152.edgeCutSum_diamondChainGraph_singleton_origin_half`
  - `Papers.arxiv_2410_22152.edgeCutSum_diamondChainGraph_singleton_origin_half_lt`
- **Amended intermediate inequality (`Papers/arxiv_2410_22152/EdgeCut.lean`)**:
  Replacing $p^{2N - 1}$ with $p^{2N + 1}$ yields the valid bound
  $$\mathbb{P}_p(A(x, e, \Pi_E)) \ge p^{2N + 1}, \qquad
    \sum_{e \in \Pi_E} \mathbb{P}_p(A(x, e, \Pi_E)) \ge 2^{N - 1} p^{2N + 1} = p^3 (2 p^2)^{N - 1}$$
  (`Papers.arxiv_2410_22152.two_pow_mul_pow_le_edgeCutSum_diamondChainGraph`). For every
  $p > \sqrt{2} / 2$, one has $2 p^2 > 1$, so $p^3 (2 p^2)^{N - 1} \ge p^3 > 0$ uniformly over all
  $N \ge 1$, giving $p_{\mathrm{cut}, E}'(G) \le \sqrt{2} / 2 < 1 = p_c^{\mathrm{site}}(G)$
  (`Papers.arxiv_2410_22152.edgeCutCritProb_diamondChainGraph_le`,
  `Papers.arxiv_2410_22152.edgeCutCritProb_diamondChainGraph_lt_siteCritProbInf`, and
  `Papers.arxiv_2410_22152.exists_edgeCutCritProb_lt_siteCritProbInf`).

## Source & Attribution

- **Title**: *Critical site percolation and cutsets*
- **Author(s)**: Zhongyang Li
- **Copyright**: Copyright © 2025 Zhongyang Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22152 (`arXiv:2410.22152v2`); DOI: https://doi.org/10.1214/25-ecp679; Electronic Communications in Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, and theorems of `arXiv:2410.22152`—including the planar bipartite
diamond-chain counterexample depicted in Figure 3.1 (`ecc.pdf`)—are formalized in Lean with
standard Lean axioms inside `namespace Papers.arxiv_2410_22152`, with no custom axioms or unproved
external assumptions.

### Overview of Results

Let $G = (V, E)$ be an infinite, connected, locally finite simple graph, and let $\mathbb{P}_p$
(`SimpleGraph.siteMeasure G p`) denote homogeneous i.i.d. Bernoulli($p$) site percolation on
$V \to \mathrm{Bool}$.

1. **Global critical probability and phase dichotomy (`Basic.lean`)**:
   - Defines $p_c^{\mathrm{site}}(G)$ (`siteCritProbInf G`) as the infimum of $p \in [0, 1]$ for
     which an infinite open $1$-cluster exists almost surely (Equation (1.1)), and
     proves its equality with the local critical probability `G.siteCritProb v` at every vertex
     $v \in V$ (`siteCritProbInf_eq_siteCritProb`) via FKG shortest-path bounds and Kolmogorov's
     zero–one law for locally finite site percolation.
   - Develops vertex interiors $S^\circ$ (`vertexInterior`), internal vertex boundaries
     $S \setminus S^\circ$ for arbitrary and finite subsets (`setInternalBoundary`,
     `finiteInternalBoundary`), restricted open-path events (`siteSubgraphConnEvent`,
     `siteSubgraphReachSetEvent`), and the interior-neighbor boundary functional $\varphi_p^v(S)$ on
     arbitrary subsets (`sitePhiENNReal`) and finite subsets (`sitePhi`), removing the
     bounded-degree restriction present in earlier definitions.
   - Formalizes vertex cutsets $\Pi_V \subseteq V$ separating $x$ from $\infty$
     (`IsVertexCutsetSeparatingInfinity`), cutset arm events $A(x, v, \Pi_V)$
     (`vertexCutArmEvent`), König-finiteness of active cutset arms (`finite_support_vertexCutArmEvent`),
     the vertex-cut threshold $p_{\mathrm{cut}, V}'(G, x)$ (`vertexCutCritProb`), its invariance
     under the choice of root $x \in V$ (`vertexCutCritProb_eq`), and the general inequality
     $p_{\mathrm{cut}, V}'(G, x) \le p_c^{\mathrm{site}}(G)$ (`vertexCutCritProb_le_siteCritProbInf`,
     Lemma 2.4, Equation (2.1)).

2. **Differential and van den Berg–Kesten exit inequalities (`Sharpness.lean`)**:
   - Models finite-box boundary connectivity $\{v \leftrightarrow \Lambda^c\}$ via the standard
     wired-exterior / internal-boundary exit event `siteBoxExitEvent G Λ v` (open paths in $\Lambda$
     from $v$ to $S \setminus S^\circ$ at $S = \Lambda$, equivalently walks from $v$ to $\Lambda^c$
     whose vertices inside $\Lambda$ are open), which depends solely on $\omega|_{\Lambda}$ and
     decreases to `G.siteInfClusterEvent v` along metric balls `graphBallFinset G v n`.
   - Proves exact coordinate-splitting independence and pivotality identities (Equations (2.4)–(2.6))
     together with Russo's formula to obtain the differential inequality
     $$\frac{d}{dp}\mathbb{P}_p(v \leftrightarrow \Lambda^c) \ge
       \frac{1}{1 - p}\left[\inf_{S : v \in S,\, \lvert S \rvert < \infty} \varphi_p^v(S)\right]
       \bigl(1 - \mathbb{P}_p(v \leftrightarrow \Lambda^c)\bigr)$$
     for all $p \in (0, 1)$, finite $\Lambda \subseteq V$, and $v \in \Lambda$
     (`deriv_siteBoxExitProb_ge`, Lemma 2.6).
   - Proves the first-exit van den Berg–Kesten inequality (Lemma 2.7) for arbitrary
     subsets $S \subseteq V$ (and finite subsets) in both the interior case $u \in S^\circ$
     (`siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior`,
     `siteMeasure_real_siteSubgraphReachSetEvent_le_sum_of_mem_vertexInterior`) and the boundary
     case $u \in S \setminus S^\circ$
     (`siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_notMem_vertexInterior`,
     `siteMeasure_real_siteSubgraphReachSetEvent_le_sum_of_notMem_vertexInterior`), along with its
     radial limit for infinite clusters (`siteTheta_le_sum_siteSubgraphReachSetEvent_mul_siteTheta`).

3. **Sharpness threshold $\tilde{p}_c$ and Kahn's vertex-cut characterization (`VertexCut.lean`)**:
   - Defines $\tilde{p}_c(G)$ (`tildeSiteCritProb G`) and proves both the quantitative supercritical
     mean-field/power-law bound (Equation (2.2))
     $$\mathbb{P}_p(w \leftrightarrow \infty) \ge
       1 - \left(\frac{1 - p}{1 - \tilde{p}_c(G)}\right)^{1 - \varepsilon}$$
     for $p > \tilde{p}_c(G)$ (`exists_siteTheta_ge_of_tildeSiteCritProb_lt`, Lemma 2.5(1)) and
     subcritical vanishing $\mathbb{P}_p(v \leftrightarrow \infty) = 0$ for $p < \tilde{p}_c(G)$
     (Equation (2.3), `siteTheta_eq_zero_of_lt_tildeSiteCritProb`, Lemma 2.5(2)), concluding
     $p_c^{\mathrm{site}}(G) = \tilde{p}_c(G)$ (`siteCritProbInf_eq_tildeSiteCritProb`).
   - Establishes Kahn's vertex-cut characterization (`vertexCutCritProb_eq_siteCritProbInf`,
     Theorem 2.3, answering Question 2.2 positively):
     $$p_{\mathrm{cut}, V}'(G, x) = p_c^{\mathrm{site}}(G)$$
     for every infinite, connected, locally finite graph $G$ and every $x \in V$.
   - Constructs a concrete unbounded-degree locally finite connected infinite tree-with-leaves graph
     `unboundedDegreeTreeGraph` witnessing
     $0 < 1/4 \le p_{\mathrm{cut}, V}'(G, x) = p_c^{\mathrm{site}}(G) \le 1/2 < 1$
     (`exists_unbounded_degree_nontrivial_vertexCutCritProb`).

4. **Edge cutsets and disproof of the Lyons–Peres characterization (`EdgeCut.lean`)**:
   - Formalizes edge cutsets $\Pi_E \subseteq E$ separating $x$ from $\infty$
     (`IsEdgeCutsetSeparatingInfinity`), edge-cut arm events $A(x, e, \Pi_E)$ (`edgeCutArmEvent`),
     the edge-cut threshold $p_{\mathrm{cut}, E}'(G, x)$ (`edgeCutCritProb`, Definition 3.1,
     Equation (3.1)), its root invariance (`edgeCutCritProb_eq`), and the general bound
     $p_{\mathrm{cut}, E}'(G, x) \le p_c^{\mathrm{site}}(G)$ (`edgeCutCritProb_le_siteCritProbInf`,
     Lemma 3.3).
   - Constructs the planar bipartite diamond-chain graph `diamondChainGraph` of Figure 3.1
     (`ecc.pdf`) on $\mathbb{R} \times \mathbb{R}$, with black vertices $(2n, 0)$ and $2^n$ white
     vertices $(2n + 1, i + 1)$ between $(2n, 0)$ and $(2n + 2, 0)$.
   - Proves $p_c^{\mathrm{site}}(G) = 1$ (`siteCritProbInf_diamondChainGraph`) and
     $p_{\mathrm{cut}, E}'(G, x) \le \sqrt{2} / 2$ (`edgeCutCritProb_diamondChainGraph_le`) via the
     sharp edge-cut lower bound $\sum_{e \in \Pi_E} \mathbb{P}_p(A(x, e, \Pi_E)) \ge 2^{N-1} p^{2N+1}$
     (`two_pow_mul_pow_le_edgeCutSum_diamondChainGraph`), establishing Theorem 3.4
     (`edgeCutCritProb_diamondChainGraph_lt_siteCritProbInf` and
     `exists_edgeCutCritProb_lt_siteCritProbInf`, answering Question 3.2 negatively).

## Section-to-Module Mapping

| Paper Section & Results | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Section 1, Equation (1.1) | `Papers/arxiv_2410_22152/Basic.lean` | `siteCritProbInf`, `siteCritProbInf_eq_siteCritProb`, `siteTheta_eq_zero_of_lt_siteCritProbInf`, `siteMeasure_siteGlobalInfEvent_eq_one_of_siteCritProbInf_lt` |
| Section 2, Definition 2.1, Lemma 2.4, Equation (2.1) & $\varphi_p^v(S)$ | `Papers/arxiv_2410_22152/Basic.lean` | `IsVertexCutsetSeparatingInfinity`, `vertexCutArmEvent`, `vertexCutSum`, `vertexCutCritProb`, `vertexCutCritProb_eq`, `vertexCutCritProb_le_siteCritProbInf`, `vertexInterior`, `setInternalBoundary`, `finiteInternalBoundary`, `sitePhi`, `sitePhiENNReal` |
| Section 2, Lemmas 2.6 & 2.7, Equations (2.4)–(2.6) | `Papers/arxiv_2410_22152/Sharpness.lean` | `siteBoxExitEvent`, `siteBoxExitProb`, `boxDisconnectedFinset`, `deriv_siteBoxExitProb_ge`, `siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_mem_vertexInterior`, `siteMeasure_siteSubgraphReachSetEvent_le_tsum_of_notMem_vertexInterior`, `siteMeasure_real_siteSubgraphReachSetEvent_le_sum_of_mem_vertexInterior`, `siteTheta_le_sum_siteSubgraphReachSetEvent_mul_siteTheta` |
| Section 2, Question 2.2, Theorem 2.3, Lemma 2.5, Equations (2.2)–(2.3) | `Papers/arxiv_2410_22152/VertexCut.lean` | `tildeSiteCritProb`, `exists_siteTheta_ge_of_tildeSiteCritProb_lt`, `siteTheta_eq_zero_of_lt_tildeSiteCritProb`, `siteCritProbInf_eq_tildeSiteCritProb`, `vertexCutCritProb_eq_siteCritProbInf`, `exists_unbounded_degree_nontrivial_vertexCutCritProb` |
| Section 3, Definition 3.1, Equation (3.1), Question 3.2, Lemma 3.3, Figure 3.1 & Theorem 3.4 | `Papers/arxiv_2410_22152/EdgeCut.lean` | `IsEdgeCutsetSeparatingInfinity`, `edgeCutArmEvent`, `edgeCutSum`, `edgeCutCritProb`, `edgeCutCritProb_eq`, `edgeCutCritProb_le_siteCritProbInf`, `diamondChainGraph`, `siteCritProbInf_diamondChainGraph`, `edgeCutCritProb_diamondChainGraph_le`, `exists_edgeCutCritProb_lt_siteCritProbInf` |
| Top-level re-export | `Papers/arxiv_2410_22152.lean` | Exports all modules above |
