# Induced Turán Problem in Bipartite Graphs (`arXiv:2401.11296v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Induced Turán problem in bipartite graphs"* by Maria Axenovich and Jakob
Zimmermann (`arXiv:2401.11296v2`, `Bipartite-Turan-2024-03-18-arxiv-revision.tex`).

## Formalization Notes

The notes below record two minor hypothesis discrepancies in the compiled source
`Bipartite-Turan-2024-03-18-arxiv-revision.tex` (`arXiv:2401.11296v2`,
*"Induced Turán problem in bipartite graphs"* by Maria Axenovich and Jakob Zimmermann), together
with the corresponding counterexamples and amended statements verified under standard Lean axioms.
Neither discrepancy affects the main theorem or its corollaries
( and ), whose invocations lie strictly within the repaired
parameter regimes.

### 1. Deletion-method Lemma (, Section 2, lines 237–239)

- **Source statement (`arXiv:2401.11296v2`, lines 237–239)**: Let $\mathcal{H}$ be a family of
  non-empty graphs (`1 ≤ ||H||`). Then there exist positive constants $c$ and $n_0$ such that for
  every $n > n_0$ there is an $\mathcal{H}$-free bipartite graph $G \subseteq K_{n, n}$ with
  $\|G\| \ge c n^{2 - \gamma(\mathcal{H})}$, where
  $\gamma(\mathcal{H}) = \max\{\gamma(H) : H \in \mathcal{H}\}$ and
  $\gamma(H) = (|H| - 2) / (\|H\| - 1)$.
- **Note**: When $\mathcal{H}$ contains a graph with exactly one edge, such as
  $H = K_2$ (`⊤ : SimpleGraph (Fin 2)`), $H$ is non-empty ($\|K_2\| = 1$), the denominator
  $\|H\| - 1$ vanishes, and every $K_2$-free subgraph $G \subseteq K_{n, n}$ has zero edges, whereas
  $c n^{2 - \gamma} > 0$ for all $c > 0$, $n \ge 1$, and $\gamma \in \mathbb{R}$. As in the cited
  survey statement (Füredi and Simonovits, Theorem 2.26), the deletion bound requires each
  $H \in \mathcal{H}$ to have at least two edges (`2 ≤ #H.edgeFinset`).
- **Counterexample in Lean**:
  `Papers.arxiv_2401_11296.not_exists_bipartite_free_card_edgeFinset_ge_top_fin_two`
  (`Papers/arxiv_2401_11296/Deletion.lean`).
- **Formalized statement**:
  `Papers.arxiv_2401_11296.exists_bipartite_free_card_edgeFinset_ge` (along with
  `exists_bipartite_free_pair_card_edgeFinset_ge` and
  `exists_bipartiteInducedExtremalNumber_ge_of_deletionGamma`) assumes `2 ≤ #(H i).edgeFinset`. In
  the proof of Theorem 1 (, line 491), the lemma is applied to $K_{t, t}$ with
  $t \ge 2d - 1 \ge 3$ ($\|K_{t, t}\| = t^2 \ge 9$) and $W(k, d, r)$ with $r + 2 \le d \le k$
  ($\|W(k, d, r)\| \ge 2$), both of which satisfy `2 ≤ #H.edgeFinset`.

### 2. Dense Bipartite Hedgehog Embedding (, Proposition 1, Section 3, lines 294–298)

- **Source statement (`arXiv:2401.11296v2`, lines 294–298)**: Let $k, d, t, s$ be positive integers
  with $d \le k$. For every $\eta > 0$ there exist $\xi, \kappa, n_0 > 0$ such that every
  $K_{t, t}$-free bipartite graph $G = (A, B; E)$ with $|B| \ge n_0$, $|A| \le \xi |B|^{s / d}$,
  $\|G\| \ge \xi \eta |B|^{(d + s - 1) / d}$, and $\deg_G(b) \le \kappa |A|$ for all $b \in B$
  contains an induced copy of the hedgehog $H(k, d, s)$ with body in $A$.
- **Note**: At $d = 1$, the proof's application of the $d$-uniform Hypergraph
  Removal Lemma (stated for $d \ge 2$ on lines 220–222) is unavailable, and the exponent in
  $\|G\| \ge \xi \eta |B|^{(d + s - 1) / d}$ equals $s / 1 = s$, matching the exponent in
  $|A| \le \xi |B|^{s / 1}$. For $(k, d, t, s, \eta) = (2, 1, 2, 2, 1/2)$ and arbitrary
  $\xi, \kappa > 0$ and $n_0$, choosing sufficiently large $n \ge n_0$ and $m = \lfloor \xi n^2 \rfloor$
  and connecting each left vertex $i \in [m]$ solely to $i \bmod n \in [n]$ produces a
  $K_{2, 2}$-free bipartite graph satisfying $|B| \ge n_0$, $|A| \le \xi |B|^2$,
  $\|G\| = m \ge (\xi / 2) |B|^2$, and $\deg_G(b) \le \lfloor m / n \rfloor + 1 \le \kappa m$ for
  all $b \in B$, while every vertex in $A$ has degree $1$ and therefore cannot belong to the body of
  any copy of $H(2, 1, 2)$ (where each body vertex has degree $s = 2$).
- **Counterexample in Lean**:
  `Papers.arxiv_2401_11296.exists_counterexample_prop_d_eq_one`
  (`Papers/arxiv_2401_11296/HedgehogProposition.lean`).
- **Formalized statement**:
  `Papers.arxiv_2401_11296.exists_hedgehog_sideRespectingInducedCopy_of_bipartite_dense` and
  `Papers.arxiv_2401_11296.exists_hedgehog_inducedCopy_of_bipartite_dense` strengthen $d \ge 1$ to
  $2 \le d$. In Theorem 1 (, line 423), Proposition 1 is invoked under
  $r + 2 \le d$, which ensures $2 \le d$.

## Source & Attribution

- **Title**: *Induced Tur\'an problem in bipartite graphs*
- **Author(s)**: Maria Axenovich, Jakob Zimmermann
- **Copyright**: Copyright © 2024 Maria Axenovich, Jakob Zimmermann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11296 (`arXiv:2401.11296v2`, formalized revision `arXiv:2401.11296v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, preliminary lemma, structural embedding property, proposition, main theorem, and
corollary in the compiled paper is formalized inside `namespace Papers.arxiv_2401_11296` on
`Mathlib` and `TauCeti` graph, set-family, and uniform-hypergraph carriers (`SimpleGraph`,
`SimpleGraph.extremalNumber`, `SimpleGraph.IsBipartiteWith`, `Finset.vcDim`, `Finset.Shatters`,
`TauCeti.UniformHypergraph`). All declarations are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorem axioms or unproved conjecture
hypotheses. Two minor boundary-hypothesis repairs in intermediate lemmas (`2 ≤ #H.edgeFinset` in the
probabilistic deletion lemma  and `2 ≤ d` in Proposition 1 ),
together with formal counterexamples to the unamended boundary cases, are documented in
`## Formalization Notes`.

## Module Map & Source Correspondence

| Module | Source Reference (`arXiv:2401.11296v2`) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2401_11296.lean` | Whole paper | Top-level umbrella exporting all modules of `Papers.arxiv_2401_11296`. |
| `Papers/arxiv_2401_11296/ExtremalDefs.lean` | Sec. 1–2 (lines 95–100, 178–180, 238) | `finChromaticNumber`, `hostExtremalNumber`, `hostInducedExtremalNumber`, `inducedExtremalNumber`, `bipartiteInducedExtremalNumber`, `IsRatioAlmostRegular`, `deletionGamma`, and `cliqueFinsets`. |
| `Papers/arxiv_2401_11296/BipartiteDefs.lean` | Sec. 1–2 (lines 105, 161–174) | `bipartiteRightNeighbors`, `bipartiteLeftNeighbors`, `bipartiteSubgraph`, `HasBipartiteCopy`, `HasSideRespectingInducedCopy`, `HasInducedCopyWithBodyInLeft`, `hedgehogGraph`, `augmentedHedgehogGraph`, `powersetIncidenceGraph`, `bipartiteVCDimLeft`, and `bipartiteVCDimRight`. |
| `Papers/arxiv_2401_11296/Preliminaries.lean` | Sec. 2 (lines 220–227, ) | `d`-uniform Hypergraph Removal Lemma (`exists_card_cliqueFinsets_ge_of_removal`) and asymmetric Kővári–Sós–Turán bounds (`card_edgeFinset_le_kst_bipartite`, `card_edgeFinset_le_kst_of_free`). |
| `Papers/arxiv_2401_11296/InducedExtremal.lean` | Sec. 2 (lines 184–213, ) | Lemma 1 parts 1–3 reducing `ex(n, {F, H-ind})` asymptotically or within factor `2` to `ex(n, F)` or `ex(n, H)` outside the bipartite / induced-biclique regimes. |
| `Papers/arxiv_2401_11296/ReductionHelpers.lean` | Sec. 2 (lines 229–234) | Crossing-edge averaging, density maximizer, and degree-peeling helpers for almost-regularization. |
| `Papers/arxiv_2401_11296/Reduction.lean` | Sec. 2 (lines 231–234, ) | Jiang–Seiver / Erdős–Simonovits induced almost-regularization (`exists_induced_ratioAlmostRegular_of_card_edgeFinset_ge`) and crossing bipartite specialization (`exists_bipartiteSubgraph_ratioAlmostRegular_of_card_edgeFinset_ge`). |
| `Papers/arxiv_2401_11296/Deletion.lean` | Sec. 2 (lines 237–239, ) | Probabilistic deletion-method lower bounds (`exists_bipartite_free_card_edgeFinset_ge`, `exists_bipartiteInducedExtremalNumber_ge_of_deletionGamma`) and `K_2` sharpness counterexample (`not_exists_bipartite_free_card_edgeFinset_ge_top_fin_two`). |
| `Papers/arxiv_2401_11296/HedgehogProperties.lean` | Sec. 2 (lines 245–284, ) | Lemma 6 parts 1–3: bounded-degree bipartite embeddings into `H(k, d, d - r - 1)` and `W(k, d, r)`, powerset incidence embedding into `W(k, d, d - 2)`, and pairwise codegree criterion for induced hedgehogs. |
| `Papers/arxiv_2401_11296/HedgehogPropositionHelpers.lean` | Sec. 3 (lines 302–360) | Exact-neighborhood hedgehog embedding, star counting, and red `q`-clique elimination (`red_cliqueFinsets_eq_empty`). |
| `Papers/arxiv_2401_11296/HedgehogProposition.lean` | Sec. 3 (lines 294–401, ) | Proposition 1 (`exists_hedgehog_sideRespectingInducedCopy_of_bipartite_dense`, `exists_hedgehog_inducedCopy_of_bipartite_dense`) for `2 ≤ d ≤ k` and `d = 1` counterexample (`exists_counterexample_prop_d_eq_one`). |
| `Papers/arxiv_2401_11296/MainTheoremHelpers.lean` | Sec. 3 (lines 426–491) | Claim 1 core extraction (`exists_completeBipartite_subset_of_dense`), Claims 2–3 high-degree vertex pruning (`exists_good_bipartite_for_prop`), `W(k, d, r)` gluing, and `γ(W(k, d, r))` asymptotics. |
| `Papers/arxiv_2401_11296/MainTheorem.lean` | Sec. 1 & 3 (lines 115–121, 406–491, ) | Theorem 1 dichotomy (`exists_isContained_completeBipartite_or_induced_augmentedHedgehog`), `o(n ^ (2 - 1 / d))` upper bound (`bipartiteInducedExtremalNumber_augmentedHedgehogGraph_isLittleO`), and `Ω(n ^ (2 - 1 / d - δ))` lower bounds (`exists_bipartiteInducedExtremalNumber_augmentedHedgehogGraph_ge`, `isBigO_bipartiteInducedExtremalNumber_augmentedHedgehogGraph`). |
| `Papers/arxiv_2401_11296/Corollaries.lean` | Sec. 1 & 3 (lines 128–137, 495–513, , ) | Theorem 2 Sudakov–Tomon (`extremalNumber_isLittleO_of_bipartite_degree_le`, `extremalNumber_isLittleO_of_isBipartiteWith_degree_le`) and Theorem 3 Janzer–Pohoata (`exists_card_edgeFinset_lt_of_bipartiteVCDim_le`, `card_edgeFinset_isLittleO_of_bipartiteVCDim_le_half`, `card_edgeFinset_isLittleO_of_bipartiteVCDim_le`). |
