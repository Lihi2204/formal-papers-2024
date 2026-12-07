# The minimum orientable genus of the repeated Cartesian product of graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marietta Galea and John Baptist Gauci, *"The minimum orientable genus of the repeated Cartesian product of graphs"* (`arXiv:2405.05368v2`, `GaleaGauci-final-arxiv.tex`).

## Source & Attribution

- **Title**: *The minimum orientable genus of the repeated Cartesian product of graphs*
- **Author(s)**: Marietta Galea, John Baptist Gauci
- **Copyright**: Copyright © 2024 Marietta Galea, John Baptist Gauci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05368 (`arXiv:2405.05368v2`, version `arXiv:2405.05368v2`, submitted 2024-05-08); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries compiled in `GaleaGauci-final-arxiv.tex` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

A small number of compiled statements contain wording or parameter discrepancies documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes). In addition, Section 4 Lemma `cor:genusRepK2r2rP2s` holds as stated for all $s \ge 1$ (`CubePathGenus.lean`), where the boundary case $s = 1$ ($P_2 = K_2$) is proved directly by handle-link splicing on `pathGraph 2` rather than reducing to the simple cycle `cycleGraph 2` (which has 1 edge rather than 2 parallel edges; see `sharpness_cubeCycle_s_eq_one` in `ErrataCounterexamples.lean`). Standard non-degeneracy hypotheses (`Nonempty` vertex sets, graph connectedness, `Nonempty G.Dart`, and positive index bounds $i, r, j, s, m_\alpha \ge 1$) are stated explicitly in the Lean theorems.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2405_05368.lean` | Top-level module exporting all paper modules. |
| `Papers/arxiv_2405_05368/SurfaceDefs.lean` | Section 1 topological surface definitions (disks, half-disks, 2-manifolds, compact surfaces, connected sums, handle/crosscap addition, and closed surface models $S_g, N_k$). |
| `Papers/arxiv_2405_05368/Basic.lean` | Repeated Cartesian product graphs (`repCube`, `repCycle`, `repPath`, `repEvenPath`), vertex/edge formulas, Sabidussi's `isBipartite_boxProd_iff`, Euler's formula (`euler_formula`), and bipartite quadrilateral genus (`graphGenus_eq_of_isQuadRotation`). |
| `Papers/arxiv_2405_05368/RingelWhite.lean` | Ringel's quadrilateral rotation system `ringelRot` on $K_{2r,2r}$ ($r \ge 1$), genus $(r-1)^2$ (`rotationGenus_ringelRot`, `graphGenus_completeBipartiteGraph_two_mul`), and White's vertex-exact face partition (`whitePart`, `whitePartition_spec`). |
| `Papers/arxiv_2405_05368/HandleSurgery.lean` | `HasQuadEmbedding`, `VertexExactFaces`, graph isomorphism transport, multi-anchor splicing `multiSplicePerm`, and four-edge handle surgery `additionalQuadFaces`. |
| `Papers/arxiv_2405_05368/LinkSplice.lean` | Unified White–Pisanski handle-link splicing `linkSpliceRot` on `G □ H`, face-degree preservation, and alternating half-handle / untouched face extraction. |
| `Papers/arxiv_2405_05368/CubeCycleGenus.lean` | Section 3 inductive $2r$-partitioned embedding of $Q_i^{(2r)}$, genus of $Q_i^{(2r)} \square C_{2s}$ ($s \ge 2$), main theorem `graphGenus_repCube_boxProd_repCycle`, and the $G_j \square K_{2r,2r}$ corollary. |
| `Papers/arxiv_2405_05368/CubePathGenus.lean` | Section 4 genus of $Q_i^{(2r)} \square P_{2s}$ ($s \ge 1$) and main theorem `graphGenus_repCube_boxProd_repEvenPath`. |
| `Papers/arxiv_2405_05368/WhiteCyclesAndCubes.lean` | White (1970) repeated cycle-product genus (`graphGenus_repCycle`) and $t$-cube genus (`graphGenus_repCube_general`, `graphGenus_repCube`). |
| `Papers/arxiv_2405_05368/WhitePaths.lean` | White (1970) repeated path-product genus (`graphGenus_repPath`, `graphGenus_repEvenPath`) and hypercube genus (`graphGenus_hypercube`, `graphGenus_hypercube_nat`, `graphGenus_repCube_one`, `hypercubeIsoHypercubeGraph`, `graphGenus_hypercubeGraph`). |
| `Papers/arxiv_2405_05368/ErrataCounterexamples.lean` | Compiling counterexamples for the three source statement discrepancies, sharpness witnesses for API boundary conditions, and joint-hypothesis non-vacuity instantiations. |

## Formalization Notes

Statement discrepancies identified while formalizing Marietta Galea and John Baptist Gauci, *"The minimum orientable genus of the repeated Cartesian product of graphs"* (`arXiv:2405.05368v2`, `GaleaGauci-final-arxiv.tex`). Each item below is accompanied by a compiling counterexample on genuine graphs in `Papers/arxiv_2405_05368/ErrataCounterexamples.lean` and the corresponding repaired theorem.

### 1. Repeated-path notation in White's Proposition, Item 1 (Section 2, lines 218–221)

- **Source text (`GaleaGauci-final-arxiv.tex`, L218–221)**: Line 219 writes `Let $H_j =$ \reppath{j}`, where `\reppath{j}` is defined (L66) as $\Box_{\alpha=1}^j P_{2m_\alpha}$ (`repEvenPath`), whereas Section 1 (L184) defines $H_j = \Box_{\alpha=1}^j P_{m_\alpha}$ (`repPath`). Item 1 (L221) then gives
  $$g(H_j) = 1 + \frac{1}{4}\left(\prod_{k=1}^j m_k\right)\left(j - 2 - \sum_{k=1}^j \frac{1}{m_k}\right)$$
  for $j \ge 3$ and even $m_1, m_2, m_3$.
- **Discrepancy and counterexample**: Under $H_j = \Box_{\alpha=1}^j P_{2m_\alpha}$, taking $j = 3$ and $m_1 = m_2 = m_3 = 2$ yields $P_4 \square P_4 \square P_4$ ($64$ vertices and $144$ edges), which has orientable genus at least $5$, whereas the formula evaluates to $0$. Formalized in `erratum_whiteProp_repEvenPath` (`ErrataCounterexamples.lean`).
- **Repair**: The formula holds as intended for $H_j = \Box_{\alpha=1}^j P_{m_\alpha}$ (`repPath j m`) with $j \ge 3$, $m_\alpha \ge 1$ for all $\alpha$, and $m_1, m_2, m_3$ even (`graphGenus_repPath` in `WhitePaths.lean`), while for $\Box_{\alpha=1}^j P_{2m_\alpha}$ (`repEvenPath j m`, $j \ge 3$, $m_\alpha \ge 1$) the corresponding genus is $1 + 2^{j-3}\left(\prod_{k=1}^j m_k\right)\left(2j - 4 - \sum_{k=1}^j \frac{1}{m_k}\right)$ (`graphGenus_repEvenPath` in `WhitePaths.lean`).

### 2. Missing factor $r$ in White's Proposition, Item 3 (Section 2, line 223)

- **Source text (`GaleaGauci-final-arxiv.tex`, L223)**: States
  $$g\left(Q_j^{(r)}\right) = 1 + 2^{j-3} r^j (j - 4)$$
  for $r$ even and $j \ge 1$, or for $r \in \{1, 3\}$ and $j \ge 2$.
- **Discrepancy and counterexample**: The factor $(j - 4)$ omits $r$ and should read $(jr - 4)$ (matching White 1970). At $r = 2, j = 2$ ($Q_2^{(2)} = K_{2,2} \square K_{2,2}$), `graphGenus ≥ 1` whereas $1 + 2^{-1} \cdot 2^2 \cdot (2 - 4) = -3$; at $r = 4, j = 1$ ($Q_1^{(4)} = K_{4,4}$), `graphGenus = 1` whereas $1 + 2^{-2} \cdot 4^1 \cdot (1 - 4) = -2$. Formalized in `erratum_whiteProp_repCube_missing_r` and `erratum_whiteProp_repCube_K44` (`ErrataCounterexamples.lean`). (For even $r$, positivity $r \ge 1$ is also required since $Q_1^{(0)} = K_{0,0}$ is empty of genus $0$; see `sharpness_repCube_r_zero`.)
- **Repair**: With $(jr - 4)$ and $r \ge 1$, the formula holds for all even $r \ge 2$ with $j \ge 1$ and all $r \ge 1$ with $j \ge 2$ (`graphGenus_repCube_general` and `graphGenus_repCube` in `WhiteCyclesAndCubes.lean`).

### 3. Universal vs. existential phrasing in White's partition of $K_{2r,2r}$ (Section 2, lines 234–236)

- **Source text (`GaleaGauci-final-arxiv.tex`, L234–236)**: States *"For a quadrilateral embedding of $K_{2r,2r}$, the set of $2r^2$ quadrilateral faces may be partitioned into $2r$ subsets of $r$ faces each so that each subset of $r$ faces contains all $4r$ vertices of the graph."*
- **Discrepancy and counterexample**: If read universally over every quadrilateral embedding of $K_{2r,2r}$, the statement fails at $r = 2$ ($K_{4,4}$): `badK44Rot` (`ErrataCounterexamples.lean`) is an explicit quadrilateral rotation system on $K_{4,4}$ with $8$ faces in which every pair of faces shares at least one vertex (`erratum_whitePartition_universal_K44`), so no two faces are vertex-disjoint.
- **Repair**: Existentially, for every $r \ge 1$, Ringel's quadrilateral embedding `ringelRot r` of $K_{2r,2r}$ admits such a partition `whitePart r` into $2r$ disjoint subsets of $r$ mutually vertex-disjoint quadrilateral faces covering all $4r$ vertices (`whitePartition_spec` in `RingelWhite.lean`).
