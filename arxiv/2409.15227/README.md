# Acyclotopes and Tocyclotopes (`arXiv:2409.15227v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eleon Bach, Matthias Beck, and Sophie Rehberg, *Acyclotopes and
Tocyclotopes* (`arXiv:2409.15227v2`; manuscript title: *Acyclotopes, Tocyclotopes, and their
Ehrhart Polynomials*).

## Source & Attribution

- **Title**: *Acyclotopes and Tocyclotopes* (v2 manuscript title: *Acyclotopes, Tocyclotopes, and their Ehrhart Polynomials*)
- **Author(s)**: Eleon Bach, Matthias Beck, Sophie Rehberg
- **Copyright**: Copyright © 2026 Eleon Bach, Matthias Beck, Sophie Rehberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.15227 (`arXiv:2409.15227`, formalized from `arXiv:2409.15227v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All original definitions, constructions, lemmas, propositions, theorems, corollaries, examples,
and mathematical remarks in Sections 1–6 of `arXiv:2409.15227v2` are formalized in Lean 4 inside
`namespace Papers.arxiv_2409_15227` **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiom extensions and no open-conjecture
hypotheses. Cited external background statements serving as expository context in the paper
(Steinitz's $3$-polytope realization theorem in Section 4, McMullen's derived-zonotope face
structure theorem in Sections 1 and 6, and Greene–Zaslavsky's arrangement region/face
correspondences in Sections 1, 3, and 6) are not independently reproved or assumed as axioms;
instead, the formalization takes origin-interior convex $3$-polytopes directly in Section 4 and
proves the Ehrhart, matroidal, flow-space, and planar-orientation theorems unconditionally:

- **Section 1 (Introduction)**: Stanley's zonotope Ehrhart theorem (Theorem 1.1), graphic
  acyclotopes (Stanley's forest-counting Ehrhart polynomial), classical root systems
  $A_{n-1}, B_n, C_n, D_n$, Coxeter permutahedra, and Zaslavsky's centrally symmetric signed
  acyclotope homothety.
- **Section 2 (Acyclotopes for Signed Graphs)**: Subgraph incidence matrices, vertex switching,
  full-rank criterion, Zaslavsky's signed graphic matroid dictionary (Proposition 2.1), signed
  acyclotope Ehrhart polynomial (Theorem 2.2), and relative-volume formula (Lemma 2.3).
- **Section 3 (Tocyclotopes and the Flow Space)**: Integral network matrices, cographic
  tocyclotopes $\mathcal{Z}(\mathbf{A}_G^\triangle)$, Ehrhart formula (Theorem 3.1), the $K_4$
  ($3$-permutahedron) example, and the flow-space bijection (Lemma 3.2). A minor discrepancy in the
  Section 1 preview of Theorem 3.1 (dual forest size $m - k$ versus $k$, already corrected to $k$
  in Theorem 3.1 itself in v2) is documented with a formal witness on $K_4$ in
  [Formalization Notes](#formalization-notes).
- **Section 4 (Steinitz Graphs and Triple Duality)**: Cellular boundary maps $\partial_1, \partial_2$
  for origin-interior convex $3$-polytopes, Euler's formula, polar face duality, cographic–graphic
  matroid isomorphism, Lemma 4.1, the flow-space bijection (Lemma 4.2), and Steinitz planar
  duality between totally cyclic and acyclic biorientations.
- **Section 5 (Lattice Gale Zonotopes)**: Lattice Gale duals, Ehrhart polynomial (Theorem 5.1),
  double lattice Gale duality (Remark 5.2), regular / totally unimodular specialization
  (Corollary 5.3), Smith normal form lattice indices, Gale duality for lattices (Lemma 5.4), and
  minor-gcd duality (Corollary 5.6). A missing primitivity hypothesis ($g(\mathbf{A}) = 1$) in
  Remark 5.2 is documented with an explicit counterexample and repaired factorization in
  [Formalization Notes](#formalization-notes).
- **Section 6 (Tocyclotopes for Signed Graphs)**: Binet matrices, Appa–Kotnyek's integrality
  criterion (Lemma 6.1), existence of connected integral bases, signed flow-space bijection
  (Lemma 6.2), Ehrhart polynomial of the signed tocyclotope (Theorem 6.3), dual column
  independence and minor-gcd duality (Corollary 6.4), spanning minor-gcd formula (Lemma 6.5), and
  connected-component product decompositions.

## Module Map

| File | Scope | Key Declarations (`Papers.arxiv_2409_15227.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2409_15227.lean` | Paper umbrella module | Re-exports all 13 modules below |
| [`Papers/arxiv_2409_15227/PolytopeSkeleton.lean`](Papers/arxiv_2409_15227/PolytopeSkeleton.lean) | §4 Polytope $1$-skeleton & polar face maps | `Face₀`, `Face₁`, `Face₂`, `polytopeGraph`, `dualEdgeEquiv` |
| [`Papers/arxiv_2409_15227/PolytopeEuler.lean`](Papers/arxiv_2409_15227/PolytopeEuler.lean) | §4 Vertex $2$-regularity & interior cones | `exists_unique_two_edges_and_cone_of_dim_two`, `Face₂.exists_unique_two_edges_and_cone` |
| [`Papers/arxiv_2409_15227/EulerFormula.lean`](Papers/arxiv_2409_15227/EulerFormula.lean) | §4 Euler's polyhedral formula | `card_face₂_eq` |
| [`Papers/arxiv_2409_15227/SteinitzDuality.lean`](Papers/arxiv_2409_15227/SteinitzDuality.lean) | §4 Cellular $\partial_1, \partial_2$, matroid duality, Lemmas 4.1–4.2 | `boundary₁`, `boundary₂`, `cycleMatroid_polytopeGraph_polar`, `ncard_polar_forest_of_card_eq_compl_spanning`, `regularTetrahedron` |
| [`Papers/arxiv_2409_15227/CographicTocyclotope.lean`](Papers/arxiv_2409_15227/CographicTocyclotope.lean) | §1 Theorem 1.1, §3 network matrices & Theorem 3.1 | `stanley_zonotope_ehrhart`, `cographicMatrix`, `cographicTocyclotope`, `ehrCount_cographicTocyclotope` |
| [`Papers/arxiv_2409_15227/CographicFlowSpace.lean`](Papers/arxiv_2409_15227/CographicFlowSpace.lean) | §3 $K_4$ example & Lemma 3.2, §1 graphic acyclotope | `k4_dual_forest_card_counterexample`, `flowSpaceEquiv`, `ehrCount_graphicAcyclotope` |
| [`Papers/arxiv_2409_15227/SignedAcyclotopeRoots.lean`](Papers/arxiv_2409_15227/SignedAcyclotopeRoots.lean) | §1 Root systems & Zaslavsky homothety, §4 orientation duality | `typeARoots`, `coxeterPermutahedron`, `symmetricSignedAcyclotope`, `totallyCyclicEquivPolarAcyclic` |
| [`Papers/arxiv_2409_15227/LatticeGaleZonotope.lean`](Papers/arxiv_2409_15227/LatticeGaleZonotope.lean) | §5 Lattice Gale duality, Theorem 5.1, Remark 5.2, Corollaries 5.3 & 5.6, Lemma 5.4 | `IsLatticeGaleDual`, `latticeGaleQuotientEquiv`, `submatrixMinorGcd_dual_mul`, `ehrCount_latticeGaleZonotope`, `double_latticeGaleDual_factor`, `double_latticeGaleDual`, `double_latticeGaleDual_counterexample` |
| [`Papers/arxiv_2409_15227/BinetMatrix.lean`](Papers/arxiv_2409_15227/BinetMatrix.lean) | §6.1 Binet matrices & signed tocyclotope def | `basisIncidenceMatrix`, `IsIntegralBinet`, `intBinetMatrix`, `signedDualMatrix`, `signedTocyclotope` |
| [`Papers/arxiv_2409_15227/SignedDualFlow.lean`](Papers/arxiv_2409_15227/SignedDualFlow.lean) | §6.1 Lemma 6.2 & §6.2 component product decompositions | `isLatticeGaleDual_signedDualMatrix_transpose`, `signedFlowSpaceEquiv`, `ehrCount_signedTocyclotope_compUnionEdges` |
| [`Papers/arxiv_2409_15227/SignedAcyclotope.lean`](Papers/arxiv_2409_15227/SignedAcyclotope.lean) | §2 Proposition 2.1, Theorem 2.2, Lemma 2.3 | `signedIndependence_prop`, `signedAcyclotope`, `signedPseudoForest_relVol_and_card`, `signedAcyclotopeEhrPoly`, `signedAcyclotope_witness` |
| [`Papers/arxiv_2409_15227/BinetIntegrality.lean`](Papers/arxiv_2409_15227/BinetIntegrality.lean) | §6.1 Appa–Kotnyek Lemma 6.1 & connected basis existence | `isIntegralBinet_iff_halfedge_or_connected`, `exists_connected_isIntegralBinet` |
| [`Papers/arxiv_2409_15227/SignedTocyclotope.lean`](Papers/arxiv_2409_15227/SignedTocyclotope.lean) | §6.2 Theorem 6.3, Corollary 6.4, Lemma 6.5, witnesses | `minPseudoForestCompCount`, `submatrixMinorGcd_signedDualMatrix_eq_div`, `spanningMinorGcd_incidenceMatrix_eq`, `ehrCount_signedTocyclotope`, `signedTocyclotope_halfedge_witness`, `signedTocyclotope_noHalfedge_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2409_15227
lake exe axioms --module Papers.arxiv_2409_15227
```

## Formalization Notes

This section records mathematical notes and minor discrepancies encountered while formalizing
Eleon Bach, Matthias Beck, and Sophie Rehberg, *Acyclotopes and Tocyclotopes*
(`arXiv:2409.15227v2`).

### 1. Dual forest size in Section 1 preview of Theorem 3.1

- **Source location**: `arXiv:2409.15227v2`, Section 1 (*Introduction*), preview restatement of
  Theorem 3.1 (note that the full statement of Theorem 3.1 in Section 3, *Tocyclotopes and the
  Flow Space*, already states size $k$ for dual forests).
- **Source statement**: In the Section 1 introduction preview of Theorem 3.1, for a simple
  connected graph $G = (V, E)$ with $m = |E|$ edges, the coefficient $d_k$ of $t^k$ in
  $\mathrm{ehr}_{\mathcal{Z}(\mathbf{A}_G^\triangle)}(t) = \sum_{k=0}^{m-n+1} d_k\, t^k$ is
  stated as:
  > "where the coefficient $d_k$ equals the number of complements of spanning sets in $G$ of
  > size $k$, which equals the number of forests of size $m - k$ in $G^{\Delta}$."
- **Clarification**: For a planar graph $G$ with planar dual $G^\Delta$, cographic–graphic matroid
  duality gives $M^*(G) \cong M(G^\Delta)$ under the natural edge bijection between $E(G)$ and
  $E(G^\Delta)$. Consequently, independent sets of $M^*(G)$ of size $k$—equivalently, complements
  of spanning sets of $G$ of size $k$—correspond to independent sets (edge-forests) of size $k$ in
  $G^\Delta$ (matching Theorem 3.1 in Section 3), rather than size $m - k$. (Indeed, the spanning
  sets $S = E \setminus J$ themselves have size $m - k$, whereas their complements $J$ have size
  $k$.)
- **Formal witness**: On the self-dual simple connected graph $K_4 \cong K_4^\Delta$
  ($|V| = 4$, $m = |E| = 6$) at $k = 1$, `Papers.arxiv_2409_15227.k4_dual_forest_card_counterexample`
  in `Papers/arxiv_2409_15227/CographicFlowSpace.lean` establishes under all standing hypotheses of
  Section 3 that:
  - `(spanningComplementOfCard k4Graph 1).card = 6`, matching the linear coefficient $d_1 = 6$ in
    the Section 3 $K_4$ example (formalized as `completeGraph_four_tocyclotope_ehrCount`);
  - `(forestSubsetsOfCard k4Graph 1).card = 6`; whereas
  - `(forestSubsetsOfCard k4Graph (6 - 1)).card = 0 ≠ 6` (every forest on $4$ vertices has at most
    $3$ edges).
- **Formalized statements**:
  - `Papers.arxiv_2409_15227.ehrCount_cographicTocyclotope`
    (`Papers/arxiv_2409_15227/CographicTocyclotope.lean`) proves
    $\mathrm{ehr}_{\mathcal{Z}(\mathbf{A}_G^\triangle)}(t) = \sum_{k=0}^{|E|-|V|+1} d_k\, t^k$
    with $d_k = |\text{spanning complements of size } k| = |\text{spanning sets of size } m - k|$.
  - `Papers.arxiv_2409_15227.ncard_polar_forest_of_card_eq_compl_spanning`
    (`Papers/arxiv_2409_15227/SteinitzDuality.lean`) proves the planar dual correspondence for the
    $1$-skeleton of any origin-interior convex $3$-polytope $P \subset \mathbb{R}^3$ and its polar
    $P^\circ$: the number of edge-forests of size $k$ in the polar $1$-skeleton equals the number
    of spanning-set complements of size $k$ in the primal $1$-skeleton.

### 2. Double lattice Gale duality in Section 5, Remark 5.2

- **Source location**: `arXiv:2409.15227v2`, Section 5 (*Lattice Gale Zonotopes*), Remark 5.2.
- **Source statement**: For a full-rank integer matrix $\mathbf{A} \in \mathbb{Z}^{n \times m}$
  with lattice Gale dual $\mathbf{D} \in \mathbb{Z}^{m \times (m - n)}$, Remark 5.2 states:
  > "Note that every full rank integer matrix $\mathbf{A}$ can be seen as a lattice Gale dual.
  > Moreover, the resulting matrix, after applying the lattice Gale dual construction twice, is
  > unimodularly equivalent to the original matrix."
- **Clarification**: Every lattice Gale dual $\mathbf{E}$ of $\mathbf{D}^T$ satisfies
  $\mathrm{col}(\mathbf{E}) = \ker(\mathbf{D}^T) \cap \mathbb{Z}^m =
  \mathrm{span}_{\mathbb{R}}(\mathbf{A}^T) \cap \mathbb{Z}^m$, which is the integer saturation of
  the row lattice of $\mathbf{A}$. Consequently, $\mathbf{E}^T$ has maximal-minor greatest common
  divisor $g(\mathbf{E}^T) = 1$ and $\mathbf{A} = \mathbf{B}\mathbf{E}^T$ for an integer matrix
  $\mathbf{B} \in \mathbb{Z}^{n \times n}$ with $|\det \mathbf{B}| = g(\mathbf{A})$. Thus
  $\mathbf{E}^T$ is unimodularly equivalent to $\mathbf{A}$ if and only if $\mathbf{A}$ is
  primitive ($g(\mathbf{A}) = 1$).
- **Formal witness**: On $\mathbf{A} = \begin{pmatrix} 2 & 0 \end{pmatrix} \in
  \mathbb{Z}^{1 \times 2}$ (full rank $1$), `Papers.arxiv_2409_15227.double_latticeGaleDual_counterexample`
  in `Papers/arxiv_2409_15227/LatticeGaleZonotope.lean` constructs successive lattice Gale duals
  $\mathbf{D} = (0, 1)^T$ and $\mathbf{E} = (1, 0)^T$ satisfying all standing hypotheses of
  Section 5 and proves that there exist no $\mathbf{U} \in \mathrm{GL}_1(\mathbb{Z})$ and
  $\mathbf{V} \in \mathrm{GL}_2(\mathbb{Z})$ with $\mathbf{E}^T = \mathbf{U}\mathbf{A}\mathbf{V}$
  (since $g(\mathbf{E}^T) = 1 \neq 2 = g(\mathbf{A})$).
- **Formalized statements**:
  - `Papers.arxiv_2409_15227.double_latticeGaleDual_factor`
    (`Papers/arxiv_2409_15227/LatticeGaleZonotope.lean`) proves the general lattice-saturation
    factorization $\mathbf{A} = \mathbf{B}\mathbf{E}^T$ with $|\det \mathbf{B}| = g(\mathbf{A})$
    without extra hypotheses on $g(\mathbf{A})$.
  - `Papers.arxiv_2409_15227.double_latticeGaleDual`
    (`Papers/arxiv_2409_15227/LatticeGaleZonotope.lean`) proves left unimodular equivalence
    $\mathbf{E}^T = \mathbf{U}\mathbf{A}$ under the sharp hypothesis `A.minorGcd = 1` (and
    `double_latticeGaleDual_of_isTotallyUnimodular` deduces the totally unimodular case).
