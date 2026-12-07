# Formalization of `arxiv-2408.16512`: Generating Maps on Oriented Surfaces Using the Homomorphism Principle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`sorry`-free Lean 4 formalization of the mathematical theory, isomorphism-rejection algorithms, and
concrete benchmarks of Gunnar Brinkmann, *Generating maps on oriented surfaces using the
homomorphism principle* (`arXiv:2408.16512`, published in *Discrete & Computational Geometry*,
DOI: `10.1007/s00454-025-00734-5`; staged source the source archive dated
`2025-05-07` without an arXiv `vN` suffix in `NOTICE`), exported via
`Papers/arxiv_2408_16512.lean` inside `namespace Papers.arxiv_2408_16512` and verified under
standard Lean axioms.

## Formalization Notes

Source version: Gunnar Brinkmann, *Generating Maps on Oriented Surfaces Using the Homomorphism
Principle*, `arXiv:2408.16512` (staged LaTeX source
`generate_maps_snstyle.tex`, publication date `2025-05-07`,
DOI: `10.1007/s00454-025-00734-5`; staged `NOTICE` carries no arXiv `vN` suffix).

### Item 1: Preimage vs. Image Vertex Saturation for Pushed Map Prefixes

1. **Exact source location** (`arXiv:2408.16512`,
   `generate_maps_snstyle.tex`, Section 3, lines 524–525, with
   Definition 1, at lines 241–242):
   - Line 242 defines the graph-automorphism pushforward $\phi(M) = (V, E, s')$ by
     $$s'(e) = \phi(s(\phi^{-1}(e))).$$
   - Lines 524–525 state: *"For $n' \le n$ the parts $s_{\phi(M)}(1) s_{\phi(M)}(2) \dots
     s_{\phi(M)}(n')$ and $s^{-1}_{\phi(M)}(1) s^{-1}_{\phi(M)}(2) \dots s^{-1}_{\phi(M)}(n')$ can
     be computed as soon as all edges incident to $\phi(1), \dots, \phi(n')$ are embedded."*

2. **Mathematical explanation of the statement discrepancy**:
   Under $s'([v, w]) = \phi(s([\phi^{-1}(v), \phi^{-1}(w)]))$, the cyclic order of $\phi(M)$ around
   vertex $i$ is transported from the cyclic order of $M$ around the **preimage** vertex
   $\phi^{-1}(i)$ rather than the image vertex $\phi(i)$. Whenever $\phi \in \mathrm{Aut}(G)$ has
   order at least $3$ ($\phi \ne \phi^{-1}$), saturating all edges incident to $1, \dots, n'$ and
   $\phi(1), \dots, \phi(n')$ in a partial subgraph $G_0 \le G$ need not saturate all edges
   incident to $\phi^{-1}(1), \dots, \phi^{-1}(n')$:
   - Take $G = K_5$ on $\mathrm{Fin}\ 5 = \{0, 1, 2, 3, 4\}$, the $3$-cycle automorphism
     $\phi = (0\;1\;2)$ ($0 \mapsto 1 \mapsto 2 \mapsto 0$, fixing $3$ and $4$), cutoff $k = 1$
     (corresponding to $n' = 1$, i.e., vertex $0$), and the connected spanning subgraph
     $G_0 = K_5 \setminus \{\{2, 4\}\}$.
   - Every $K_5$-edge incident to $0$ and every $K_5$-edge incident to $\phi(0) = 1$ is already
     present in $G_0$. However, $\phi^{-1}(0) = 2$ is missing the edge $\{2, 4\}$.
   - Extending a partial rotation system $R_0$ on $G_0$ having cyclic order $(0, 1, 3)$ at vertex
     $2$ by inserting $\{2, 4\}$ either as $(0, 4, 1, 3)$ ($R_1$) or as $(0, 1, 4, 3)$ ($R_2$)
     produces two completions of $R_0$ with
     $$s_{\phi(R_1)}(0) = [1, 4, 2, 3] \ne [1, 2, 4, 3] = s_{\phi(R_2)}(0),$$
     $$s^{-1}_{\phi(R_1)}(0) = [1, 3, 2, 4] \ne [1, 3, 4, 2] = s^{-1}_{\phi(R_2)}(0),$$
     and distinct $k = 1$ prefix map strings $[1, 3, 2, 4] \ne [1, 2, 4, 3]$.
   - This notational swap between $\phi$ and $\phi^{-1}$ does not affect the correctness of the
     overall orderly-generation algorithm because inversion $\phi \mapsto \phi^{-1}$ is a bijection
     on $\mathrm{Aut}(G)$: literal saturation at $\phi(i)$ uniquely determines the $k$-prefixes of
     $\phi^{-1}(M)$, and for involutions ($\phi^2 = 1$, such as the unique nontrivial automorphism
     in Figure 1), $\phi^{-1}(i) = \phi(i)$.

3. **Compiling Lean counterexample**:
   `Papers.arxiv_2408_16512.exists_prefixMapString_mapRotationScheme_ne_of_image_saturated` in
   `Papers/arxiv_2408_16512/PrefixPruning.lean` constructs $(K_5, G_0, \phi, R_0, R_1, R_2)$
   satisfying connectedness of $K_5$ and $G_0$, $G_0 \le K_5$, full $K_5$-incidence saturation at
   $0$ and $\phi(0)$, and $R_1\big|_{G_0} = R_2\big|_{G_0} = R_0$, while showing disequality of
   `RotationScheme.vertexString (φ.mapRotationScheme R₁) 0` vs.
   `RotationScheme.vertexString (φ.mapRotationScheme R₂) 0`, their orientation reversals, and
   `RotationScheme.prefixMapString (φ.mapRotationScheme R₁) 1` vs.
   `RotationScheme.prefixMapString (φ.mapRotationScheme R₂) 1`.

4. **Sharp amended theorems**:
   Proved in `Papers/arxiv_2408_16512/PrefixPruning.lean`:
   - `Papers.arxiv_2408_16512.RotationScheme.prefixOrientPresString_mapRotationScheme_eq_aut`,
     `Papers.arxiv_2408_16512.RotationScheme.prefixOrientRevString_mapRotationScheme_eq_aut`,
     `Papers.arxiv_2408_16512.RotationScheme.prefixMapString_mapRotationScheme_eq_aut`, and
     `Papers.arxiv_2408_16512.RotationScheme.prefixStrings_mapRotationScheme_congr_of_preimage_saturated`
     (preimage saturation at $\phi^{-1}(v)$ for $v < k$ uniquely determines all three $k$-prefixes
     of $\phi(M)$ directly from $R_0$).
   - `Papers.arxiv_2408_16512.RotationScheme.prefixStrings_symm_mapRotationScheme_congr_of_image_saturated`
     and `Papers.arxiv_2408_16512.RotationScheme.isCanonicalRep_iff_forall_symm_le` (literal
     image saturation at $\phi(v)$ for $v < k$ uniquely determines all three $k$-prefixes of
     $\phi^{-1}(M)$, which suffices for canonicity testing across $\mathrm{Aut}(G)$).
   - `Papers.arxiv_2408_16512.RotationScheme.prefixStrings_mapRotationScheme_congr_of_mul_self_eq_one`
     (for involutions $\phi^2 = 1$, literal image saturation at $\phi(v)$ uniquely determines all
     three $k$-prefixes of $\phi(M)$).

## Source & Attribution

- **Title**: *Generating Maps on Oriented Surfaces Using the Homomorphism Principle*
- **Author(s)**: Gunnar Brinkmann
- **Copyright**: Copyright © 2025 Gunnar Brinkmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16512 (`arXiv:2408.16512v1`); DOI: https://doi.org/10.1007/s00454-025-00734-5; *Discrete & Computational Geometry*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical vs. empirical census scope**: Every mathematical definition, enumerative formula,
  structural bound, parity obstruction, canonical-string characterization, orderly-generation
  bijection, partial-embedding prefix-pruning rule, and Section 6 testing-method equivalence in the
  paper is formalized and proved in full generality under standard Lean axioms (importing Whitney's
  $3$-connected planar map uniqueness theorem and Euler's inequality/parity for rotation systems
  from `PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk`), together with concrete verifications
  of the Figure 1 benchmark graph (order-$2$ automorphism group, $77\,396\,705\,280\,000$
  unoriented embeddings, and minimum-genus torus embedding), the complete $K_4$ map census, the
  Heawood torus triangulation of $K_7$, the one-face genus of $K_7 \setminus \{e\}$, $K_5$ quartic
  bounds, and a $10$-vertex asymmetric $4$-regular benchmark. Large multi-million and multi-billion
  census counts and CPU generation rates reported in Tables 2–7 and the caption of Figure 1 are
  empirical C program outputs rather than theorem statements.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2408_16512`:

- `Papers/arxiv_2408_16512/Defs.lean`: Combinatorial maps on `SimpleGraph V` via
  `SimpleGraph.RotationScheme`, graph-isomorphism pushforwards (`Iso.rotationSchemeEquiv`), angles
  (`RotationScheme.IsAngle`), facial dart orbits (`RotationScheme.Face`), orientable genus
  $g = 1 - (|V| - |E| + |F|) / 2$ (`RotationScheme.genus`, `RotationScheme.genus_rat_eq`),
  orientation-preserving and orientation-reversing map isomorphisms, mirror and map-isomorphism
  quotients (`UnorientedRotationScheme`, `MapIsoClass`), map automorphism subgroups, and the
  homomorphism principle across families of pairwise non-isomorphic underlying graphs
  (`homomorphismPrincipleEquiv`, `homomorphismPrincipleGenusEquiv`,
  `unorientedEquivMapIsoClassOfSubsingletonAut`).
- `Papers/arxiv_2408_16512/Enumeration.lean`: Single-cycle permutations on outgoing dart fibers,
  labeled ($\prod_v (\deg(v) - 1)!$) and mirror-unoriented ($\frac{1}{2} \prod_v (\deg(v) - 1)!$)
  embedding counts (stated for both `∃ v, 3 ≤ G.degree v` and `3 ≤ G.maxDegree`), $4$-regular map
  counts ($3 \cdot 6^{|V|-1}$ for asymmetric $4$-regular graphs) and realized-genus bound
  $\le (|V| + 3) / 2$, $3$-connected genus-$0$ map uniqueness, orientable edge-genus bounds and
  torus triangulation edge count $|E| = 3|V|$, and Euler-characteristic parity obstructions for
  one-face maps (including nonexistence of $8$-vertex cubic orientable one-face maps).
- `Papers/arxiv_2408_16512/CanonicalString.lean`: Local and global map strings ($s_M(v)$, $S_p(M)$,
  $S_r(M)$, $S(M)$), canonical string $S_{\mathrm{can}}(M)$ and its complete map-isomorphism
  invariance, canonical representatives (`RotationScheme.IsCanonicalRep`), universal canonicity for
  asymmetric graphs and $3$-connected planar maps, non-canonical embedding witness on $K_4$, and
  orderly generation bijections fixing three outgoing darts at a common vertex.
- `Papers/arxiv_2408_16512/SubgraphRestriction.lean`: Characterizations of uniquely-embeddable base
  subgraphs, first-return cyclic restriction `RotationScheme.restrictSubgraph` along $G_0 \le G$,
  universal existence of completions, agreement with `SimpleGraph.RotationScheme.deleteEdge`,
  vertex-saturation string invariance, and planned edge-insertion schedules $t(e)$.
- `Papers/arxiv_2408_16512/PrefixPruning.lean`: Prefix and suffix map strings, exact commutation of
  `List.take` with `min`, direct partial-embedding evaluation of pushed prefixes, the $K_5$
  $3$-cycle counterexample and adjusted formulations for the Section 3 preimage/image saturation note, the
  three prefix-comparison laws (early backtracking, automorphism elimination, equal-prefix suffix
  continuation), and immediate orientation determination when vertex $0$ has degree $\ge 3$.
- `Papers/arxiv_2408_16512/TestingAgreement.lean`: Prescribed-face-count homomorphism principle
  (`homomorphismPrincipleFaceCountEquiv`), exact set and cardinality agreement of
  isomorphism-rejection methods (i)–(iv) from Section 6 for both prescribed genus and prescribed
  face count, and concrete partial-embedding pruning and automorphism-elimination witnesses on
  $K_5 \setminus \{\{2, 3\}\}$.
- `Papers/arxiv_2408_16512/Examples.lean`: Concrete intended-domain benchmarks: the $8$-vertex
  Figure 1 graph (`fig1Graph`, order-$2$ automorphism group, minimum-genus torus embedding
  `fig1TorusRot`), complete $K_4$ map enumeration across all genera, the Heawood torus
  triangulation of $K_7$ and one-face genus $7$ of $K_7 \setminus \{e\}$, $K_5$ quartic bounds, and
  the $10$-vertex connected asymmetric $4$-regular graph `asymQuartic10`.
- `## Formalization Notes`: Documents the $\phi(i)$ vs. $\phi^{-1}(i)$ vertex-saturation
  statement discrepancy in Section 3 (lines 524–525) with a compiling counterexample and sharp
  amended theorems.
