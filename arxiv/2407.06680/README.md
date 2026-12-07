# Forester's Lattices and Small Non-Leighton Complexes (`arXiv:2407.06680`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Natalia S. Dergacheva and Anton A. Klyachko, *"Forester's lattices and small non-Leighton complexes"* (`arXiv:2407.06680`, *Journal of Topology and Analysis*, 18:3 (2026), 1007–1015), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Section 4 (`arXiv:2407.06680`, Section 4, covering map $X_{2,4} \to K$)**
   - **Source statement**: In Section 4 of `arXiv:2407.06680` (`FOREST-E.TEX`, lines 473–479), the edge map of the covering $X_{2,4} \to K$ sends vertical edges $\epsilon_{v, i} \mapsto c$ and horizontal edges $e_i$ (for $e \in E(T)$ and $i \in \mathbb{Z}$) to
     $$e_i \mapsto \begin{cases} d, & \text{if } i \text{ is even}, \\ z, & \text{if } i \text{ is odd}, \end{cases}$$
     independently of the edge label $\delta(e) \in \{0, 1\}$.
   - **Note**: Every vertex $v \in V(T)$ is the tail of two outgoing edges $e \in E(T)$ with $\delta(e) = 0$ and $\delta(e) = 1$, respectively. At any vertex $v_{2k}$ of $X_{2,4}$ with even height $2k$, the literal formula maps both outgoing horizontal darts $e_{2k}$ to $d$ and neither to $z$. Consequently, the literal map fails both injectivity and surjectivity on outgoing vertex stars and does not define a covering map onto $K$.
   - **Lean counterexample**: In [`Papers/arxiv_2407_06680/Coverings.lean`](Papers/arxiv_2407_06680/Coverings.lean), `Papers.arxiv_2407_06680.literalEdgeMapToK` implements the verbatim Section 4 formula on the genuine complexes `bsComplex24` ($X_{2,4}$) and `complexK` ($K$), and `literalEdgeMapToK_not_star_injective` and `literalEdgeMapToK_not_star_surjective` prove that it is neither injective nor surjective on the outgoing dart star at $(v, 2k)$ for every $v \in V(T)$ and $k \in \mathbb{Z}$.
   - **Formalized statement**: Shifting the parity by $\delta(e) \in \{0, 1\}$,
     $$e_i \mapsto \begin{cases} d, & \text{if } i + \delta(e) \text{ is even}, \\ z, & \text{if } i + \delta(e) \text{ is odd}, \end{cases}$$
     restores bijectivity on vertex stars and corners (matching the analogous $\delta(e)$-shifted rule used in Section 4 for $X_{2,4} \to L$). In [`Papers/arxiv_2407_06680/Coverings.lean`](Papers/arxiv_2407_06680/Coverings.lean) and [`Papers/arxiv_2407_06680/MainTheorem.lean`](Papers/arxiv_2407_06680/MainTheorem.lean), `covToK` and `covToK_isCoveringMap_realization` prove that this repaired map is a genuine combinatorial and topological covering map $X_{2,4} \to K$.

## Source & Attribution

- **Title**: *Forester's lattices and small non-Leighton complexes*
- **Author(s)**: Natalia S. Dergacheva, Anton A. Klyachko
- **Copyright**: Copyright © 2024 Natalia S. Dergacheva, Anton A. Klyachko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06680 (`arXiv:2407.06680v3`); DOI: https://doi.org/10.1142/S1793525324500547; Journal of Topology and Analysis, 18:3 (2026), 1007-1015
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, group-theoretic computations, universal coverings, and topological results of `arXiv:2407.06680` unconditionally under standard Lean axioms:

1. **The complexes $\bar{K}$, $K$, $L$, and $\bar{L}$ (`Complexes.lean`)**: Construction of the one-vertex two-cell complex $K$ (`complexK`) for $\langle c, d, z \mid c^{-1} d c^2 = z = c d c^{-2} \rangle$, the one-vertex one-cell standard presentation complex $\bar{K}$ (`complexKBar`) of $\mathrm{BS}(2, 4)$, the two-vertex four-cell complex $L$ (`complexL`), and the two-vertex three-cell complex $\bar{L}$ (`complexLBar`), together with cell counts, path-connectedness, and fundamental group isomorphisms $\pi_1(\bar{K}) \cong \pi_1(K) \cong \mathrm{BS}(2, 4)$ and $\pi_1(L) \cong \langle c_\circ, y, t \mid [y, c_\circ^2] = 1,\; c_\circ^{2t} = c_\circ^8 \rangle$.
2. **Incommensurability of $\pi_1(K)$ and $\pi_1(L)$ and the double cover $\tilde{L}$ (`Commensurability.lean`)**: Index-$2$ kernel $H \trianglelefteq \pi_1(L)$ via the Reidemeister–Schreier presentation on the transversal $\{1, c_\circ^{-1}\}$, Tietze simplification $H \cong \Gamma_{4,4} \cong \tilde{H} \trianglelefteq_4 \mathrm{BS}(4, 16)$, abstract incommensurability of $\mathrm{BS}(2, 4)$ and $\mathrm{BS}(4, 16)$ (and hence of $\pi_1(K)$ and $\pi_1(L)$), and explicit construction of the connected $2$-sheeted cover $\tilde{L}$ (`complexLTilde`) with $\pi_1(\tilde{L}) \cong \tilde{H} \le_4 \mathrm{BS}(4, 16)$ and $\pi_1(K)$ incommensurable with $\pi_1(\tilde{L})$.
3. **The Baumslag–Solitar universal cover $X_{2,4}$ (`BaumslagSolitarComplex.lean`)**: Construction of the regular directed $(2, 4)$-tree $T$ with $(\gamma, \delta) \in \{0, 1\}^2$ edge labels and proper $2$-coloring, the Baumslag–Solitar polygonal $2$-complex $X_{2,4}$ (`bsComplex24`), and proof that $X_{2,4}$ is path-connected and simply connected.
4. **Covering maps $X_{2,4} \to L$ and $X_{2,4} \to K$ (`Coverings.lean`)**: Explicit combinatorial covering maps `covToL` ($X_{2,4} \to L$) and `covToK` ($X_{2,4} \to K$, using the $\delta(e)$-shifted parity $i + \delta(e)$; see `## Formalization Notes` for the refutation of the unshifted Section 4 parity formula).
5. **Main theorem and Fact (1) on CW realizations (`MainTheorem.lean`)**: Proof that $|X_{2,4}|$ is simply connected and covers $|K|$, $|L|$, and $|\tilde{L}|$; that neither $(|K|, |L|)$ nor $(|K|, |\tilde{L}|)$ admits a common nonempty finite topological or combinatorial cover; and that $|K| \simeq_t |\bar{K}|$ (a $1$-two-cell complex) and $|L| \simeq_t |\bar{L}|$ (a $3$-two-cell complex).

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2–3 (complexes & $\pi_1$) | [`Complexes.lean`](Papers/arxiv_2407_06680/Complexes.lean) | `complexKBar`, `complexK`, `complexL`, `complexLBar`, `complexKFundamentalGroupEquiv`, `complexLFundamentalGroupEquiv` |
| Section 3 & Fact (1) (Schreier/Tietze & $\tilde{L}$) | [`Commensurability.lean`](Papers/arxiv_2407_06680/Commensurability.lean) | `pi1LKerTwoEquivSchreier`, `pi1LKerTwoEquivBS416KerFour`, `not_isAbstractlyCommensurable_pi1K_pi1L`, `complexLTilde`, `not_isAbstractlyCommensurable_pi1K_pi1LTilde` |
| Section 4 (tree $T$ & complex $X_{2,4}$) | [`BaumslagSolitarComplex.lean`](Papers/arxiv_2407_06680/BaumslagSolitarComplex.lean) | `bsTree`, `isTree_bsTree`, `bsComplex24`, `isPathConnected_bsComplex24`, `isSimplyConnected_bsComplex24` |
| Section 4 (coverings & parity note) | [`Coverings.lean`](Papers/arxiv_2407_06680/Coverings.lean) | `PolygonalCoveringMap`, `covToL`, `covToK`, `literalEdgeMapToK_not_star_injective`, `literalEdgeMapToK_not_star_surjective` |
| Sections 1–4 (Main Theorem & Fact (1)) | [`MainTheorem.lean`](Papers/arxiv_2407_06680/MainTheorem.lean) | `simplyConnectedSpace_bsComplex24Realization`, `covToK_isCoveringMap_realization`, `covToL_isCoveringMap_realization`, `covX24ToLTildeRealization`, `covX24ToLTilde_isCoveringMap_realization`, `covX24ToLTilde_surjective_realization`, `complexKRealizationHomeomorphComplexKBar`, `complexLRealizationHomeomorphComplexLBar`, `theorem1_nonLeighton_K_L`, `fact1_nonLeighton_K_LTilde` |
