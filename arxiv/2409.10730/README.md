# Hypercubes, $n$-Groupoids, and Mixtures (`arXiv:2409.10730`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marcelo Epstein, *Hypercubes, $n$-groupoids, and mixtures* (`arXiv:2409.10730`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2409_10730`.

## Source & Attribution

- **Title**: *Hypercubes, $n$-groupoids, and mixtures*
- **Author(s)**: Marcelo Epstein
- **Copyright**: Copyright © 2024 Marcelo Epstein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10730 (`arXiv:2409.10730v1`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, equations (1)–(9), figures, theorem statements, proofs, corollaries, and examples from the compiled preprint (`arXiv:2409.10730`, Sections 1–5) are formalized under standard Lean axioms on `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero external axioms or open-conjecture hypotheses:

1. **Hypercubes, faces, facets, and oriented skeletons (Section 2)**:
   - Solid unit hypercubes $Q_n = J^n \subset \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`, geometric $h$-faces via `Subcube (Fin n)`, intrinsic and ambient Euclidean congruence (`IsometryEquiv`) of every $h$-face with $Q_h$, face counts $N_h = 2^{n - h} \binom{n}{h} = 2^{n - h} \frac{n!}{h!(n - h)!}$, and the concrete $4$-face example in $Q_7$.
   - Partition of $1$-faces into $n$ parallel coordinate classes of size $2^{n - 1}$, parallel coordinate facets separated by unit translation, undirected vertex adjacency on `SimpleGraph.hypercubeGraph n`, and non-reflexivity/non-transitivity.
   - Oriented $n$-skeletons $S_n$, directed adjacency (`AdjFrom`, `AdjTo`), non-constancy of vertex in-degree and out-degree, inductive generation of $S_{n + 1}$ from opposite $X_I$-facets and independence of the chosen facet class (with explicit $Q_4$ tesseract witness), and big-endian binary vertex ordering `Fin (2 ^ n) ≃ (Fin n → Bool)`.
2. **1-jet groupoid and $GL(3, \mathbb{R})$ chart representations (Sections 1 & 4)**:
   - Pointed smooth partial diffeomorphisms (`PartialDiffeomorph I I B B ∞`), 1-jet equivalence bridged to `Manifold.HasSameJetAt I I 1 X f g`, the 1-jet `CategoryTheory.Groupoid` $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$ (`OneJetObj I B`), constructive isomorphism with continuous linear tangent-space equivalences `TangentSpace I X.as ≃L[ℝ] TangentSpace I Y.as`, and chart representations in `GL (Fin 3) ℝ`.
3. **Coarse $n$-groupoids, interchange law, double groupoids, and core groupoid (Section 3)**:
   - Objective $n$-skeletons over $n$ groupoids sharing a common base $\mathcal{B}$, injective weighted-digraph edge map, existence for preconnected constituent groupoids (and failure witness when non-preconnected), directional facet projections $\tilde{\alpha}_I, \tilde{\beta}_I$, directional compositions $\odot_I$, $n$ `CategoryTheory.Groupoid` structures, complete proof of the middle-four interchange law eq. (9), 2-faces as `CategoryTheory.StrictDoubleCategory` double groupoids, and the core groupoid of an $n$-groupoid.
4. **Material $n$-groupoids, circuit conservativity, uniformity, and continuous symmetries (Sections 4 & 5)**:
   - Walks and circuits on `SimpleGraph.hypercubeGraph n`, edge/walk weights in an ambient groupoid (and in `GL (Fin 3) ℝ` charts), facet containment, $X_I$-bridge traversal parity, parallel-facet path sliding along commuting 2-faces, and Theorem 4.1 (`isConservative_iff_allTwoFacesCommute` and `oneJet_isConservative_iff_allTwoFacesCommute`).
   - Closure of conservative $n$-skeletons under all $n$ directional groupoid structures, the material core groupoid and its identification with the intersection subgroupoid $\bigcap_{I=1}^n \mathcal{Z}_I$, and Corollary 4.1 (`isUniformMixture_iff_isPreconnected_materialCore` and `oneJet_isUniformMixture_iff_isPreconnected_materialCore`).
   - Section 5 continuous-symmetry separation theorem on `EuclideanSpace ℝ (Fin 3)` (`exists_continuousSymmetry_ternaryMixture_pairwiseCompatible_not_uniform`), exhibiting three materially uniform constituents with positive-dimensional continuous Lie symmetry subgroups in `GL (Fin 3) ℝ` that are all binary-compatible with a fixed constituent yet form a non-uniform ternary mixture with a non-transitive material core.

## Module Layout

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_10730/HypercubeFaces.lean` | Solid unit hypercube $Q_n$, geometric $h$-faces, Euclidean congruence, face counts (eqs. (1)–(3)) |
| `Papers/arxiv_2409_10730/HypercubeSkeleton.lean` | Vertices, $X_I$-edge classes, parallel coordinate facets, undirected vertex adjacency |
| `Papers/arxiv_2409_10730/OrientedSkeleton.lean` | Oriented skeleton $S_n$, inductive facet generation & tesseract independence, binary vertex ordering |
| `Papers/arxiv_2409_10730/OneJetGroupoid.lean` | 1-jet groupoid $\Pi^1(\mathcal{B}) \rightrightarrows \mathcal{B}$, `HasSameJetAt` bridge, $GL(3, \mathbb{R})$ chart matrices |
| `Papers/arxiv_2409_10730/CoarseNGroupoid.lean` | Objective $n$-skeletons, $\tilde{\alpha}_I / \tilde{\beta}_I / \odot_I$, directional groupoids, interchange law (eqs. (4)–(9)) |
| `Papers/arxiv_2409_10730/CoarseDoubleAndCore.lean` | 2-faces as `StrictDoubleCategory` double groupoids and the core groupoid |
| `Papers/arxiv_2409_10730/MaterialWalks.lean` | Walks, circuits, bridge parity, parallel-facet path sliding, Theorem 4.1, and $GL(3, \mathbb{R})$ circuit weights |
| `Papers/arxiv_2409_10730/MaterialNGroupoid.lean` | Material $n$-groupoid closure, material core groupoid, Corollary 4.1, and Section 5 continuous-symmetry separation on $\mathbb{R}^3$ |
| `Papers/arxiv_2409_10730.lean` | Top-level export module |
