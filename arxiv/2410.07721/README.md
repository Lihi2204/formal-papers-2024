# The Maximum Spectral Radius of $\theta_{1,3,3}$-Free Graphs with Given Size (`arXiv:2410.07721`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the spectral extremal results and full proofs from Jing Gao and Xueliang Li, *The maximum spectral radius of $\theta_{1,3,3}$-free graphs with given size* (`arXiv:2410.07721`, 2024).

## Source & Attribution

- **Title**: *The maximum spectral radius of $\theta_{1,3,3}$-free graphs with given size*
- **Author(s)**: Jing Gao, Xueliang Li
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2410.07721 (`arXiv:2410.07721v1`); arXiv math.CO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**:
  - All Section 2 spectral extremal preliminaries: Nikiforov / Nosal triangle-free spectral Turán theorem with complete-bipartite equality characterization, Wu–Xiao–Hong edge-rotation spectral increase, Zhai–Lin–Shu `2`-connected extremal connectivity and minimum-degree bound outside `N[u*]`, and existence of spectral maximizers in `\mathcal{G}(m, F)`.
  - All Section 3 lemmas, claims, and inequalities: `P_5`/`C_{\ge 5}`-freeness of `G*[U]`, `4`-cycle external-neighbor disjointness, inequality `(1)` with equality conditions, absence of `4`-cycles, inequality `(2)`, absence of external edges `e(W) = 0`, absence of triangles, elimination of bipartite (`c = 0`) and diameter-`3` double-star neighborhood structures, elimination of non-empty `W`, and isomorphism `G* \cong K_2 \vee ((m - 1) / 2) K_1`.
  - Main Theorem (`\label{main theorem}`, `main_theorem`): for all `m \ge 43` and `G \in \mathcal{G}(m, \theta_{1,3,3})`, `\lambda(G) \le (1 + \sqrt{4m - 3}) / 2`, with equality if and only if `Odd m` and `G \cong K_2 \vee \frac{m-1}{2} K_1` (the `Odd m` guard handles natural-number floor division `(m - 1) / 2`, matching `2r + 1 = m` in the paper's proof; for even `m \ge 43`, `main_theorem_strict_even` proves strict inequality `\lambda(G) < (1 + \sqrt{4m - 3}) / 2`).
- **Introduction literature context**: Theorems 1.1 (`\cite{Li-Zhai-2024}`), 1.2 (`\cite{Li-Zhao-2024}`), and Problem 1.3 (`\cite{Li-Zhao-2024}`) in Section 1 are historical background motivating the paper's problem and are not used in the proofs of Sections 2–3; they are not included in the formalization.

## Module Structure

| Module | Paper Section | Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2410_07721.lean` | All | Root export module re-exporting all formalization modules |
| `Papers/arxiv_2410_07721/Basic.lean` | Sections 1, 3 | `theta133` (`\theta_{1,3,3}`), biconnectivity, vertex-cover freeness criteria, `IsMaxSpectralRadiusIn`, exact spectral radius of `bookGraph k` (`K_2 \vee k K_1`), and algebraic bounds for `m \ge 43` |
| `Papers/arxiv_2410_07721/SpectralExtremal.lean` | Section 2 | `lem_nikiforov`, `lem_wu_xiao_2005`, `lem_zhai_lin_2021`, extremal vertex and maximizer existence |
| `Papers/arxiv_2410_07721/NeighborhoodStructure.lean` | Section 3 | Neighborhood partition (`U`, `W`, `U_0`, `U_+`, `W_H`, `\eta(H)`), `P_5`/`C_{\ge 5}`-freeness, `pro_of_cycle_four`, inequality `(1)`, and component classification |
| `Papers/arxiv_2410_07721/NoFourCycle.lean` | Section 3 | `no_four_cycle`, `inequality_two`, `e(W) = 1` equality properties, and `card_edgeFinset_induce_extVerts_eq_zero` (`e(W) = 0`) |
| `Papers/arxiv_2410_07721/NoTriangle.lean` | Section 3 | `no_triangle` and `cliqueFree_three_induceU` |
| `Papers/arxiv_2410_07721/MainTheorem.lean` | Sections 1, 3 | Tree structure (`c = 1`), `diam(G*[U]) \le 2`, `W = \emptyset`, `extremal_iso_bookGraph`, `main_theorem`, `main_theorem_strict_even`, and concrete `m = 43, 44, 45` witnesses |
