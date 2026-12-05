# Quasihyperbolic Metric and Gromov Hyperbolic Spaces I

Formalization in Lean 4 of Hongjun Liu, Ling Xia, and Shasha Yan, *Quasihyperbolic metric and Gromov hyperbolic spaces I* (`arXiv:2409.12006`).

## Source & Attribution

- **Title**: *Quasihyperbolic metric and Gromov hyperbolic spaces I*
- **Author(s)**: Hongjun Liu, Ling Xia, Shasha Yan
- **Copyright**: Copyright © 2024 Hongjun Liu, Ling Xia, Shasha Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12006 (`arXiv:2409.12006`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, claims, lemmas, and theorems of `arXiv:2409.12006` in the namespace `Papers.arxiv_2409_12006`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

All quasihyperbolic domains are modeled as open connected proper subsets $s \subsetneq E$ of a real normed space $E$ equipped with the intrinsic quasihyperbolic metric $k_s$ (`Metric.quasihyperbolicMetricSpace`, `Metric.quasihyperbolicDist`, `Metric.quasihyperbolicLength`), paired with the Gromov product (`Metric.gromovProduct`), $\delta$-hyperbolicity (`Metric.IsGromovHyperbolicWith`), and sequential Gromov boundary (`Metric.GromovBoundary`). The final module also instantiates the main theorem on the punctured half-line $(0, \infty) \subsetneq \mathbb{R}$ as a concrete $0$-hyperbolic quasihyperbolic domain with two distinct boundary points.

## Module Structure

- [`Papers/arxiv_2409_12006.lean`](Papers/arxiv_2409_12006/): Top-level module re-exporting all formalization components.
- [`Papers/arxiv_2409_12006/QuasihyperbolicArcs.lean`](Papers/arxiv_2409_12006/QuasihyperbolicArcs.lean): Section 1 & Section 2 (`Definition 1.1`, `Definition 1.2`, `Remark 1.3`, `Definition 2.1`, `Definition 2.3`, `Theorem 2.4`, `Theorem 2.5`) — `QuasihyperbolicPoint` carrier, equivalence of single-index and double-index Gromov sequence equivalence, basepoint independence, quasihyperbolic arc-length parametrized arcs `QuasihyperbolicArc`, subarcs, $h$-short arcs `IsQuasihyperbolicShortArc`, length maps `IsLengthMap`, the Gromov product sandwich $k_s(x, z) - h / 2 \le (z \mid y)_x \le k_s(x, z)$, and $h$-shortness inheritance for subarcs.
- [`Papers/arxiv_2409_12006/ShortArcExistence.lean`](Papers/arxiv_2409_12006/ShortArcExistence.lean): Section 2.2 (`Remark 2.2`) — degenerate zero-length arcs `QuasihyperbolicArc.refl` and existence of quasihyperbolic $h$-short arcs `exists_quasihyperbolicShortArc` between arbitrary points $x, y \in s$ for every $h > 0$, via polygonal approximation, loop-erasing shortcutting, and quasihyperbolic arc-length reparametrization.
- [`Papers/arxiv_2409_12006/BoundaryRays.lean`](Papers/arxiv_2409_12006/BoundaryRays.lean): Section 3.1 (`Claim 3.1` & `Lemma 3.1`) — construction of an increasing-length sequence of quasihyperbolic $h$-short arcs $\beta_m : x \curvearrowright x_m$ with $\{x_m\} \in a \in \partial_\infty X$ and length maps $f_{mn} : \beta_m \to \beta_n$ ($m \le n$) fixing $x$ with displacement $k_s(f_{mn}(z), z) \le 4\delta + 2h$.
- [`Papers/arxiv_2409_12006/BusemannLines.lean`](Papers/arxiv_2409_12006/BusemannLines.lean): Section 1 & Section 3.2 (`Claim 3.2` & `Theorem 1.4`) — boundedness of $\{(x_i \mid y_i)_z\}$ for distinct boundary points $a \neq b \in \partial_\infty X$, triangle-induced subdivisions of $h$-short triangles $(\beta_i, \gamma_i, \alpha_i)$, existence of a functorial sequence of quasihyperbolic $h$-short arcs $\alpha_i : x_i \curvearrowright y_i$ with $\{x_i\} \in a$, $\{y_i\} \in b$, $k_s(x_i, s_1) \to \infty$, $k_s(y_i, s_1) \to \infty$, and coherent length maps $f_{ij} : \alpha_i \to \alpha_j$ satisfying $f_{ii} = \mathrm{id}$, $f_{im} = f_{jm} \circ f_{ij}$, and $k_s(f_{ij}(u), u) \le 12(\delta + h)$, together with a concrete instantiation on $(0, \infty) \subsetneq \mathbb{R}$.
