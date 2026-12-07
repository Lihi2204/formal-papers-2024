# Quasihyperbolic Metric and Gromov Hyperbolic Spaces I

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hongjun Liu, Ling Xia, and Shasha Yan, *Quasihyperbolic metric and Gromov hyperbolic spaces I* (`arXiv:2409.12006`).

## Source & Attribution

- **Title**: *Quasihyperbolic metric and Gromov hyperbolic spaces I*
- **Author(s)**: Hongjun Liu, Ling Xia, Shasha Yan
- **Copyright**: Copyright © 2024 Hongjun Liu, Ling Xia, Shasha Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12006 (`arXiv:2409.12006v2`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, claims, lemmas, and theorems of `arXiv:2409.12006` in the namespace `Papers.arxiv_2409_12006`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

All quasihyperbolic domains are modeled as rectifiably connected open proper subsets $s \subsetneq M$ of a general metric space $M$ (`IsRectifiablyConnected`), equipped with the intrinsic quasihyperbolic metric $k_s$ (`quasihyperbolicDist`, `quasihyperbolicCurveLength`, `quasihyperbolicPointMetricSpace`), paired with the Gromov product (`Metric.gromovProduct`), $\delta$-hyperbolicity (`Metric.IsGromovHyperbolicWith`), and sequential Gromov boundary (`Metric.GromovBoundary`). The final module also instantiates Theorem 1.4 both on $(0, \infty) \subsetneq \mathbb{R}$ and on $(0, \infty) \subsetneq [0, \infty)$ (a non-normed metric space) as concrete $0$-hyperbolic quasihyperbolic domains with two distinct boundary points.

## Module Structure

- [`Papers/arxiv_2409_12006/QuasihyperbolicArcs.lean`](Papers/arxiv_2409_12006/QuasihyperbolicArcs.lean): Section 1 & Section 2 (`Definition 1.1`, `Definition 1.2`, `Remark 1.3`, `Definition 2.1`, `Definition 2.3`, `Theorem 2.4`, `Theorem 2.5`) — `IsRectifiablyConnected`, `quasihyperbolicCurveLength`, `quasihyperbolicDist`, `QuasihyperbolicPoint` carrier on arbitrary metric spaces, equivalence of single-index and double-index Gromov sequence equivalence, basepoint independence, arbitrary rectifiable topological arcs `QuasihyperbolicArc` (`ContinuousOn`, `BoundedVariationOn`, `InjOn`), subarcs, $h$-short arcs `IsQuasihyperbolicShortArc`, length maps `IsLengthMap`, the Gromov product sandwich $k_s(x, z) - h / 2 \le (z \mid y)_x \le k_s(x, z)$, and $h$-shortness inheritance for subarcs.
- [`Papers/arxiv_2409_12006/ShortArcExistence.lean`](Papers/arxiv_2409_12006/ShortArcExistence.lean): Section 2.2 (`Remark 2.2`) — degenerate zero-length arcs `QuasihyperbolicArc.refl` and existence of quasihyperbolic $h$-short arcs `exists_quasihyperbolicShortArc` between arbitrary points $x, y \in s$ for every $h > 0$, via unit-speed reparametrization, loop-erasing shortcutting, and quasihyperbolic arc-length parametrization.
- [`Papers/arxiv_2409_12006/BoundaryRays.lean`](Papers/arxiv_2409_12006/BoundaryRays.lean): Section 3.1 (`Claim 3.1` & `Lemma 3.1`) — construction of an increasing-length sequence of quasihyperbolic $h$-short arcs $\beta_m : x \curvearrowright x_m$ with $\{x_m\} \in a \in \partial_\infty X$ and length maps $f_{mn} : \beta_m \to \beta_n$ ($m \le n$) fixing $x$ with displacement $k_s(f_{mn}(z), z) \le 4\delta + 2h$.
- [`Papers/arxiv_2409_12006/BusemannLines.lean`](Papers/arxiv_2409_12006/BusemannLines.lean): Section 1 & Section 3.2 (`Claim 3.2` & `Theorem 1.4`) — boundedness of $\{(x_i \mid y_i)_z\}$ for distinct boundary points $a \neq b \in \partial_\infty X$, triangle-induced subdivisions of $h$-short triangles $(\beta_i, \gamma_i, \alpha_i)$, existence of a coherent sequence of quasihyperbolic $h$-short arcs $\alpha_i : x_i \curvearrowright y_i$ with $\{x_i\} \in a$, $\{y_i\} \in b$, $k_s(x_i, s_1) \to \infty$, $k_s(y_i, s_1) \to \infty$, and coherent length maps $f_{ij} : \alpha_i \to \alpha_j$ satisfying $f_{ii} = \mathrm{id}$, $f_{im} = f_{jm} \circ f_{ij}$, and $k_s(f_{ij}(u), u) \le 12(\delta + h)$, together with concrete instantiations on $(0, \infty) \subsetneq \mathbb{R}$ (`nonvacuous_main_Ioi_zero`) and on $(0, \infty) \subsetneq [0, \infty)$ (`nonvacuous_main_nonNormed`).

## Formalization Notes

- **General metric-space ambient domain & boundary distance**: all quasihyperbolic definitions and theorems operate on an arbitrary metric space `[MetricSpace M]` with an open, rectifiably connected, proper subset `s : Set M` (`IsOpen s`, `IsRectifiablyConnected s`, `sᶜ.Nonempty`). Boundary distance is defined via `Metric.boundaryDist s x = infDist x sᶜ`, which coincides with `dist x (frontier s)` in normed and length spaces while remaining strictly positive on open proper subsets of arbitrary (possibly disconnected) metric spaces.
- **Arbitrary rectifiable topological arcs**: `QuasihyperbolicArc` requires only continuity, injectivity, and bounded total variation (`ContinuousOn`, `InjOn`, `BoundedVariationOn`) on `[0, domEnd]`, so Theorems 2.4 and 2.5 hold in full generality without $C^1$ or piecewise-$C^1$ hypotheses.
- **Boundary Gromov products (`Definition 1.2(4)–(5)`)**: `Definition 1.2(4)–(5)` (`main.tex:226-237`, defining $(a|\eta)_\omega$ and $(\xi|\eta)_\omega$ via $\inf \liminf$) are not invoked in `Lemma 3.1` or `Theorem 1.4`; upstream `PaperLib` provides `Metric.extGromovProduct` and `Metric.boundaryGromovProduct` using the dual $\sup \liminf$ convention.
- **Sequence indexing & non-normed instantiation**: Lean `ℕ` indexing is $0$-based, so `QuasihyperbolicBoundaryRay` achieves lengths $(m + 1 : ℝ) \to \infty$ rather than $m \ge 1$. `nonvacuous_main_nonNormed` instantiates Theorem 1.4 on the non-normed metric space $M = [0, \infty)$.
