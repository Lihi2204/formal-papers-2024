# Formalization of `arXiv:2410.11058`

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Douglas S. Bridges, *Improving Cauchy's Theorem in Constructive Analysis* (`arXiv:2410.11058`, dated 2024-10-14; compiled manuscript title *Improving Cauchy's Integral Theorem in Constructive Analysis* in `main.tex`).

### 1. Ambient-set quantifier in the point-to-set distance formula (`main.tex:113-114`)

- **Compiled source (`main.tex:105-117`)**: For a located subset $K \subset \mathbb{F}$ (where $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$) and $r > 0$, the manuscript defines
  $$K_r \equiv \{ z \in \mathbb{F} : \rho(z, K) \leq r \}$$
  where the displayed distance formula (`main.tex:113-114`) prints
  $$\rho(z, K) \equiv \inf \{ \lvert z - \zeta \rvert : \zeta \in \mathbb{F} \}$$
  quantifying over $\zeta \in \mathbb{F}$ instead of $\zeta \in K$, and immediately states (`main.tex:116-117`) that if $K$ is totally bounded (and hence located), then $K_r$ is compact for each $r > 0$.
- **Note**: With the literal quantifier $\zeta \in \mathbb{F}$ (taking $\zeta = z$), $\rho(z, K) = 0$ for every $z \in \mathbb{F}$, so the literal sublevel set $\{ z \in \mathbb{F} : \rho(z, K) \leq r \}$ equals $\mathbb{F}$ itself and is not compact even for $K = \{0\} \subset \mathbb{C}$ and $r = 1$.
- **Counterexample in Lean**: `Papers.arxiv_2410_11058.literal_inf_ambient_sublevel_not_compact` (`Papers/arxiv_2410_11058/Defs.lean`, proved under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) establishes simultaneously that $K = \{0\} \subset \mathbb{C}$ is compact, totally bounded, and nonempty, that for every $z \in \mathbb{C}$ the ambient distance set $\{\lVert z - \zeta \rVert : \zeta \in \mathbb{C}\}$ is nonempty and bounded below with infimum $0$, and that the resulting $1$-sublevel set is not compact, whereas `Metric.cthickening 1 {0}` is compact.
- **Adjusted formulation in formalization**: Quantifying over $\zeta \in K$ gives the standard point-to-set distance `Metric.infDist z K` and closed $r$-thickening `Metric.cthickening r K` (`TauCeti.mem_cthickening_iff_infDist_le` and `Metric.isWellContained_iff_exists_infDist_le_subset`), for which `Papers.arxiv_2410_11058.isCompact_cthickening_of_totallyBounded` proves compactness of $K_r$ for every totally bounded set $K$ in any proper metric space (including $\mathbb{R}$ and $\mathbb{C}$), and all downstream results hold.

## Source & Attribution

- **Title**: *Improving Cauchy's Theorem in Constructive Analysis*
- **Author(s)**: Douglas S. Bridges
- **Copyright**: Copyright © 2024 Douglas S. Bridges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11058 (`arXiv:2410.11058`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 development formalizes the definitions, topological equivalences, lemmas, theorem, and corollaries of Douglas S. Bridges, *Improving Cauchy's Theorem in Constructive Analysis* (`arXiv:2410.11058`, 2024-10-14; compiled manuscript title *Improving Cauchy's Integral Theorem in Constructive Analysis*), **entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2410_11058` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- closed metric thickenings $K_r$ and well-containment $K \subset\subset U$ via `Metric.cthickening`, `Metric.infDist`, `TauCeti.mem_cthickening_iff_infDist_le`, and `Metric.IsWellContained` (`PaperLib.Topology.MetricSpace.WellContained`);
- piecewise-$C^1$ and polygonal curves via `TauCeti.IsPiecewiseC1On` and `TauCeti.IsPolygonalOnInterval`;
- contour integrals $\int_\gamma f$ via `∫ t in a..b, deriv γ t • f (γ t)` and `TauCeti.Contour.Cycle`;
- analytic functions via `AnalyticOnNhd ℂ f U` (and `DifferentiableOn ℂ f U`);
- topological connectivity and simple connectedness bridged to Mathlib's `IsPreconnected`, `IsPathConnected`, and `IsSimplyConnected`.

Bishop's close-curve lemma (`\ref{oct10l1}`, cited without proof in `main.tex:240-251` from Bishop–Bridges, *Constructive Analysis*, p. 140, (3.10)) is proved directly in Lean 4 under standard Lean axioms via winding-number proximity invariance and the homology Cauchy theorem, rather than assumed as an axiom. The main homotopy invariance theorem (`\ref{oct14t1}`) is proved faithfully via Bridges's polygonal slice approximation chain (`\ref{sep02l1}` followed by `\ref{oct10l1}`).

Note that this formalization uses Lean's standard classical logic (`Classical.choice`, `propext`, `Quot.sound`) rather than a constructive type theory. In addition, `main.tex:113-114` contains a typographical misprint in the point-to-set distance formula ($\zeta \in \mathbb{F}$ instead of $\zeta \in K$), documented with a counterexample and repair in `## Formalization Notes`; minor proof-index misprints in `main.tex:227` ($k = 1$ vs. $0 \leq k \leq n - 1$) and `main.tex:277` ($1 < i < n - 1$ vs. $1 \leq i \leq n - 1$, matching `main.tex:289, 295`) are adjusted silently in the corresponding proofs.

## Module Map & Results

| Module | Source correspondence (`main.tex`) | Key declarations (`Papers.arxiv_2410_11058.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2410_11058/Defs.lean) | L105–152, L186–191 | `WellContained`, `wellContained_iff_exists_cthickening_subset`, `isCompact_cthickening_of_totallyBounded`, `literal_inf_ambient_sublevel_not_compact`, `pathCarrier`, `PathIn`, `IsClosedPath`, `HomotopicClosedPathsIn`, `HomotopicClosedPathsInOpen`, `HomotopicClosedPaths`, `IsNullHomotopicInOpen`, `IsNullHomotopic`, `supNormOnSet`, `supNormOn` |
| [`Connectivity.lean`](Papers/arxiv_2410_11058/Connectivity.lean) | L154–173 | `BridgesPathConnected`, `BridgesConnected`, `BridgesSimplyConnected`, `BridgesPathConnected.bridgesConnected`, `isOpen_bridgesConnected_implies_bridgesPathConnected`, `bridgesConnected_iff_isPreconnected`, `bridgesPathConnected_iff_isPathConnected_of_isOpen`, `bridgesSimplyConnected_iff_isSimplyConnected_of_isOpen` |
| [`Approximation.lean`](Papers/arxiv_2410_11058/Approximation.lean) | Lemma `\ref{sep02l1}` (L194–234), L266–267 | `polygonalUniformInterp`, `exists_polygonal_approx_of_continuousOn`, `exists_piecewiseC1_approx_of_continuousOn`, `isPiecewiseC1On_comp_affine`, `contourIntegral_comp_affine` |
| [`CloseContourIntegral.lean`](Papers/arxiv_2410_11058/CloseContourIntegral.lean) | Lemma `\ref{oct10l1}` (L243–251), L269–270 | `exists_cthickening_double_wellContained`, `contourIntegral_eq_of_close_in_compact_differentiableOn`, `contourIntegral_eq_of_close_in_compact`, `closeContourIntegral_nonvacuity`, `closeContourIntegral_sharpness` |
| [`CauchyTheorem.lean`](Papers/arxiv_2410_11058/CauchyTheorem.lean) | Theorem `\ref{oct14t1}` (L87–92, L265–309), Corollaries `\ref{oct10c1}` (L311–315) & `\ref{oct14c1}` (L317–321) | `cauchyIntegral_eq_of_homotopic_differentiableOn`, `cauchyIntegral_eq_of_homotopic`, `cauchyIntegral_eq_of_homotopicClosedPaths`, `cauchyIntegral_eq_zero_of_isNullHomotopicInOpen`, `cauchyIntegral_eq_zero_of_isNullHomotopic`, `cauchyIntegral_eq_zero_of_bridgesSimplyConnected`, `cauchyIntegral_eq_zero_of_isSimplyConnected`, `homotopic_cauchy_nonvacuity`, `simplyConnected_cauchy_nonvacuity`, `simplyConnected_cauchy_sharpness` |
| [`../arxiv-2410.11058.lean`](Papers/arxiv_2410_11058/) | Root export module | Re-exports all five submodules |
