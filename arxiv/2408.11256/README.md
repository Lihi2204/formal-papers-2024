# An Analogue of Green's Functions for Quasiregular Maps (`arXiv:2408.11256`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Broderius and Alastair N. Fletcher, *"An analogue of Green's functions for quasiregular maps"* (`arXiv:2408.11256`, `BF_greens.tex`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This file records minor statement discrepancies identified while formalizing Mark Broderius and Alastair N. Fletcher, *"An analogue of Green's functions for quasiregular maps"* (`arXiv:2408.11256`, `BF_greens.tex`), together with compiling counterexamples to the literal text and the sharp statements proved in Lean.

### 1. Open Elliptic Interiors vs. Boundary Curves in Theorem 6.5

- **Source location**: `BF_greens.tex`, Lemma 6.3 (lines 738–741) and Theorem 6.5 (lines 804–812).
- **Note**: Lemma 6.3 defines $E_K^\pm$ as the pair of boundary ellipses where one Jacobian eigenvalue equals $\pm 1$. Theorem 6.5 then writes:
  - (a) $z$ is attracting if $z \in A_K \setminus \overline{(E_K^+ \cup E_K^-)}$,
  - (b) $z$ is repelling if $z \in \mathbb{C} \setminus \overline{(A_K \cup E_K^+ \cup E_K^-)}$, and
  - (c) $z$ is a saddle point if $z \in E_K^\pm$.

  If $E_K^\pm$ denotes the 1-dimensional boundary curve rather than the open elliptic interior $\mathrm{Int}(E_K^\pm)$, then:
  1. On the boundary curve $E_K^\pm$, one eigenvalue equals $\pm 1$, so a fixed point on $E_K^\pm$ is neutral/parabolic along that eigendirection rather than a hyperbolic saddle; and
  2. Points in the open elliptic interior $\mathrm{Int}(E_K^\pm)$ have one real eigenvalue with modulus strictly less than $1$ and one with modulus strictly greater than $1$, so they are saddles rather than attracting or repelling.
- **Counterexamples in Lean (`Papers/arxiv-2408.11256/FixedPointClassification.lean`)**:
  - `Papers.arxiv_2408_11256.counterexample_literal_saddleEllipsePlus`: at $K = 2$, $c = 0$, the fixed point $z_0 = 1/4$ lies on the boundary ellipse $E_2^+$ (`saddleEllipsePlus 2`) with Jacobian eigenvalues $\lambda_1 = 1$ and $\lambda_2 = 2$, so `¬ IsSaddleFixedPt 2 0 (1 / 4)`.
  - `Papers.arxiv_2408_11256.counterexample_literal_tangencyPt`: at $K = 2$, for $c_1 = z_1 - H_{2,0,0}(z_1)$ at the tangency point $z_1 = \frac{1}{6} + \frac{i}{6\sqrt{2}} \in \gamma_2 \cap E_2^+ \cap L_2^+$, $z_1$ is a fixed point with $\lambda_1 = \lambda_2 = 1$, hence neither attracting, repelling, nor a saddle fixed point.
- **Formalized statement**: `classify_fixedPt_attracting`, `classify_fixedPt_repelling`, `classify_fixedPt_saddle`, and `classify_fixedPt` in `Papers/arxiv-2408.11256/FixedPointClassification.lean` interpret $E_K^\pm$ as the open elliptic interiors (`saddleDiskPlus K` and `saddleDiskMinus K`), under which (a), (b), and (c) hold cleanly.

### 2. Left Endpoint of the Real-Parameter Interval in Section 5

- **Source location**: `BF_greens.tex`, Section 5, lines 655–657.
- **Note**: For $K > 1$ and $c \in \mathbb{R}$, the text states that $H_{K,0,c}$ has four fixed points for $c \in ((2K)^{-1} - \tfrac{1}{4}, (4K^2)^{-1})$, "three fixed points if $c$ is at either endpoint of this interval, and two fixed points otherwise." At the left endpoint $c = (2K)^{-1} - \tfrac{1}{4}$, the vertical-line equation $x = (2K)^{-1}$, $y^2 = \tfrac{1}{4} - (2K)^{-1} + c = 0$ yields the unique solution $z = (2K)^{-1} + 0i$, which already lies on the real-axis branch $y = 0$, $K^2 x^2 - x + c = 0$ (since $K^2 (2K)^{-2} - (2K)^{-1} + ((2K)^{-1} - \tfrac{1}{4}) = 0$). Hence $H_{K,0,c}$ has $2$ distinct fixed points at the left endpoint $c = (2K)^{-1} - \tfrac{1}{4}$, and $3$ distinct fixed points only at the right endpoint $c = (4K^2)^{-1}$.
- **Counterexample in Lean (`Papers/arxiv-2408.11256/RealSlice.lean`)**:
  - `Papers.arxiv_2408_11256.ncard_fixedPtSet_two_zero_left_endpoint` (and the general `ncard_fixedPtSet_real_of_eq_left_endpoint`): at $K = 2$, the left endpoint is $c = (2 \cdot 2)^{-1} - \tfrac{1}{4} = 0$, and the fixed-point set of $H_{2,0,0}$ is $\{0, \tfrac{1}{4}\}$, of cardinality $2$.
- **Formalized statement**: `ncard_fixedPtSet_real_of_mem_Ioo` ($4$ fixed points on $((2K)^{-1} - \tfrac{1}{4}, (4K^2)^{-1})$), `ncard_fixedPtSet_real_of_eq_right_endpoint` ($3$ fixed points at $c = (4K^2)^{-1}$), and `ncard_fixedPtSet_real_of_notMem_Ioc` ($2$ fixed points outside $((2K)^{-1} - \tfrac{1}{4}, (4K^2)^{-1}]$) in `Papers/arxiv-2408.11256/RealSlice.lean`.

### 3. Argument of the Eighth Iterate in Equation (7.1)

- **Source location**: `BF_greens.tex`, Section 7, lines 833–837.
- **Note**: Equation `(7.1)` writes $H_{1/2,0,-3/2-i/2}^8(z_0) \approx -8.875 - 1.193i$, where $z_0 \approx -1.195 - 0.228i$ is the attracting fixed point, before applying the critical-orbit escape criterion of Fletcher–Goodman (`[FG10, Theorem 6.3]`, which tests $H_{1/2,0,c}^n(0)$). Because $z_0$ is a fixed point, $H_{1/2,0,-3/2-i/2}^8(z_0) = z_0 \approx -1.195 - 0.228i$, whereas $H_{1/2,0,-3/2-i/2}^8(0) \approx -8.875 - 1.193i$.
- **Witness in Lean (`Papers/arxiv-2408.11256/Examples.lean`)**:
  - `Papers.arxiv_2408_11256.iterate_eight_attractingFixedPt_vs_zero`: proves that for the attracting fixed point $z_0$, $H_{1/2,0,-3/2-i/2}^8(z_0) = z_0 \ne -8.875 - 1.193i$, while $\mathrm{Re}(H_{1/2,0,-3/2-i/2}^8(0)) \in (-11.2, -6.7)$ and $\mathrm{Im}(H_{1/2,0,-3/2-i/2}^8(0)) \in (-2.36, -0.12)$ (leading to $|H_{1/2,0,-3/2-i/2}^9(0)| > 9.2 > 8$ and $-3/2 - i/2 \notin \mathcal{M}_{1/2,0}$ in `notMem_mandelbrotQR_half_zero_example`).

## Source & Attribution

- **Title**: *An analogue of Green's Functions for Quasiregular Maps*
- **Author(s)**: Mark Broderius, Alastair N. Fletcher
- **Copyright**: Copyright © 2024 Mark Broderius, Alastair N. Fletcher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.11256v1 (`arXiv:2408.11256v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All mathematical definitions, lemmas, propositions, and theorems in `BF_greens.tex` (Sections 1–7) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including first-principles Lean proofs of the paper's cited analytic and topological prerequisites and adjusted formulations of the three minor statement discrepancies documented in [Formalization Notes](#formalization-notes):

1. **Preliminaries (Section 2)**: Planar Stoïlow decomposition (Theorem 2.2), coordinate formulas and homogeneity relations (Eq. (2.1)) for $h_{K,\theta}$ and $H_{K,\theta,c} = P_c \circ h_{K,\theta}$, bounded-orbit radius $(2K^2)^{-1}$ for $c = 0$ (Lemma 2.3), quadratic growth bounds near infinity (Lemma 2.4), quasiconformal Böttcher conjugacy near infinity (Theorem 2.5, citing Fletcher–Fryer 2012 Theorem 2.1), and the Riemann–Hurwitz formula for proper spherical quasiregular maps between finite-Jordan-boundary domains (Theorem 2.6, citing Fletcher–Goodman 2010 Corollary 5.2).
2. **Dynamical Green's Function (Section 3, Theorem 1.1)**: Starlikeness of $BO(H_{K,\theta,0})$ about $0$ (Lemma 3.1), radial boundary parametrization $b_{K,\theta}(\phi)$ (Definition 3.2), radial gauges $\tau_{K,\theta,0}$ and $\tau_{K,\theta,c}$ (Definitions 3.3 and 3.6) semiconjugating $H_{K,\theta,c}$ to squaring (Lemmas 3.5 and 3.7), backward-orbit exhaustion $I(H_{K,\theta,c}) = O^-(U)$ (Lemma 3.9), and global extension of $G_{K,\theta,c} : \mathbb{C} \to \mathbb{R}_{\ge 0}$ (Definition 3.8 and Theorem 1.1).
3. **Equipotentials & Connectivity Dichotomy (Section 4, Theorem 1.2)**: Equipotential sets $E_{K,\theta,c}(t)$ and superlevel sets $U_{K,\theta,c}(t)$ (Definition 4.1), iterate covariance (Lemma 4.2), boundary characterization $E(t) = \partial U(t)$ (Lemma 4.3), Jordan-curve, finite-closed-curve, and bounded-component nesting properties for all $t > 0$ (Lemma 4.4), simple connectivity and single-component equipotentials for $c \in \mathcal{M}_{K,\theta}$ (Lemma 4.5), $2^m$-component equipotentials and $2^m$-connectedness of $U_{K,\theta,c}(t)$ for $c \notin \mathcal{M}_{K,\theta}$ and every $0 < t < t_0$ including the critical level $t = t_0 / 2^m$ (Lemma 4.6, with Jordan-curve boundaries for $t \ne t_0 / 2^m$), and the dichotomy that $\partial I(H_{K,\theta,c})$ is connected when $c \in \mathcal{M}_{K,\theta}$ and has uncountably many connected components when $c \notin \mathcal{M}_{K,\theta}$ (Theorem 1.2).
4. **Periodic Points & Real Slice (Section 5, Theorem 1.3)**: Pigeonhole cylinder-trapping argument showing that if $c \notin \mathcal{M}_{K,\theta}$ and $H_{K,\theta,c}$ has at least $2^n + 1$ periodic points of period $n$, then $\partial I(H_{K,\theta,c})$ is not totally disconnected and hence not a Cantor set (Theorem 1.3), together with the real-parameter fixed-point count (see [Formalization Notes](#formalization-notes)), the real Mandelbrot slice $\mathcal{M}_{K,0} \cap \mathbb{R} = [-2/K^2, (4K^2)^{-1}]$ for all $K > 1$ (`real_mandelbrotQR_zero_phase_iff`), and for $K > 4$ (ensuring $((2K)^{-1} - 1/4, -2/K^2) \ne \emptyset$) explicit real parameters outside $\mathcal{M}_{K,0}$ with four fixed points and non-totally-disconnected $\partial I(H_{K,0,c})$ (`exists_four_fixedPts_notMem_mandelbrotQR`, `exists_real_param_not_totallyDisconnected_of_four_lt`).
5. **Fixed-Point Classification (Section 6, Theorem 6.5)**: Eigenvalue sectors $S_K^\pm$ and equal-eigenvalue lines $L_K^\pm$ (Lemma 6.1), neutral ellipse $\gamma_K$ (Lemma 6.2), saddle ellipses $E_K^\pm$ (Lemma 6.3), tangency intersections (Lemma 6.4), and the sharp interior/closure fixed-point classification (Theorem 6.5, see [Formalization Notes](#formalization-notes)).
6. **Examples & Local Stable Manifold (Section 7, Theorem 1.4 & Proposition 7.1)**: Global fixed-point upper bound $\le 4$ (Theorem 1.4 (a)), attracting fixed point outside $\mathcal{M}_{K,\theta}$ for $H_{1/2, 0, -3/2 - i/2}$ and its conjugate $H_{2, \pi/2, -3/8 - i/8}$ (Theorem 1.4 (b)), general saddle fixed-point existence for every $(K, \theta)$, total disconnectedness of $BO(H_{5, 0, -0.1}) \cap \mathbb{R}$, and construction of an open neighborhood $\mathcal{N} \ni z_0 = \frac{1 + \sqrt{11}}{50}$ and regular $C^\infty$ local stable curve $W^S$ (`ContDiffOn ℝ ∞`, where `(∞ : ℕ∞)` denotes $C^\infty$ smoothness in Mathlib) satisfying both $\mathrm{comp}_{z_0}(BO(H_{5, 0, -0.1}) \cap \mathcal{N}) = W^S$ (Proposition 7.1, `BF_greens.tex` line 877) and $\mathrm{comp}_{z_0}(BO(H_{5, 0, -0.1})) \cap \mathcal{N} = W^S$ (Theorem 1.4 (c), `BF_greens.tex` line 183), while respecting the `BF_greens.tex` line 896 remark that it remains open whether the *entire* unlocalized component $\mathrm{comp}_{z_0}(BO(H_{5,0,-0.1}))$ outside $\mathcal{N}$ coincides with $W^S$.

## Module Map

### General Library Modules (`PaperLib/`)

- `PaperLib.Analysis.CoronaCauchyBeltrami.GlobalStoilow`: `Complex.beltramiCoeff_of_differentiableAt`, `Complex.beltramiCoeff_affineBeltramiMap`, `Complex.IsPlanarQuasiregular`, `Complex.isGlobalBeltramiCoeff_beltramiCoeff`, base-case decompositions (`Complex.exists_stoilow_decomposition_of_differentiable`, `Complex.exists_stoilow_decomposition_affineBeltramiMap`), planar Stoïlow decomposition (`Complex.stoilow_decomposition`, `Complex.IsPlanarQuasiregular.exists_stoilow_decomposition`, `Complex.exists_normalized_stoilow_decomposition`), and factorization characterization (`Complex.isPlanarQuasiregular_iff_exists_comp_differentiable`).
- `PaperLib.Topology.JordanCurve.JordanDomainCover`: planar unicoherence, Šura-Bura frontier component injection (`Topology.uncountable_connectedComponents_frontier_of_compact_connected_compl`), Euler characteristic of finite-Jordan-boundary spherical domains, and the topological Riemann–Hurwitz formula.

### Paper Modules (`Papers/arxiv-2408.11256/`)

- `Papers/arxiv-2408.11256.lean`: top-level umbrella importing all modules below.
- `Papers/arxiv-2408.11256/Prelims.lean`: `stretchMap`, `qrQuad`, Beltrami dilatation, `escapingSet`, `boundedOrbitSet`, `mandelbrotQR`, and Lemmas 2.3–2.4.
- `Papers/arxiv-2408.11256/RiemannHurwitz.lean`: `IsQuasiregularOnSphere`, local power normal form, and Theorem 2.6.
- `Papers/arxiv-2408.11256/BottcherContraction.lean` & `Papers/arxiv-2408.11256/Bottcher.lean`: weighted $C^1$ contraction and Theorem 2.5.
- `Papers/arxiv-2408.11256/GreenFunction.lean`: Lemma 3.1, Definitions 3.2, 3.3, 3.6, 3.8, Lemmas 3.4, 3.5, 3.7, 3.9, and Theorem 1.1.
- `Papers/arxiv-2408.11256/Equipotentials.lean`: Definition 4.1, Lemma 4.2, Lemma 4.3, Lemma 4.4 (a), open/connectedness of $U(t)$, and Lemma 4.4 (c) (including bounded-component nesting).
- `Papers/arxiv-2408.11256/EquipotentialsConnectedness.lean`: Riemann sphere extension `onePointQrQuad` and local power degree at $\infty$.
- `Papers/arxiv-2408.11256/ConnectivityDichotomy.lean`: annulus covering lifts and Jordan-curve preimage components.
- `Papers/arxiv-2408.11256/EquipotentialRiemannHurwitz.lean`: spherical superlevel domains and Riemann–Hurwitz connectivity identity.
- `Papers/arxiv-2408.11256/EquipotentialTopology.lean`: Lemma 4.5 and super-critical regime ($t \ge t_0$) of Lemma 4.6.
- `Papers/arxiv-2408.11256/EquipotentialCurves.lean`: planar Jordan-curve preimage decomposition and general-$t$ Lemma 4.4 (b).
- `Papers/arxiv-2408.11256/EquipotentialDisconnected.lean`: sub-critical regime ($0 < t < t_0$) of Lemma 4.6, including $2^m$-connectedness at $t = t_0 / 2^m$.
- `Papers/arxiv-2408.11256/BoundedOrbitDichotomy.lean`: Theorem 1.2.
- `Papers/arxiv-2408.11256/RealSlice.lean`: Section 5 real-parameter fixed-point count and real Mandelbrot slice (see [Formalization Notes](#formalization-notes)).
- `Papers/arxiv-2408.11256/PeriodicPoints.lean`: Theorem 1.3 and real-slice non-total-disconnectedness application.
- `Papers/arxiv-2408.11256/FixedPointClassification.lean`: Lemmas 6.1–6.4, sharp Theorem 6.5, and boundary counterexamples (see [Formalization Notes](#formalization-notes)).
- `Papers/arxiv-2408.11256/Examples.lean`: Theorem 1.4 (a), Theorem 1.4 (b) (see [Formalization Notes](#formalization-notes)), general saddle fixed-point existence, and total disconnectedness of $BO(H_{5, 0, -0.1}) \cap \mathbb{R}$.
- `Papers/arxiv-2408.11256/StableManifoldRegularity.lean`: $C^1$, $C^m$, and $C^\infty$ smoothness bootstrap for one-dimensional contractive functional equations (`contraction_hasDerivAt_of_fixedPt`, `linear_contraction_contDiffOn`, `stable_graph_contDiffOn_infty`).
- `Papers/arxiv-2408.11256/ExampleStableManifold.lean`: Proposition 7.1 and Theorem 1.4 (c), proving $C^\infty$ smoothness (`ContDiffOn ℝ ∞`) and both $\mathrm{comp}_{z_0}(BO \cap \mathcal{N}) = W^S$ and $\mathrm{comp}_{z_0}(BO) \cap \mathcal{N} = W^S$.
