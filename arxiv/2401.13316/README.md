# On the supporting quasi-hyperplane and separation theorem of geodesic convex sets with applications on Riemannian manifolds (`arXiv:2401.13316v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Li-wen Zhou, Ling-ling Liu, Chao Min, Yao-jia Zhang, and Nan-Jing Huang, *"On the supporting quasi-hyperplane and separation theorem of geodesic convex sets with applications on Riemannian manifolds"* (`arXiv:2401.13316v1`), together with machine-checked counterexamples and amended statements.

---

### 1. Geodesic Convexity of the Riemannian Distance Function Without Curvature or Normal-Neighborhood Hypotheses (Section 2: Lemma 2.6)

#### Source Location (`arXiv:2401.13316v1`)
- `main.tex`, Section 2, Lemma 2.6 (lines 267–271).

#### Note
Lemma 2.6 states on a general Riemannian manifold $M$ (without nonpositive sectional curvature or normal-neighborhood hypotheses) that:
1. the Riemannian distance $d : M \times M \to \mathbb{R}$ is a geodesically convex function with respect to the product Riemannian metric, i.e., for any geodesics $\gamma_1, \gamma_2 : [0, 1] \to M$ and $t \in [0, 1]$,
   $$d(\gamma_1(t), \gamma_2(t)) \le (1 - t)\, d(\gamma_1(0), \gamma_2(0)) + t\, d(\gamma_1(1), \gamma_2(1)),$$
   and
2. in particular, for any fixed $y \in M$, the distance function $d(\cdot, y) : M \to \mathbb{R}$ is geodesically convex.

The statement cites a Hadamard-manifold reference without carrying over its nonpositive sectional curvature and simple-connectedness / normal-neighborhood hypotheses. On Riemannian manifolds with positive sectional curvature (such as the unit 2-sphere $S^2$), neither $d(\cdot, y)$ nor $d(\cdot, \cdot)$ is geodesically convex, even along minimal geodesics of length $\pi < 2\pi$.

#### Lean Counterexample
In [DistanceConvexity.lean](Papers/arxiv_2401_13316/DistanceConvexity.lean), `Papers.arxiv_2401_13316.counterexample_p2_3_sphere` takes the unit 2-sphere $S^2 \subset \mathbb{R}^3$, the north pole $y = (0, 0, 1)$, and the equatorial great-circle geodesic $\gamma : [-\pi/2, \pi/2] \to S^2$ passing through $(-1, 0, 0)$ at $t = -\pi/2$, the south pole $(0, 0, -1)$ at $t = 0$, and $(1, 0, 0)$ at $t = \pi/2$. Then $0 = \frac{1}{2}(-\pi/2) + \frac{1}{2}(\pi/2)$, yet
$$d_{S^2}(\gamma(0), y) \ge 2 > \frac{\pi}{2} \ge \frac{1}{2}\, d_{S^2}(\gamma(-\pi/2), y) + \frac{1}{2}\, d_{S^2}(\gamma(\pi/2), y),$$
disproving both single-variable and two-variable geodesic convexity of $d$ without nonpositive sectional curvature.

#### Sharp Amended Statements
Both claims of Lemma 2.6 hold on normal neighborhoods of nonpositive sectional curvature and are proved in [Preliminaries.lean](Papers/arxiv_2401_13316/Preliminaries.lean) and [DistanceConvexity.lean](Papers/arxiv_2401_13316/DistanceConvexity.lean):
- `Papers.arxiv_2401_13316.isGeodesicConvexFunOn_dist_of_sectionalCurvature_nonpos` ([Preliminaries.lean](Papers/arxiv_2401_13316/Preliminaries.lean)): geodesic convexity of $x \mapsto d(x, y)$ on a normal ball $B_M(y, r)$ with nonpositive radial sectional curvature.
- `Papers.arxiv_2401_13316.dist_le_convexComb_of_sectionalCurvature_nonpos` ([DistanceConvexity.lean](Papers/arxiv_2401_13316/DistanceConvexity.lean)): joint two-geodesic convexity $d(\gamma_1(t), \gamma_2(t)) \le (1 - t)\, d(\gamma_1(0), \gamma_2(0)) + t\, d(\gamma_1(1), \gamma_2(1))$ for any pair of geodesic segments in a strongly geodesically convex neighborhood of nonpositive sectional curvature within the convexity radius.

---

### 2. Global Separation and Supporting Quasi-Hyperplanes for Merely Locally Geodesically Convex Sets (Section 3: Theorem 3.1, Corollary 3.1, and Theorem 3.2)

#### Source Location (`arXiv:2401.13316v1`)
- `main.tex`, Section 3:
  - Theorem 3.1 (lines 297–320),
  - Corollary 3.1 (lines 324–326),
  - Theorem 3.2 (lines 332–352).

#### Note
Theorem 3.1 assumes only that $C \subset M$ is locally geodesically convex (Definition 2.7) and $U$ is the metric-projection neighborhood of $\operatorname{cl}(C)$ from Lemma 2.3, and asserts that for any $y \in U \setminus \operatorname{cl}(C)$, setting $p = \operatorname{Pr}_{\operatorname{cl}(C)}(y)$, the inequality
$$\langle \exp_p^{-1} y, \exp_p^{-1} z \rangle_{T_p M} \le 0 < \langle \exp_p^{-1} y, \exp_p^{-1} y \rangle_{T_p M}$$
holds globally for **all** $z \in \operatorname{int}(\operatorname{cl}(C))$.

In the proof (lines 303–309), the authors write that *"for any $p, z \in \operatorname{cl}(C)$, the unique minimal geodesic $\gamma_{p, z}$ from $p$ to $z$ is in $\operatorname{cl}(C)$"*. However, local geodesic convexity (Definition 2.7) only guarantees strong geodesic convexity of $C \cap \operatorname{Bal}_M(x, \varepsilon(x))$ inside a small ball around each point $x \in \operatorname{cl}(C)$; it does not imply that $\operatorname{cl}(C)$ is connected or globally strongly geodesically convex, nor that $(p, z)$ lies in the domain of $\exp_p^{-1}$ for arbitrary $z \in \operatorname{int}(\operatorname{cl}(C))$. The same global quantification over all $z \in \operatorname{int}(\operatorname{cl}(C))$ propagates into Corollary 3.1 and Theorem 3.2.

#### Lean Counterexample
In [Separation.lean](Papers/arxiv_2401_13316/Separation.lean), `Papers.arxiv_2401_13316.counterexample_th3_1_global_locallyConvex` constructs $C = \overline{B}(z_1, d/4) \cup \overline{B}(z_2, d/4) \subset \mathbb{R}^2$ with $z_1 = (0, 0)$, $z_2 = (d, 0)$, and $d > 0$ small relative to the geodesic normal radius. Then $C$ is closed and locally geodesically convex, and $y = (d/4 + \eta, 0) \in U \setminus \operatorname{cl}(C)$ for small $\eta > 0$, yet **no** $p \in \operatorname{cl}(C)$ and $\alpha \in \mathbb{R}$ separate $y$ from both $z_1, z_2 \in \operatorname{int}(\operatorname{cl}(C))$: if $p \in \overline{B}(z_1, d/4)$ then $\langle y - p, z_2 - p \rangle > \langle y - p, y - p \rangle$, while if $p \in \overline{B}(z_2, d/4)$ then $\langle y - p, z_1 - p \rangle > \langle y - p, y - p \rangle$.

#### Sharp Amended Statements
Both the local version (valid for every closed locally geodesically convex set $C$ on a local normal neighborhood around $p = \operatorname{Pr}_{\operatorname{cl}(C)}(y)$) and the global version (when $\operatorname{cl}(C)$ is strongly geodesically convex and contained in the normal ball $B(p, r_{\mathrm{inj}}(p))$) hold and are proved in [Separation.lean](Papers/arxiv_2401_13316/Separation.lean):
- `Papers.arxiv_2401_13316.exists_separating_quasiHyperplane_local` and `exists_separating_quasiHyperplane_global` (Theorem 3.1),
- `Papers.arxiv_2401_13316.tangent_hyperplane_separates_of_quasiHyperplane` (Corollary 3.1),
- `Papers.arxiv_2401_13316.exists_supporting_quasiHyperplane_local` and `exists_supporting_quasiHyperplane_global` (Theorem 3.2).

---

### 3. Closedness of the Tangent Cone $T_C(p)$ and the $y = 0$ Case of the Sequential Radial-Limit Characterization (Section 4.1: Lemma 4.2 and Theorem 4.1)

#### Source Location (`arXiv:2401.13316v1`)
- `main.tex`, Section 4.1:
  - Lemma 4.2 (lines 364–379),
  - Theorem 4.1 (lines 382–396).

#### Note
1. **Non-closedness of $T_C(p)$**: Definition 2.8 (lines 235–237) defines the tangent cone $T_C(p)$ via radial interior directions:
   $$T_C(p) := \left\{v \in T_p M \;\middle|\; \exp_p\!\left(t \frac{v}{\|v\|}\right) \in \operatorname{int}(C) \text{ for some } 0 < t < \varepsilon(p)\right\} \cup \{0\}.$$
   Lemma 4.2 states that $y \in T_C(\bar{x})$ if and only if there exist $x^k \in \operatorname{int}(C)$ with $x^k \to \bar{x}$ and $\alpha_k \ge 0$ such that $y = \lim_{k \to \infty} \alpha_k \exp_{\bar{x}}^{-1} x^k$, and Theorem 4.1 concludes that $T_C(p)$ is closed and satisfies $T_C(p) = \operatorname{cl}(T_C(p)) = (N_C(p))^*$.
   Because $T_C(p)$ is defined using **strictly interior** points $\operatorname{int}(C)$ rather than $C$ itself, $T_C(p)$ is an open cone union $\{0\}$ and need **not** be closed, even when $C \subset \mathbb{R}^2$ is closed and strongly geodesically convex with nonempty interior: boundary tangent rays lie in $(N_C(p))^* = \operatorname{cl}(T_C(p))$ but not in $T_C(p)$. In the proof of Lemma 4.2 (lines 370–378), the authors take a single $x^0 \in \operatorname{int}(C)$ and define $x^k = \gamma_{\bar{x}, x^0}(\frac{1}{k+1})$, which only produces sequences along a single ray into $\operatorname{int}(C)$ rather than general sequences $\{x^k\} \subset \operatorname{int}(C)$ with $x^k \to \bar{x}$ (which characterize $\operatorname{cl}(T_C(\bar{x}))$, not $T_C(\bar{x})$).
2. **The $y = 0$ case in Lemma 4.2**: When $y = 0$, $0 \in T_C(\bar{x})$ holds by definition even if $\operatorname{int}(C) = \emptyset$ (for example, a singleton $C = \{\bar{x}\}$), whereas the existence of a sequence $x^k \in \operatorname{int}(C)$ with $x^k \to \bar{x}$ requires $\bar{x} \in \operatorname{cl}(\operatorname{int}(C))$.

#### Lean Counterexample
In [ConeDuality.lean](Papers/arxiv_2401_13316/ConeDuality.lean), `Papers.arxiv_2401_13316.counterexample_l4_2_th4_1_epigraph` considers the closed convex epigraph
$$C = \{(x_1, x_2) \in \mathbb{R}^2 \mid x_2 \ge x_1^2\}$$
at $p = (0, 0) \in C$ and the horizontal tangent vector $y = (1, 0)$. Every ray $t \mapsto (t, 0)$ ($t > 0$) exits $\operatorname{int}(C) = \{(x_1, x_2) \mid x_2 > x_1^2\}$, so $y \notin T_C(p)$, whereas $x^k = (\frac{1}{k+1}, \frac{2}{(k+1)^2}) \in \operatorname{int}(C)$ and $\alpha_k = k + 1$ give $\alpha_k (x^k - p) = (1, \frac{2}{k+1}) \to (1, 0) = y$, so $y \in \operatorname{cl}(T_C(p)) = (N_C(p))^*$. Hence $T_C(p)$ is not closed, $T_C(p) \neq (N_C(p))^*$, and the characterization in Lemma 4.2 describes $\operatorname{cl}(T_C(p))$ rather than $T_C(p)$.

#### Sharp Amended Statements
In [ConeDuality.lean](Papers/arxiv_2401_13316/ConeDuality.lean), we formalize the exact amended statements:
- `Papers.arxiv_2401_13316.mem_closure_tangentCone_iff_exists_tendsto` (Lemma 4.2): for any locally geodesically convex set $C \subseteq M$ and $p \in C \cap \operatorname{cl}(\operatorname{int}(C))$,
  $$y \in \operatorname{cl}(T_C(p)) \iff \exists (x_k)_{k \in \mathbb{N}} \text{ in } \operatorname{int}(C),\; \exists (\alpha_k)_{k \in \mathbb{N}} \text{ in } \mathbb{R}_{\ge 0},\; x_k \to p \land \alpha_k \exp_p^{-1} x_k \to y$$
  (with the converse direction `mem_closure_tangentCone_of_tendsto` requiring only $p \in C$).
- `Papers.arxiv_2401_13316.polarCone_normalCone_eq_closure_tangentCone` (Theorem 4.1): for any locally geodesically convex set $C \subseteq M$ and $p \in C$, $(N_C(p))^* = \operatorname{cl}(T_C(p))$ (and consequently Theorem 4.2, Lemma 4.3, and Theorem 4.4 hold verbatim without requiring $T_C(p)$ itself to be closed).

---

### 4. Closedness Hypothesis for the Normal-Cone Interior Criterion (Section 2: Remark 2.3)

#### Note
In [ConeDuality.lean](Papers/arxiv_2401_13316/ConeDuality.lean), `Papers.arxiv_2401_13316.mem_interior_iff_normalCone_eq_singleton_zero` formalizes the equivalence $p \in \operatorname{int}(C) \iff N_C(p) = \{0\}$ from Remark 2.3 under the additional hypothesis `hC_closed : IsClosed C` (so that $C = \operatorname{cl}(C)$ and a supporting quasi-hyperplane at $p \in \operatorname{bd}(C)$ yields a nonzero outward normal via `exists_supporting_quasiHyperplane_local`).

## Source & Attribution

- **Title**: *On the supporting quasi-hyperplane and separation theorem of geodesic convex sets with applications on Riemannian manifolds*
- **Author(s)**: Li-wen Zhou, Ling-ling Liu, Chao Min, Yao-jia Zhang, Nan-Jing Huang
- **Copyright**: Copyright © 2024 Li-wen Zhou, Ling-ling Liu, Chao Min, Yao-jia Zhang, Nan-Jing Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13316 (`arXiv:2401.13316v1`); arXiv `math.OC` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all definitions, lemmas, remarks, theorems, and corollaries of `arXiv:2401.13316v1` across Sections 2, 3, and 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), isolated inside `namespace Papers.arxiv_2401_13316` and built on canonical Riemannian manifold, geodesic, Whitehead convexity-radius, and metric-projection foundations from `TauCeti.Manifold` and `PaperLib.Geometry.Riemannian.GeodesicConvex.*`:

- **Section 2 (Preliminaries & Variational Inequalities)**: Definitions of manifold interior and boundary (Definition 2.1), tangent cone $T_C(p)$, polar cone, and normal cone $N_C(p)$ (Definition 2.8), remark equivalences $p \in \operatorname{int}(C) \iff T_C(p) = T_p M \iff N_C(p) = \{0\}$ (Remark 2.3, with `mem_interior_iff_normalCone_eq_singleton_zero` assuming `IsClosed C`), geodesic convexity of Riemannian distance (both jointly along pairs of geodesics and in a single variable) on normal neighborhoods of nonpositive sectional curvature alongside a round 2-sphere counterexample without curvature hypotheses (Lemma 2.6), and variational inequality characterizations of the metric projection onto closed locally geodesically convex sets (Lemmas 2.4–2.5).
- **Section 3 (Quasi-Hyperplanes & Separation Theorems)**: Quasi-hyperplanes $H(p, q, \alpha)$ (Definition 3.1), local separation (`exists_separating_quasiHyperplane_local`) and global separation (`exists_separating_quasiHyperplane_global`, Theorem 3.1), tangent-space hyperplane separation (Corollary 3.1), and local and global existence of supporting quasi-hyperplanes at boundary points of $\operatorname{cl}(C)$ (Theorem 3.2).
- **Section 4.1 (Tangent and Normal Cone Duality)**: Antitonicity of normal cones (Lemma 4.1), sequential radial-limit characterization of $\operatorname{cl}(T_C(\bar{x}))$ (Lemma 4.2), and bipolarity $(N_C(p))^* = \operatorname{cl}(T_C(p))$ (Theorem 4.1).
- **Section 4.2 (Constrained Riemannian Optimality Conditions)**: First-order necessary optimality condition $-\operatorname{grad} f(\bar{x}) \in N_S(\bar{x})$ for manifold optimization problems (Theorem 4.2), inclusion of the tangent cone in the linearization cone $T_S(\bar{x}) \subseteq C_S(\bar{x})$ (Lemma 4.3), Farkas' lemma for the polar of the linearization cone (Lemma 4.4), Fritz John necessary optimality conditions (Theorem 4.3), and Karush–Kuhn–Tucker (KKT) necessary optimality conditions under the Abadie-type constraint qualification $C_S(\bar{x}) \subseteq \operatorname{co}(T_S(\bar{x}))$ (Theorem 4.4), together with a concrete non-vacuity witness on $\mathbb{R}^2$ (`kkt_nonvacuity_witness_plane`).

Three mathematically necessary hypothesis refinements across Sections 2, 3, and 4.1—relating to nonpositive sectional curvature / normal-domain hypotheses for geodesic convexity of Riemannian distance (Lemma 2.6), global separation for disconnected locally geodesically convex sets (Theorem 3.1, Corollary 3.1, Theorem 3.2), and closedness of the tangent cone $T_C(p)$ / the $y = 0$ case of Lemma 4.2 (Lemma 4.2, Theorem 4.1)—are documented with formal Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Map

| Source Section (`arXiv:2401.13316v1`) | Lean Module | Key Declarations (`Papers.arxiv_2401_13316.*`) |
|:--- |:--- |:--- |
| Root export barrel | [Papers/arxiv-2401.13316.lean](Papers/arxiv_2401_13316/) | Re-exports `Preliminaries`, `DistanceConvexity`, `VariationalInequality`, `Separation`, `ConeDuality`, `Optimality` |
| Section 2 (Defs 2.1, 2.8, Lemma 2.6) | [Preliminaries.lean](Papers/arxiv_2401_13316/Preliminaries.lean) | `manifoldInterior`, `manifoldBoundary`, `radialInteriorDirections`, `tangentCone`, `polarCone`, `normalCone`, `polarCone_convexHull`, `bundleLogVec`, `isGeodesicConvexFunOn_dist_of_sectionalCurvature_nonpos` |
| Section 2 (Lemma 2.6 joint convexity & sphere counterexample) | [DistanceConvexity.lean](Papers/arxiv_2401_13316/DistanceConvexity.lean) | `dist_riemannianExp_smul_le_of_sectionalCurvature_nonpos`, `dist_le_convexComb_of_sectionalCurvature_nonpos`, `counterexample_p2_3_sphere` |
| Section 2 (Lemmas 2.4–2.5, Remark 2.3) | [VariationalInequality.lean](Papers/arxiv_2401_13316/VariationalInequality.lean) | `inner_bundleLogVec_le_zero_of_mem_radialInteriorDirections`, `riemannianExp_smul_mem_diff_of_metricProj_eq`, `exists_pos_metricProj_riemannianExp_eq`, `mem_interior_iff_tangentCone_eq_univ`, `bundleLogVec_mem_normalCone_of_mem_diff` |
| Section 3 (Def 3.1, Thm 3.1, Cor 3.1, Thm 3.2) | [Separation.lean](Papers/arxiv_2401_13316/Separation.lean) | `quasiHyperplane`, `exists_separating_quasiHyperplane_local`, `exists_separating_quasiHyperplane_global`, `tangent_hyperplane_separates_of_quasiHyperplane`, `exists_supporting_quasiHyperplane_local`, `exists_supporting_quasiHyperplane_global`, `counterexample_th3_1_global_locallyConvex` |
| Section 4.1 (Lemmas 4.1–4.2, Thm 4.1, Remark 2.3) | [ConeDuality.lean](Papers/arxiv_2401_13316/ConeDuality.lean) | `tangentCone_mono`, `normalCone_anti`, `mem_closure_tangentCone_iff_exists_tendsto`, `tangentConeProperCone`, `polarCone_normalCone_eq_closure_tangentCone`, `mem_interior_iff_normalCone_eq_singleton_zero`, `counterexample_l4_2_th4_1_epigraph` |
| Section 4.2 (Thm 4.2, Lemmas 4.3–4.4, Thms 4.3–4.4) | [Optimality.lean](Papers/arxiv_2401_13316/Optimality.lean) | `hasDerivAt_comp_riemannianExp_smul`, `neg_mgradient_mem_normalCone_of_isLocalMinOn`, `activeConstraints`, `linearizationCone`, `tangentCone_subset_linearizationCone`, `polarCone_linearizationCone_eq`, `fritzJohn_of_isLocalMinOn_ieqmop`, `kkt_of_isLocalMinOn_ieqmop`, `kkt_nonvacuity_witness_plane` |

Supporting reusable Riemannian geodesic-convexity foundations live in `PaperLib.Geometry.Riemannian.GeodesicConvex.{GeodesicFlow,Whitehead,MetricProjection}`.
