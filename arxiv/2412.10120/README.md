# An $O(N)$ Algorithm for Solving the Smallest Enclosing Sphere Problem in the Presence of Degeneracies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Netzer Moriya**, *An $O(N)$ Algorithm for Solving the Smallest Enclosing Sphere Problem in the Presence of Degeneracies* (`arXiv:2412.10120v1`).

## Formalization Notes

All references below are to the compiled text of `main.tex` (`arXiv:2412.10120v1`). Every main theorem of the paper holds once extreme vertices are distinguished from general boundary points of $\mathrm{conv}(P)$ and ties in directional/projected extrema are broken lexicographically or via fiber extremity.

### 1. Topological Boundary vs. Extreme Points of the Convex Hull (`Definition 2`, Section 3.1, lines 200–202; Section 5.3, line 312)

#### Note

In Section 3.1 (`Definition 1` and `Definition 2`, `main.tex`, lines 193–202), after defining $P_{ch} = \mathrm{conv}(P)$, the text writes:
> *"All points of $P_{ch}$ that lie on its boundary are extreme points of $P_{ch}$."*

Similarly, Section 5.3 (`\subsection{Convex Hull Simplification}`, `main.tex`, line 312) writes
\[
  P_{ch} = \{p \in P \mid p \text{ lies on the boundary of } \mathrm{conv}(P)\}
\]
while referring to the set of vertices of $\mathrm{conv}(P)$.

In $\mathbb{R}^3$, even when $P$ is finite and $\mathrm{conv}(P)$ is full-dimensional (having nonempty topological interior), any point lying in the relative interior of a $1$-dimensional edge or $2$-dimensional facet of $\mathrm{conv}(P)$ belongs to the topological boundary $\partial \mathrm{conv}(P)$ without being an extreme point (vertex) of $\mathrm{conv}(P)$. (In degenerate coplanar or collinear configurations, $\mathrm{interior}(\mathrm{conv}(P)) = \emptyset$, so $\partial \mathrm{conv}(P) = \mathrm{conv}(P)$.)

#### Counterexample on genuine carriers

Let $P \subset \mathbb{R}^3$ be the five-point set
\[
  P = \{(0, 0, 0),\ (0, 0, 1),\ (1, 1, 0),\ (1, -1, 0),\ (1, 0, 0)\},
\]
and let $q = (1, 0, 0) \in P$.
- Every standing assumption of the paper is satisfied: $P$ is finite and nonempty, and $\mathrm{conv}(P)$ is a non-degenerate $3$-dimensional tetrahedron containing $(1/2, 0, 1/4)$ in its topological interior (`errataWitnessSet_interior_nonempty`).
- The midpoint $q = (1, 0, 0) = \frac{1}{2}(1, 1, 0) + \frac{1}{2}(1, -1, 0)$ lies on the topological frontier $\partial \mathrm{conv}(P)$ (`errataMidpoint_mem_frontier`), yet $q$ is not an extreme point of $\mathrm{conv}(P)$ (`errataMidpoint_not_mem_convexHullVertices`).

Verified in Lean in [`EquivalenceAndDegeneracy.lean`](Papers/arxiv_2412_10120/EquivalenceAndDegeneracy.lean):
- `Papers.arxiv_2412_10120.errataWitnessSet_interior_nonempty`
- `Papers.arxiv_2412_10120.errataMidpoint_mem_frontier`
- `Papers.arxiv_2412_10120.errataMidpoint_not_mem_convexHullVertices`

#### Amended statements

Defining $P_{ch}$ as the extreme-point vertex finset $P \cap \mathrm{ext}(\mathrm{conv}(P))$ (`convexHullVertices P`), every vertex of $\mathrm{conv}(P)$ lies on $\partial\mathrm{conv}(P)$ (`convexHullVertices_subset_frontier`), $\mathrm{conv}(P_{ch}) = \mathrm{conv}(P)$ (`convexHull_convexHullVertices`), and the Smallest Enclosing Sphere of $P$ coincides with that of both $P_{ch}$ and $P \cap \partial\mathrm{conv}(P)$ (`ses_step1_boundary_eq`, `ses_eq_ses_convexHullVertices`).

---

### 2. Directional Maximizers and Projection Fiber Tie-Breaking (`Section 4.3`, lines 269–286; `Lemma 5`, Section 6.1.4, lines 373–378; `Lemma 6` proof, line 401)

#### Note

1. In Section 6.1.4 (`Lemma 5`, `main.tex`, lines 373–378), the text states:
   > *"All extreme points in any direction $\mathbf{d}$ of $P$ are vertices of $P_{ch}$. Proof: Let $\mathbf{d}$ be a direction vector. The point $p \in P$ maximizing $p \cdot \mathbf{d}$ lies on the convex hull $P_{ch}$ by definition of convex hull as the set of extreme points."*
2. In Section 4.3 (`\subsection{Proof of $P_s \subseteq P_{ch}$}`, Step 2, `main.tex`, lines 277–279, together with line 365 defining projected extreme points as coordinate maximizers/minimizers), the text states:
   > *"Each extreme point in $\pi_k(P)$ corresponds to at least one point in $P$ that projects onto it. Let $p_{ext} \in P$ be such a point. Since $p_{ext}$ contributes to an extreme point of $\pi_k(P_{ch})$, $p_{ext} \in P_{ch}$..."*
   Similarly, the proof of `Lemma 6` (`main.tex`, line 401) writes: *"Since $P_{\text{new}}$ is not a vertex of $P_{ch}$, it cannot be a vertex of $\pi_{K_i}(P_{ch})$."*

When a supporting hyperplane $\{x \in \mathbb{R}^3 \mid \langle x, \mathbf{d}\rangle = \max_{p \in P}\langle p, \mathbf{d}\rangle\}$ meets $\mathrm{conv}(P)$ along an edge or $2$-dimensional facet containing a non-vertex point $q \in P$, or when a projection fiber $\pi_k^{-1}(y) \cap P$ collapses an edge or facet onto a $2$-dimensional vertex $y$ of $\mathrm{conv}(\pi_k(P))$, a non-vertex point $q \in P$ can maximize $\langle \cdot, \mathbf{d}\rangle$ and project onto a vertex of $\mathrm{conv}(\pi_k(P))$ without belonging to $P_{ch}$.

#### Counterexample on genuine carriers

On the same five-point full-dimensional set $P = \{(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, -1, 0), (1, 0, 0)\}$ with $q = (1, 0, 0) \notin P_{ch}$:
- For $\mathbf{d} = (1, 0, 0)$, $q$ attains the global maximum $\langle q, \mathbf{d}\rangle = 1$ over $P$ (`errataMidpoint_maximizes_e1`).
- Under orthogonal projection $\pi : \mathbb{R}^3 \to \mathbb{R}^2$ onto the $xz$-plane ($\pi(x, y, z) = (x, z)$), $\pi(q) = (1, 0)$ is an extreme point (vertex) of $\mathrm{conv}(\pi(P)) = \mathrm{conv}\{(0, 0), (0, 1), (1, 0)\}$ (`errataMidpoint_proj_mem_extremePoints_xz`), even though $q \notin P_{ch}$.

Verified in Lean in [`EquivalenceAndDegeneracy.lean`](Papers/arxiv_2412_10120/EquivalenceAndDegeneracy.lean):
- `Papers.arxiv_2412_10120.errataMidpoint_maximizes_e1`
- `Papers.arxiv_2412_10120.errataMidpoint_proj_mem_extremePoints_xz`
- `Papers.arxiv_2412_10120.errataMidpoint_not_mem_convexHullVertices`

#### Amended statements

- **Directional extremality (`Lemma 5`)**: Every strict (unique) maximizer of $p \mapsto \langle p, \mathbf{d}\rangle$ on $P$ belongs to $P_{ch}$ (`unique_maximizer_mem_convexHullVertices`), for every $\mathbf{d}$ the maximizing subset of $P$ contains at least one vertex of $P_{ch}$ (`exists_maximizer_mem_convexHullVertices`), and conversely every vertex of $P_{ch}$ is strictly exposed by some unit direction $\mathbf{d}$ (`exists_unit_strict_maximizer_of_mem_convexHullVertices`).
- **Projection selection (`Section 4.3`)**: Every $2$-dimensional extreme point of $\mathrm{conv}(\pi_f(P))$ admits at least one preimage in $P_{ch}$ (`exists_vertex_preimage_of_mem_extremePoints_planeProj`), every preimage in $P$ lies in $P_{ch}$ whenever $\pi_f$ is injective on $P$ (`forall_preimage_mem_convexHullVertices_of_injOn`), and breaking ties lexicographically along an adapted orthonormal frame using `frameLexKey` with tertiary normal coordinate $\langle p, f.\mathbf{n}\rangle$ (`planeExtremePoints`) guarantees $P_s \subseteq P_{ch}$ unconditionally (`projectedSubset_subset_convexHullVertices`).
- **Interior exclusion (`Lemma 6`)**: Every point in the strict topological interior $\mathrm{interior}(\mathrm{conv}(P))$ projects into $\mathrm{interior}(\mathrm{conv}(\pi_f(P)))$ by openness of $\pi_f$, and hence is excluded from both raw coordinate extrema and $P_s$ (`planeProj_mem_interior_of_mem_interior`, `not_mem_extremePoints_planeProj_of_mem_interior`, `not_isPlaneCoordExtreme_of_mem_interior`, `not_mem_projectedSubset_of_strict_interior`).

---

### 3. Six-Plane Symmetric Projection Family (`Section 6.2`, `main.tex`, line 433)

In Section 6.2 (`main.tex`, line 433), the paper uses the three principal planes ($xy$, $xz$, $yz$) and the three diagonal planes ($x=y$, $y=z$, $z=x$). Because each projection plane extracts four extreme points by maximizing and minimizing two chosen orthonormal in-plane coordinates (`main.tex`, lines 365, 489), choosing axis-aligned in-plane axes such as $\bigl(\tfrac{1}{\sqrt{2}}(1, 1, 0),\ (0, 0, 1)\bigr)$ on $x=y$ with $(\pm u, \pm v)$ maximization would collapse edge ties onto $(1, 1, 1)$ and $(-1, -1, -1)$ on the unit cube. Rotating the in-plane axes by $45^\circ$ inside each diagonal plane—namely $\bigl(\tfrac{1}{2}, \tfrac{1}{2}, \pm \tfrac{1}{\sqrt{2}}\bigr)$ on $x=y$ (`diagXYFrame`), $\bigl(\pm \tfrac{1}{\sqrt{2}}, \tfrac{1}{2}, \tfrac{1}{2}\bigr)$ on $y=z$ (`diagYZFrame`), and $\bigl(\tfrac{1}{2}, \pm \tfrac{1}{\sqrt{2}}, \tfrac{1}{2}\bigr)$ on $z=x$ (`diagZXFrame`)—preserves the exact planes $x=y$, $y=z$, $z=x$ and captures all eight vertices of `unitCubeVertices` (`projectedSubset_unitCube_sixSymmetricFrames`, `projectedSubset_cubical_sixSymmetricFrames`).

---

### 4. Practical Plane Bounds $K_{\min}/K_{\max}$ and Operation-Count Model (`Section 6.2`, lines 415–466; `Section 7`, lines 469–516)

1. **Heuristic $K_{\min} = c_1 N^{1/4}$ vs. $|P_s| \le 4 K$ (`Section 6.2`, lines 437–441)**: Since each projection plane contributes at most four points to $P_s$ (`card_projectedSubset_le`), exact vertex capture $P_s = P_{ch}$ forces $|P_{ch}| \le 4 K$ (`min_planes_lower_bound`). Consequently, when $|P_{ch}| \ge c_0 \sqrt{|P|}$ ($c_0 > 0$), no $K \le c_1 |P|^{1/4}$ planes can capture all vertices of $P_{ch}$ for sufficiently large $|P|$ (`not_capture_of_le_kMinRegular_of_sqrt_vertices`). The formalization establishes exact $K = 6$ capture on symmetric cubical and octahedral clouds (`projectedSubset_cubical_sixSymmetricFrames`, `projectedSubset_octahedron_sixSymmetricFrames`), proves the comparison `kMinRegular_le_kMaxRegular` and `kMinRegular_isBigO_kMaxRegular` between `kMinRegular` and `kMaxRegular`, and proves the converse vertex bound `vertex_bound_from_kMaxRegular`.
2. **Complexity analysis (`Section 7`, lines 469–516)**: The $O(K N)$ / $O(N)$ runtime analysis is formalized via explicit three-stage arithmetic operation counts (`projectCloudOps`, `extremeScanOps`, `collectSubsetOps`, `totalAlgorithmOps`) together with `Asymptotics.IsBigO` bounds (`totalAlgorithmOps_isBigO_fixed_K`, `totalAlgorithmOps_isBigO_prod`).

## Source & Attribution

- **Title**: *An $O(N)$ Algorithm for Solving the Smallest Enclosing Sphere Problem in the Presence of Degeneracies*
- **Author(s)**: Netzer Moriya
- **Copyright**: Copyright © 2024 Netzer Moriya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.10120 (`arXiv:2412.10120v1`); arXiv cs.CG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, lemma, theorem, geometric reduction, and computational complexity bound in `arXiv:2412.10120v1` (`main.tex`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical Euclidean inner-product spaces `EuclideanSpace ℝ (Fin 3)` and `EuclideanSpace ℝ (Fin 2)` inside `namespace Papers.arxiv_2412_10120`.

Specifically:
- **Exact convex geometry and Smallest Enclosing Spheres (SES)**: The convex hull $\mathrm{conv}(P)$, extreme vertex finset $P_{ch} = P \cap \mathrm{ext}(\mathrm{conv}(P))$, orthogonal projections $\pi_{\mathbf{n}}(p) = p - \langle p, \mathbf{n}\rangle \mathbf{n}$ and 2D frame projections $\pi_f : \mathbb{R}^3 \to \mathbb{R}^2$, and the unique SES center and radius are modeled directly on Euclidean inner-product spaces and Bruhat–Tits circumcenters.
- **Tie-breaking and boundary vs. extreme points**: As detailed in `## Formalization Notes`, identifying $P_{ch}$ with all points of $P$ on the topological boundary $\partial\mathrm{conv}(P)$ or selecting arbitrary fiber/coordinate maximizers without tie-breaking fails when a supporting hyperplane meets $\mathrm{conv}(P)$ along an edge or facet containing non-vertex points of $P$. Our formalization proves both the exact counterexamples on a full-dimensional 3D point cloud (`errataWitnessSet`) and the amended theorems (lexicographic 3D frame tie-breaking `lexMaxPoint` / `planeExtremePoints`, vertex fiber preimage existence, and uniqueness under fiber injectivity).
- **Algorithmic complexity**: The three stages of the preprocessing algorithm (projecting $N$ points onto $K$ planes, scanning $N$ points for four directional extrema per plane, and collecting at most $4K$ points into $P_s$) are formalized via explicit step-count functions (`projectCloudOps`, `extremeScanOps`, `collectSubsetOps`, `totalAlgorithmOps`) together with `Asymptotics.IsBigO` bounds establishing both $O(K N)$ joint complexity and $O(N)$ linear complexity for bounded $K$.

## Module Mapping

| Paper Section (`main.tex`) | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 3 (`\subsection{Preliminary Definitions and Lemmas}`, Definitions 1–2, Lemma 1) & Section 6.2 frames | `Papers/arxiv_2412_10120/Defs.lean` | Orthonormal plane frames (`PlaneFrame`, `PlaneFrame.expand`, `PlaneFrame.norm_sq_eq`, `PlaneFrame.coord_injective`), spherical parameterization (`sphericalFrame`), six-plane symmetric frames (`sixSymmetricFrames`, `xyFrame`, `xzFrame`, `yzFrame`, `diagXYFrame`, `diagYZFrame`, `diagZXFrame`), orthogonal and 2D plane projections (`orthProj3`, `planeProj`, `planeProj_surjective`, `isOpenMap_planeProj`), convex-hull preservation under linear maps and projections (Lemma 1: `image_convexHull_linearMap`, `image_convexHull_orthProj3`, `image_convexHull_planeProj`), convex hull `convexHullSet` (`mem_convexHullSet_iff_exists_sum`), extreme vertex finset `convexHullVertices` (`coe_convexHullVertices`, `convexHull_convexHullVertices`, `convexHullVertices_subset_frontier`), Smallest Enclosing Sphere predicate `IsSmallestEnclosingSphere` and unique center/radius (`sesCenter`, `sesRadius`, `existsUnique_smallestEnclosingSphere`), lexicographic 3D frame selection (`lexMaxPoint`, `frameLexKey`, `planeExtremePoints`), and projected subset $P_s$ (`projectedSubset`, `card_projectedSubset_le`). |
| Sections 2.1–2.2, Section 4 (Theorem 1, Lemmas 2–4, $P_s \subseteq P_{ch}$), & Section 5 (Degeneracy avoidance) | `Papers/arxiv_2412_10120/EquivalenceAndDegeneracy.lean` | Equivalence of SES for $P$ and $P_{ch}$ (Theorem 1 and Steps 1–3: `ses_step1_boundary_eq`, `ses_sdiff_non_extreme`, `ses_step2_encapsulates`, `ses_step3_unique_minimal`, `ses_eq_ses_convexHullVertices`, `isSmallestEnclosingSphere_iff_convexHullVertices`), inclusion $P_s \subseteq P_{ch}$ (`lexMaxPoint_mem_convexHullVertices`, `planeExtremePoints_subset_convexHullVertices`, `projectedSubset_subset_convexHullVertices`), 2D extreme-point vertex preimages (`exists_vertex_preimage_of_mem_extremePoints_planeProj`, `forall_preimage_mem_convexHullVertices_of_injOn`), frontier confinement of raw coordinate extrema (`not_mem_interior_of_isPlaneCoordExtreme`, `mem_frontier_of_isPlaneCoordExtreme`), exclusion of non-extreme and interior points (`not_mem_projectedSubset_of_not_mem_convexHullVertices`, `not_mem_projectedSubset_of_mem_interior`), affine-span containment (`sesCenter_mem_affineSpan`), Carathéodory support subsets (`exists_support_vertices_card_le_finrank_succ`, four-vertex 3D SES theorem `exists_four_support_vertices_ses`, three-vertex coplanar reduction `coplanar_exists_three_support_vertices_ses`, two-vertex midpoint collinear reduction `collinear_exists_two_support_vertices_ses`, `collinear_ses_eq_midpoint`), and full-dimensional formalization notes counterexamples (`errataWitnessSet`, `errataMidpoint`). |
| Section 6.1 (Lemma 5, Theorem 2, Lemma 6), Section 6.2 ($K_{\min}/K_{\max}$), & Section 7 (Complexity analysis) | `Papers/arxiv_2412_10120/ConvergenceAndComplexity.lean` | Hyperplane exposure and directional extremality of vertices (Lemma 5: `exists_unit_strict_maximizer_of_mem_convexHullVertices`, `unique_maximizer_mem_convexHullVertices`, `exists_maximizer_mem_convexHullVertices`), asymptotically dense frame sequences (`IsAsymptoticallyDenseFrames`, constructive spherical-grid realization `exists_isAsymptoticallyDenseFrames`), eventual exact equality $P_s = P_{ch}$ and convergence as $K \to \infty$ (Theorem 2: `projectedSubset_eventually_eq_convexHullVertices`, `projectedSubset_tendsto_convexHullVertices`, `hausdorffDist_projectedSubset_tendsto_zero`, `ses_projectedSubset_eventually_eq`), strict interior exclusion (Lemma 6: `planeProj_mem_interior_of_mem_interior`, `not_mem_extremePoints_planeProj_of_mem_interior`, `not_isPlaneCoordExtreme_of_mem_interior`, `not_mem_projectedSubset_of_strict_interior`), six-plane symmetric capture on cubes and octahedra (`projectedSubset_unitCube_sixSymmetricFrames`, `projectedSubset_cubical_sixSymmetricFrames`, `projectedSubset_octahedron_sixSymmetricFrames`), lower bound `min_planes_lower_bound`, regular-regime scaling bounds `kMinRegular` ($c_1 N^{1/4}$) and `kMaxRegular` ($c_2 \sqrt{N}$) with `not_capture_of_le_kMinRegular_of_sqrt_vertices`, three-stage operation counts (`projectCloudOps`, `extremeScanOps`, `collectSubsetOps`, `totalAlgorithmOps`, `totalAlgorithmOps_isBigO_fixed_K`, `totalAlgorithmOps_isBigO_prod`), and end-to-end intended-domain benchmark (`exists_intendedDomain_ses_benchmark`). |
