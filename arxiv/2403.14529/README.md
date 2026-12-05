# Polynomial Convexity with Degree Bounds (`arXiv:2403.14529v1`)

This directory contains the Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Marko Slapar, *"Polynomial convexity with degree bounds"* (`arXiv:2403.14529v1`, `main.tex`).

All formalizable definitions, propositions, lemmas, examples, and remarks in Sections 1–4 are verified in Lean 4, with five literal statement discrepancies addressed by explicit counterexample theorems under standard Lean axioms: four (Proposition 9 at `main.tex:359–370`, Remark 10 real-valued angle sum at `main.tex:446–455`, configuration-space locus openness/real-algebraicity in Proposition 13 at `main.tex:496–497`, and unit-circle criterion `(ii)` in Proposition 14 at `main.tex:530`) are proved under repaired hypotheses alongside their literal counterexamples, while the $n$-polynomial convexity claim for arbitrary convex-dependent $(n + 1)$-point sets (Proposition 12, `main.tex:467–469`) is proved for $n \le 3$ and does not hold in general for $n \ge 4$, as shown by an explicit $5$-point counterexample (`Papers.arxiv_2403_14529.refute_convexDependent_proposition`). See [Formalization Notes](#formalization-notes) for details.

## Source & Attribution

- **Title**: *Polynomial convexity with degree bounds*
- **Author(s)**: Marko Slapar
- **Copyright**: Copyright © 2024 Marko Slapar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14529 (`arXiv:2403.14529v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Five literal claims in `main.tex` (`arXiv:2403.14529v1`) are formally refuted by complete theorems under standard Lean axioms in `namespace Papers.arxiv_2403_14529`:

1. **Convex-dependent $(n+1)$-point configurations (Proposition 12, `main.tex:467–469`, `arXiv:2403.14529v1`)** — `Papers.arxiv_2403_14529.refute_convexDependent_proposition` (and explicit $n = 4$ witness `Papers.arxiv_2403_14529.not_isPolynomiallyConvexDeg₁_erratum2Points` in [PointsNonConvexErratum.lean](Papers/arxiv_2403_14529/PointsNonConvexErratum.lean)): the proposition that every $(n + 1)$-point distinct non-convex-independent set in $\mathbb{C}$ is $n$-polynomially convex holds for $n = 2, 3$ (`Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_not_convexIndependent_two`, `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_not_convexIndependent_three`), but fails for $n \ge 4$ because Remark 10 / Lemma 8 determines chordal angle sums modulo $2\pi$ rather than as $\pi$. No downstream results in the paper depend on the $n \ge 4$ case (subsequent configuration-space results at `main.tex:496–513` hold independently). See [Formalization Notes](#formalization-notes).
2. **Literal real-valued equality in Remark 10 (`main.tex:446–455`, `arXiv:2403.14529v1`)** — `Papers.arxiv_2403_14529.refute_remark10_literal` (with explicit $n = 4$ witness `Papers.arxiv_2403_14529.erratum_remark10_edge_angle_sum_ne_pi` in [PointsNonConvexErratum.lean](Papers/arxiv_2403_14529/PointsNonConvexErratum.lean)): on `erratum2Points` with $w = 0$ and chord $z_0 z_3$, all half-plane non-collinearity hypotheses hold (with all $\epsilon_j = +1$), yet the literal $\mathbb{R}$-valued signed angle sum equals $3\pi \neq \pi$. The repaired congruence modulo $2\pi$ is proved in `Papers.arxiv_2403_14529.angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁` ([PointsHull.lean](Papers/arxiv_2403_14529/PointsHull.lean)). See [Formalization Notes](#formalization-notes).
3. **Convex-polygon angle-sum equivalence (Proposition 9, `main.tex:359–370`, `arXiv:2403.14529v1`)** — `Papers.arxiv_2403_14529.refute_proposition9_literal` (with square and vertex witnesses `Papers.arxiv_2403_14529.erratum1_square_counterexample`, `Papers.arxiv_2403_14529.erratum1_vertex_counterexample` in [PointsPolygon.lean](Papers/arxiv_2403_14529/PointsPolygon.lean)): literal `main.tex:363` excludes $j = i - 1$ from the sum and omits the assumption $w \notin K$ from $\mathrm{conv}(K)$. The repaired equivalence under $j \neq i, i + 1$ and $w \in \mathrm{conv}(K) \setminus K$ is proved in `Papers.arxiv_2403_14529.mem_polyHullDeg₁_convexPolygon_iff_angle_sum`. See [Formalization Notes](#formalization-notes).
4. **Openness and closed-complement of $n$-convexity in configuration spaces (Proposition 13, `main.tex:496–497`, `arXiv:2403.14529v1`)** — `Papers.arxiv_2403_14529.refute_openness_isPolynomiallyConvexDegOne_configSet`, `Papers.arxiv_2403_14529.refute_openness_isPolynomiallyConvexDegOne_unorderedConfig`, `Papers.arxiv_2403_14529.refute_realAlgebraic_nonConvexConfigSet`, and `Papers.arxiv_2403_14529.refute_realAlgebraic_nonConvexUnorderedConfig` in [ConfigurationCounterexamples.lean](Papers/arxiv_2403_14529/ConfigurationCounterexamples.lean) and [ConfigurationVieta.lean](Papers/arxiv_2403_14529/ConfigurationVieta.lean): for $n = 2$ the non-$2$-convex locus has full dimension $6$ and is open rather than $0$-codimensional/closed (`Papers.arxiv_2403_14529.not_isOpen_isPolynomiallyConvexDeg₁_two_configSet`), and for $n = 3$ the boundary family $\{1, i, -1, -ti\}$ leaves the non-$3$-convex locus non-closed (`Papers.arxiv_2403_14529.not_isClosed_not_isPolynomiallyConvexDeg₁_three_configSet`). The repaired semialgebraicity of dimension $n + 4$, local closedness, and $(n + 4)$-dimensional $C^\infty$ embedded submanifold structure in the canonical Vieta manifold structures are proved in [ConfigurationMap.lean](Papers/arxiv_2403_14529/ConfigurationMap.lean), [ConfigurationOrdered.lean](Papers/arxiv_2403_14529/ConfigurationOrdered.lean), [ConfigurationSemialgebraic.lean](Papers/arxiv_2403_14529/ConfigurationSemialgebraic.lean), and [ConfigurationVieta.lean](Papers/arxiv_2403_14529/ConfigurationVieta.lean). See [Formalization Notes](#formalization-notes).
5. **Unit-circle criterion `(ii)` without `i ≠ j` (Proposition 14, `main.tex:530`, `arXiv:2403.14529v1`)** — `Papers.arxiv_2403_14529.refute_circleProp_ii_literal` (with witness `Papers.arxiv_2403_14529.erratum4_circle_counterexample` on $\{1, i, e^{5\pi i / 4}\}$ in [UnitCircleCriteria.lean](Papers/arxiv_2403_14529/UnitCircleCriteria.lean)): without $i \neq j$, $\Delta_0 + \Delta_0 \le \pi$ holds for $n = 2$ on a non-$2$-convex triple. The repaired criterion with $i \neq j$ is proved in `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_exists_add_gap_le`. See [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source lines | Content |
| :--- | :--- | :--- |
| [Papers/arxiv_2403_14529.lean](Papers/arxiv_2403_14529/) | `main.tex` | Root export of all 18 submodules |
| [Section1.lean](Papers/arxiv_2403_14529/Section1.lean) | `main.tex:145–218` | Stolzenberg's Oka theorem, degree-bounded hulls, degree-1 convexity, Remark 3 projective duality (`K^*`), planar Oka 1-hulls |
| [TorusKnotGeometry.lean](Papers/arxiv_2403_14529/TorusKnotGeometry.lean) | `main.tex:261–298` | $(p, -q)$-torus knot geometry, Fourier degree lower bound, quadratic level-set avoidance |
| [Section2.lean](Papers/arxiv_2403_14529/Section2.lean) | `main.tex:219–299` | Quadratic convexity in $\mathbb{R}^2 \subset \mathbb{C}^2$, sharp $p + q$ bound for torus knots, $K_2, K_3, K_4$ |
| [PointsHull.lean](Papers/arxiv_2403_14529/PointsHull.lean) | `main.tex:300–358, 446–455` | Cardinality $\le n$ interpolation, Lemma 8, collinearity, uniqueness, Remark 10 mod $2\pi$ |
| [PointsPolygon.lean](Papers/arxiv_2403_14529/PointsPolygon.lean) | `main.tex:359–442` | Convex polygons (Proposition 9), repaired equivalence, square/vertex counterexamples |
| [PointsTriangles.lean](Papers/arxiv_2403_14529/PointsTriangles.lean) | `main.tex:457–462` | Acute/non-acute triangles, orthocenters, 4-point $2$-convexity (Example 11) |
| [PointsNonConvexErratum.lean](Papers/arxiv_2403_14529/PointsNonConvexErratum.lean) | `main.tex:446–491` | Convex-dependent sets ($n \le 3$ proofs, $n = 4$ counterexample/refutation) and Remark 10 literal equality refutation |
| [ConfigurationCounterexamples.lean](Papers/arxiv_2403_14529/ConfigurationCounterexamples.lean) | `main.tex:492–497` | Vieta homeomorphism on `Sym ℂ (n + 1)` and openness/closedness/real-algebraic refutations ($n = 2, 3$) |
| [ConfigurationMap.lean](Papers/arxiv_2403_14529/ConfigurationMap.lean) | `main.tex:499–513` | Normalized rational map $F$, exact Jacobian determinant $n! \prod F_k / z_k$, submanifold $S'$ |
| [ConfigurationOrdered.lean](Papers/arxiv_2403_14529/ConfigurationOrdered.lean) | `main.tex:498–513` | Continuity of the extra hull point $w_Z$ and $C^\infty$ submanifold structure on $S_{\mathrm{ord}}$ |
| [ConfigurationSemialgebraic.lean](Papers/arxiv_2403_14529/ConfigurationSemialgebraic.lean) | `main.tex:492–513` | Regular $(n+1)$-gon nonemptiness, ordered semialgebraicity/dim $n + 4$, canonical Vieta `ChartedSpace` manifolds, quotient local diffeomorphism |
| [ConfigurationVieta.lean](Papers/arxiv_2403_14529/ConfigurationVieta.lean) | `main.tex:492–513` | Vieta semialgebraicity/dim $n + 4$, embedded $C^\infty$ submanifolds in `Sym ℂ (n + 1)` / `Sym.configSet` / `UnorderedConfigurationSpace`, Vieta algebraic refutations |
| [UnitCircleAngles.lean](Papers/arxiv_2403_14529/UnitCircleAngles.lean) | `main.tex:515–525` | Thales subtended-angle simplification and $n$-angle sufficiency on $S^1$ |
| [UnitCircleCriteria.lean](Papers/arxiv_2403_14529/UnitCircleCriteria.lean) | `main.tex:520–580` | Thales circles $\|w - c_j\| = r_j$, criteria `(i)–(iii)`, and `(ii)` refutation/repair |
| [UnitCircleNearBoundary.lean](Papers/arxiv_2403_14529/UnitCircleNearBoundary.lean) | `main.tex:582–583` | Regular $(n+1)$-gons, small-gap estimate, universal near-boundary hull family |
| [UnitCircleArcs.lean](Papers/arxiv_2403_14529/UnitCircleArcs.lean) | `main.tex:585–591, 684` | Circular arcs $A_\alpha$, $2$-convexity for $\alpha < \pi/4$, Chebyshev uniqueness of $z^n$ on $A_\alpha$ and compact $A \subset S^1$ |
| [JordanArcBase.lean](Papers/arxiv_2403_14529/JordanArcBase.lean) | `main.tex:594–682` | Circular arc radii $r_n$, half-gaps $\alpha_n$, smooth collar bridges, upper graph smoothness up to endpoints, and bounded variation |
| [JordanArcExample.lean](Papers/arxiv_2403_14529/JordanArcExample.lean) | `main.tex:594–682` | Rectifiable Jordan arc smooth away from $0$ (up to and including endpoints) failing finite polynomial convexity |

## Key Formalization Notes

- **Canonical carriers**: Degree-bounded polynomial/geometric/Oka hulls (`PaperLib.Analysis.Complex.PolynomialHull.{DegreeHull,DegreeOne,Stolzenberg}`), complex projective space (`TauCeti.Topology.ComplexProjectiveSpace.Charts`), oriented convex polygons (`PaperLib.Geometry.Polygon.Convex.{Basic,WeylMinkowski,FanDissection}`), configuration spaces (`PaperLib.Topology.Sym.Configuration`, `PaperLib.Topology.ConfigurationSpace.Unordered`), pullback manifolds and embedded submanifolds (`TauCeti.Geometry.Manifold.PullbackGroupoid`, `PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic`), semialgebraic dimension (`TauCeti.Geometry.RealAlgebraic.Semialgebraic.*`), and smooth transitions / bounded variation (`TauCeti.Analysis.SpecialFunctions.SmoothTransition`, `Mathlib.Topology.EMetricSpace.BoundedVariation`).
- **Open question at `main.tex:596–597` and Chebyshev remark at `main.tex:684`**: The open question asking whether every smooth simple Jordan arc in $\mathbb{C}$ is finitely polynomially convex (`main.tex:596–597`) is posed as an open question in the source and answered in the negative within the rectifiable class (smooth away from $0$, up to and including endpoints) by [JordanArcExample.lean](Papers/arxiv_2403_14529/JordanArcExample.lean); the Chebyshev extremality and uniqueness of $z^n$ at `main.tex:684` are proved unconditionally under standard Lean axioms in [UnitCircleArcs.lean](Papers/arxiv_2403_14529/UnitCircleArcs.lean) for both $A_\alpha$ and arbitrary compact $A = \overline{A} \subset S^1$ containing $n + 1$ rotated $(n + 1)$-st roots of unity.
- **Local notation/index typos**: Minor local typographical slips in definitions, remarks, and proofs (e.g., $\mathcal{P}^g_d / V_0$ in Definition 2, `[APS, Remark 2.1.10]` phrasing in Remark 3, signs and indices in $F_k$ and $\partial F$, $\alpha < 2\pi/n$ vs $\pi - \alpha < \pi/n$ at `main.tex:587`, and $1/(2n^2)$ vs $1/(2(n+1)^2)$ in TikZ Figure 3) are documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

This section records the five statement discrepancies identified during the Lean 4 formalization of Marko Slapar, *"Polynomial convexity with degree bounds"* (`main.tex`, `arXiv:2403.14529v1`), along with their formal counterexample theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), repaired statements where applicable, and minor typographical/phrasing notes.

---

### 1. Index exclusion and vertex exclusion in Proposition 9 (`main.tex:359–370`)

- **Source statement (`main.tex:361–368`, `arXiv:2403.14529v1`)**: For a counter-clockwise convex $(n+1)$-gon $K = \{z_0, \dots, z_n\}$ ($n > 1$) and $w \in \mathrm{conv}(K)$, Proposition 9 writes $\alpha_{i,j}$ for $j \neq i - 1, i, i + 1$ ($n+1 := 0$) and asserts $w \in \mathcal{P}_n(K)$ iff $\beta_i + \sum_j \alpha_{i,j} = \pi$ for every $i = 0, \dots, n$.
- **Discrepancy**:
  1. Both the proof (`main.tex:381`, `390`, where $\sum_{i,j} \alpha_{i,j} = (n - 1)\pi$) and the subsequent proposition (`main.tex:480`) use $j \neq i, i + 1$ rather than $j \neq i - 1, i, i + 1$; dropping $j = i - 1$ lowers the sum by $\alpha_{i, i-1} > 0$.
  2. Vertices $w = z_k \in K$ belong to $\mathrm{conv}(K) \cap \mathcal{P}_n(K)$, yet at $i = k$ the triangle $\Delta z_k z_{k+1} z_k$ is degenerate with $\beta_k = 0$ (or, on the regular square, $\pi/4$ at $i = 1$ with sum $3\pi/4 < \pi$).
- **Formalized counterexamples and repair** ([PointsPolygon.lean](Papers/arxiv_2403_14529/PointsPolygon.lean)):
  - `Papers.arxiv_2403_14529.erratum1_square_counterexample`: on `regularSquareCCW` $= (1, i, -1, -i)$ ($n = 3$) and $w = 0 \in \mathrm{conv}(K) \setminus K$ with $0 \in \mathcal{P}_3(K)$, omitting $j = i - 1$ at $i = 0$ gives $\pi/2 + \pi/4 = 3\pi/4 \neq \pi$.
  - `Papers.arxiv_2403_14529.erratum1_vertex_counterexample`: on `regularSquareCCW`, $w = 1 \in K \subseteq \mathrm{conv}(K) \cap \mathcal{P}_3(K)$ gives angle sum $\pi/4 + \pi/4 + \pi/4 = 3\pi/4 \neq \pi$ at $i = 1$ even with $j \neq i, i+1$.
  - `Papers.arxiv_2403_14529.refute_proposition9_literal`: universal refutation of the literal printed statement.
  - `Papers.arxiv_2403_14529.mem_polyHullDeg₁_convexPolygon_iff_angle_sum`: repaired iff theorem for $w \in \mathrm{conv}(K) \setminus K$ and $j \neq i, i + 1$.

---

### 2. Literal real-valued equality in Remark 10 (`main.tex:446–455`)

- **Source statement (`main.tex:446–455`, `arXiv:2403.14529v1`)**: For an arbitrary chord $z_i z_k$ with $w$ and all $z_j$ ($j \neq i, k$) off the line through $z_i, z_k$, Remark 10 writes the literal $\mathbb{R}$-valued identity $\beta + \sum_{j \neq i, k} \epsilon_j \alpha_j = \pi$, where $\epsilon_j = +1$ if $z_j$ and $w$ lie on the same side of $z_i z_k$ and $-1$ otherwise.
- **Discrepancy**: Lemma 8 determines the sum of signed arguments only modulo $2\pi$, so $\beta + \sum_{j \neq i, k} \epsilon_j \alpha_j \equiv \pi \pmod{2\pi}$ (`angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁` in [PointsHull.lean](Papers/arxiv_2403_14529/PointsHull.lean)). When $n = 4$ (and all $\epsilon_j = +1$), the real sum can reach $3\pi$ instead of $\pi$.
- **Formalized counterexample, refutation, and repaired congruence** ([PointsHull.lean](Papers/arxiv_2403_14529/PointsHull.lean), [PointsNonConvexErratum.lean](Papers/arxiv_2403_14529/PointsNonConvexErratum.lean)):
  - `Papers.arxiv_2403_14529.angle_signed_sum_mod_two_pi_of_mem_polyHullDeg₁`: true equivalence/implication modulo $2\pi$ in `Real.Angle`.
  - `Papers.arxiv_2403_14529.erratum_remark10_edge_angle_sum_ne_pi`: explicit $n = 4$ witness on `erratum2Points` with $w = 0$ and chord $z_0 z_3$, where all half-plane non-collinearity hypotheses hold (with all $\epsilon_j = +1$), yet the real sum equals $3\pi \neq \pi$.
  - `Papers.arxiv_2403_14529.refute_remark10_literal`: universal refutation of the literal real-valued equality under standard Lean axioms.

---

### 3. Convex-dependent point sets for $n \ge 4$ (Proposition 12, `main.tex:465–491`)

- **Source statement (`main.tex:467–469`, `arXiv:2403.14529v1`)**: *"If $K$ is a set of $n + 1$ distinct points in $\mathbb{C}$ [printed `K`] that is not convex independent, then $K$ is $n$-polynomially convex."*
- **Discrepancy**:
  - The proof (`main.tex:478–490`) sums Remark 10 / Lemma 8 along the $k + 1$ boundary edges of $\mathrm{conv}(K)$, treating the condition mod $2\pi$ as exact equality to $\pi$ on every edge (`main.tex:478`), and omits the case of dependent points on a boundary edge of $\mathrm{conv}(K)$.
  - For $n = 2$ (collinear) and $n = 3$ ($n - k = 1$, at most $3$ positive angles per edge so the sum lies strictly in $(0, 3\pi)$ and boundary-edge dependence is ruled out), the conclusion holds.
  - For $n = 4$ (and hence every $n \ge 4$), an edge sum has $n \ge 4$ positive terms and can equal $3\pi$ instead of $\pi$ on two boundary edges, reaching total sum $3\pi + 3\pi + \pi = 7\pi$ (`main.tex:489` with $+4\pi$). Thus the general statement does not hold for $n \ge 4$.
- **Formalized counterexample, refutation, and valid cases** ([PointsNonConvexErratum.lean](Papers/arxiv_2403_14529/PointsNonConvexErratum.lean)):
  - `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_not_convexIndependent_two` and `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_not_convexIndependent_three`: positive proofs for $n = 2, 3$.
  - `Papers.arxiv_2403_14529.not_isPolynomiallyConvexDeg₁_erratum2Points`: explicit $5$-point configuration `erratum2Points` $= (1, i s, -i s, -5/3 + 4 i s, -5/3 - 4 i s)$ with $s = (3\sqrt{3})^{-1}$, verified injective and convex dependent (`z_1 = 5/8 z_0 + 5/16 z_3 + 1/16 z_4`), with $0 \in \mathcal{P}_4(K) \setminus K$ and positive rational Lagrange weights $(1/64, 39/80, 39/80, 3/640, 3/640)$ (`lagrangeEval_erratum2Points_zero`).
  - `Papers.arxiv_2403_14529.refute_convexDependent_proposition`: universal refutation of the proposition under standard Lean axioms (no downstream results depend on the $n \ge 4$ case).

---

### 4. Topological and algebraic nature of configuration-space loci (Proposition 13, `main.tex:496–513`)

- **Source statement (`main.tex:496–497`, `arXiv:2403.14529v1`)**: For $n > 1$, the set $\{c \in C_{n+1} \mid c \text{ is } n\text{-polynomially convex}\}$ is asserted to be the complement of an $(n+4)$-dimensional real algebraic subset of $C_{n+1}$, and $\{c \in \mathrm{UConf}_{n+1}(\mathbb{C}) \mid c \text{ is } n\text{-polynomially convex}\}$ is asserted to be open in $\mathrm{UConf}_{n+1}(\mathbb{C})$ and the complement of an $(n+4)$-dimensional real algebraic submanifold.
- **Discrepancy**: Lemma 8 cuts out the non-$n$-convex locus by *both* the $n$ equations $\mathrm{Im}(D_k / D_0) = 0$ and the $n$ strict inequalities $\mathrm{Re}(D_k / D_0) > 0$. Consequently, the non-$n$-convex locus is semialgebraic and locally closed (an $(n+4)$-dimensional $C^\infty$ embedded submanifold of $\mathrm{UConf}_{n+1}(\mathbb{C})$ and $C_{n+1}$ in the canonical Vieta algebraic manifold structure), rather than real algebraic or closed:
  - When $n = 2$, $3$-point configurations fail $2$-convexity iff they form a strictly acute triangle (`main.tex:457–461`), which is a *full-dimensional open* ($6$-dimensional in $\mathbb{R}^6$, i.e. $0$-codimensional) semialgebraic locus whose complement (collinear, right, and obtuse triangles) is not open (`{0, 1, i}` is a limit of acute `{0, 1, δ + i}`).
  - When $n = 3$, the family $\{1, i, -1, -ti\}$ is non-$3$-convex for $t \in (\sqrt{2} - 1, 1)$ with extra point $i(t-1)/(t+1)$, converging as $t \downarrow \sqrt{2} - 1$ to the $3$-convex configuration $\{1, i, -1, -(\sqrt{2}-1)i\}$ where $w_Z$ collides with $-(\sqrt{2}-1)i$, so the non-$3$-convex locus is not closed even in $\mathrm{UConf}_4(\mathbb{C})$.
- **Formalized counterexamples and repaired regularity** ([ConfigurationCounterexamples.lean](Papers/arxiv_2403_14529/ConfigurationCounterexamples.lean), [ConfigurationMap.lean](Papers/arxiv_2403_14529/ConfigurationMap.lean), [ConfigurationOrdered.lean](Papers/arxiv_2403_14529/ConfigurationOrdered.lean), [ConfigurationSemialgebraic.lean](Papers/arxiv_2403_14529/ConfigurationSemialgebraic.lean), [ConfigurationVieta.lean](Papers/arxiv_2403_14529/ConfigurationVieta.lean)):
  - `Papers.arxiv_2403_14529.not_isOpen_isPolynomiallyConvexDeg₁_two_configSet`, `not_isOpen_isPolynomiallyConvexDeg₁_two_unorderedConfig`, and `semialgebraicDim_nonConvex_three` ($= 6$).
  - `Papers.arxiv_2403_14529.not_isOpen_isPolynomiallyConvexDeg₁_three_configSet`, `not_isClosed_not_isPolynomiallyConvexDeg₁_three_configSet` (and `unorderedConfig` and `Sym` variants), `refute_openness_isPolynomiallyConvexDegOne_configSet`, `refute_openness_isPolynomiallyConvexDegOne_unorderedConfig`, plus Vieta real-algebraic refutations `not_isAlgebraicSet_vieta_nonConvexConfigSet_two`, `not_isAlgebraicSet_vieta_nonConvexConfigSet_three`, `not_isAlgebraicSet_vieta_nonConvexUnorderedConfig_two`, `not_isAlgebraicSet_vieta_nonConvexUnorderedConfig_three`, `refute_realAlgebraic_nonConvexSymSet`, `refute_realAlgebraic_nonConvexConfigSet`, `refute_realAlgebraic_nonConvexUnorderedConfig`, `refute_trace_isAlgebraicSet_nonConvexConfigSet`, and `refute_trace_isAlgebraicSet_nonConvexUnorderedConfig`.
  - Repaired theorems: `isSemialgebraic_nonConvexOrderedRealSet`, `semialgebraicDim_nonConvexOrderedRealSet` ($= n + 4$), `isSemialgebraic_nonConvexVietaRealSet`, `semialgebraicDim_nonConvexVietaRealSet` ($= n + 4$), `isLocalDiffeomorph_complex_configOfFn`, `isLocalDiffeomorph_real_configOfFn`, `isEmbeddedSubmanifold_nonConvexVietaSet`, `isEmbeddedSubmanifold_nonConvexSymSet`, `isEmbeddedSubmanifold_nonConvexConfigSet`, `isLocallyClosed_nonConvexConfigSet`, `isEmbeddedSubmanifold_nonConvexUnorderedConfig`, and `isLocallyClosed_nonConvexUnorderedConfig`.

---

### 5. Missing distinctness hypothesis `i ≠ j` in unit-circle criterion `(ii)` (Proposition 14, `main.tex:530`)

- **Source statement (`main.tex:530`, `arXiv:2403.14529v1`)**: *"If for any $i, j$, $(\phi_{j+1} - \phi_j) + (\phi_{i+1} - \phi_i)$ is less or equal $2\pi / n$, the set of points is $n$-polynomially convex."*
- **Discrepancy**: As the proof at `main.tex:535` shows ("at least one of the *other* angles $\phi_{k+1} - \phi_k$ has to be greater or equal to $2\pi/n$"), the intended statement requires $i \neq j$ (and $n > 1$). Without $i \neq j$, setting $i = j$ weakens the hypothesis to $\Delta_j \le \pi/n$, which does not force any other gap to be $\ge 2\pi/n$: for $n = 2$ and $\{1, i, e^{5\pi i / 4}\}$ ($\Delta_0 = \pi/2 \le \pi$, $\Delta_1 = 3\pi/4$, $\Delta_2 = 3\pi/4$), the point $(1 - \sqrt{2}/2)(1 + i)$ lies in $\mathcal{P}_2(K) \setminus K$.
- **Formalized counterexample and repair** ([UnitCircleCriteria.lean](Papers/arxiv_2403_14529/UnitCircleCriteria.lean)):
  - `Papers.arxiv_2403_14529.erratum4_circle_counterexample` and `Papers.arxiv_2403_14529.refute_circleProp_ii_literal`.
  - `Papers.arxiv_2403_14529.isPolynomiallyConvexDeg₁_of_exists_add_gap_le` (requiring $i \neq j$).

---

### 6. Minor typographical and phrasing notes

For completeness, the following local typographical slips and phrasing conventions in `arXiv:2403.14529v1` are handled explicitly when formalizing the corresponding statements and proofs:
- `main.tex:181, 184, 186, 191`: lowercase $p$ for polynomial $P$, $\mathcal{P}^g_d(K)$ printed once inside the Oka $d$-hull bullet and $z_0 \in H_s$ written $z_0 \in V_0$, and `C \ P` vs `C^n \ P` in `main.tex:232, 235`.
- `main.tex:209–210` (Remark 3 sentence 2, citing `[APS, Remark 2.1.10]`): states that $K \subset \mathbb{C}^n \subset \mathbb{CP}^n$ is Oka $1$-polynomially convex "if it is linearly convex and $K^* \subset \mathbb{CP}^{n*}$ is the convex hull of a connected set". Because $\mathbb{CP}^{n*}$ has no ambient affine convex hull, [Section1.lean](Papers/arxiv_2403_14529/Section1.lean) proves the exact necessary-and-sufficient characterization via the connected component of $H_\infty$ in $K^*$ (`isOkaPolynomiallyConvexDeg_one_iff_dual`, using `connectedComponentIn (dualCompl K) (inftyHyperplane n)`) together with the sufficient condition that $K$ is linearly convex and $K^*$ is connected (`isOkaPolynomiallyConvexDeg_one_of_linearlyConvex_of_isPreconnected`).
- `main.tex:500–511`: sign/factor omission in $F_k$ (whose actual value $D_k/D_0$ is $-z_k \prod_{j\neq k}(z_k - z_j) / \prod_{j\neq k}(1 - z_j)$) and swapped indices in the logarithmic derivatives $\partial F_k / \partial z_j$ (`main.tex:505, 509, 511`); proved cleanly in [ConfigurationMap.lean](Papers/arxiv_2403_14529/ConfigurationMap.lean) (`det_jacNormalizedRatMap`).
- `main.tex:587`: the proof of non-$n$-convexity of $A_\alpha$ ($\alpha > \frac{n-1}{n}\pi$) writes `α < 2π/n` in place of the complement gap $\pi - \alpha < \pi/n$; formalized cleanly via the complement reflection in [UnitCircleArcs.lean](Papers/arxiv_2403_14529/UnitCircleArcs.lean).
- `main.tex:590`: writes $p(x) = z^2 - 2e^{i\phi}z + e^{2i\phi}(a^2+1)$ for $p(z)$.
- `main.tex:603` vs Figure 3 (`main.tex:609–654`): the prose sets the radius of $K_n$ to $1/(2n^2)$ while the TikZ plot uses $1/(2(n+1)^2)$ and writes `cosd(200.5)` for $n = 3$; [JordanArcBase.lean](Papers/arxiv_2403_14529/JordanArcBase.lean) and [JordanArcExample.lean](Papers/arxiv_2403_14529/JordanArcExample.lean) follow the text's `1 / (2 * n ^ 2)`.
