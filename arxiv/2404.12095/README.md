# Convex Sequence and Convex Polygon (`arXiv:2404.12095v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Angshuman R. Goswami and István Szalkai**, *"Convex Sequence and Convex Polygon"* (`arXiv:2404.12095v1`, 18 April 2024).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing **Angshuman R. Goswami and István Szalkai**, *"Convex Sequence and Convex Polygon"* (`arXiv:2404.12095v1`), together with the corresponding planar counterexamples and repaired Lean 4 characterizations.

---

### 1. Vertical Endpoint Orientation in Section 1, Remark 1.3

- **Source location**: `arXiv:2404.12095v1`, Section 1, Remark 1.3 (`main.tex`, lines 257–264).
- **Informal statement in `arXiv:2404.12095v1`**: Remark 1.3 states that in Theorem 1.2, strict monotonicity $x_1 < \dots < x_n$ can be relaxed at the endpoints to
  $$x_1 \le x_2 < x_3 < \dots < x_{n-1} \le x_n,$$
  and asserts that when $x_1 = x_2$ (or symmetrically $x_{n-1} = x_n$, or both simultaneously), the points $P_1, \dots, P_n$ still configure an $n$-sided convex polygon in the lower chord half-plane provided the slope inequality (4) holds.
- **Note**: Two boundary conditions are left implicit when endpoint abscissae coincide:
  1. When $x_1 = x_2$ or $x_{n-1} = x_n$, the endpoint difference quotients $\frac{y_2 - y_1}{x_2 - x_1}$ or $\frac{y_n - y_{n-1}}{x_n - x_{n-1}}$ have zero denominator, so finite consecutive slope inequalities apply only to adjacent segment pairs with strictly increasing abscissae ($x_i < x_{i+1} < x_{i+2}$); for $n = 3$, one also requires $x_1 < x_3$ so that $P_1, P_2, P_3$ do not all lie on a single vertical line.
  2. Even when all $n$ points are pairwise distinct, all edges are nondegenerate, $x_1 < x_n$, and all consecutive non-vertical segments have strictly increasing slopes, an initial vertical segment $x_1 = x_2$ must be directed **downward** ($y_2 < y_1$) and a final vertical segment $x_{n-1} = x_n$ must be directed **upward** ($y_{n-1} < y_n$) in order for the polygon to lie below the closing chord $\overline{P_1 P_n}$ without self-crossing. Indeed, if $x_1 = x_2$ and $y_1 < y_2$, then $P_2 = (x_1, y_2)$ lies strictly above $P_1 = (x_1, y_1)$, so the closing segment $\overline{P_n P_1}$ passes below $P_2$ and crosses $\overline{P_2 P_3}$.
- **Lean 4 counterexample (`Papers/arxiv_2404_12095/HalfSpacePolygons.lean`)**:
  `Papers.arxiv_2404_12095.remark13Counterexample` (`Papers.arxiv_2404_12095.remark13Counterexample_spec`) defines the four distinct planar points
  $$P_1 = (0, 0), \quad P_2 = (0, 2), \quad P_3 = (1, 0), \quad P_4 = (2, 1)$$
  in `EuclideanSpace ℝ (Fin 2)`. Their abscissae satisfy $0 \le 0 < 1 < 2$, all edges are nondegenerate, and the two non-vertical consecutive segments $\overline{P_2 P_3}$ and $\overline{P_3 P_4}$ have strictly increasing slopes $-2 \le 1$. Nevertheless, $P_2 = (0, 2)$ lies outside the lower chord half-plane $\{ (x, y) \mid y \le \frac{1}{2} x \}$, the opposite edges $\overline{P_2 P_3}$ and $\overline{P_4 P_1}$ intersect at $(\frac{4}{5}, \frac{2}{5})$ (`Papers.arxiv_2404_12095.mem_edgeSet_inter_remark13Counterexample`), `¬ remark13Counterexample.IsSimple ℝ`, and `¬ remark13Counterexample.IsWeaklyConvex stdPlaneOrientation`.
- **Amended Lean 4 statement (`Papers/arxiv_2404_12095/HalfSpacePolygons.lean`)**:
  `Papers.arxiv_2404_12095.isWeaklyPosConvex_iff_endpointRelaxed` and `Papers.arxiv_2404_12095.isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_endpointRelaxed` prove that for $n \ge 3$, $x_1 \le x_2 < x_3 < \dots < x_{n-1} \le x_n$, and $x_1 < x_n$, $P$ forms a weakly convex $n$-gon in `lowerChordHalfPlane (P ⟨0, _⟩) (P ⟨n - 1, _⟩)` if and only if:
  1. $x_1 = x_2 \implies y_2 < y_1$,
  2. $x_{n-1} = x_n \implies y_{n-1} < y_n$, and
  3. every triple of consecutive vertices with $x_i < x_{i+1} < x_{i+2}$ satisfies $\frac{y_{i+1} - y_i}{x_{i+1} - x_i} \le \frac{y_{i+2} - y_{i+1}}{x_{i+2} - x_{i+1}}$.

  `Papers.arxiv_2404_12095.rotate_three_unitSquarePolygon_endpointRelaxed` instantiates this characterization on the cyclically shifted unit square $((0, 1), (0, 0), (1, 0), (1, 1))$ where both vertical endpoint equalities hold simultaneously.

---

### 2. "Strictly Monotone" vs. "Strictly Increasing" Abscissae in Section 2, Theorems 2.3 and 2.4

- **Source location**: `arXiv:2404.12095v1`, Section 2, Theorem 2.3 (, `main.tex`, lines 290–293) and Theorem 2.4 (, `main.tex`, lines 296–298).
- **Informal statements in `arXiv:2404.12095v1`**:
  - Theorem 2.3 states that if $\langle x_i \rangle_{i=1}^n$ is *strictly monotone* and concave while $\langle y_i \rangle_{i=1}^n$ is convex and increasing, then $P_1, \dots, P_n$ form a convex polygon (citing Proposition 2.1  and Theorem 1.2 ).
  - Theorem 2.4 states that if $\langle x_i \rangle_{i=1}^n$ is *strictly monotone* and convex while $\langle y_i \rangle_{i=1}^n$ is convex with $y_{i+1} - y_i \le 0$ for all $i \in \{1, \dots, n - 1\}$, then $P_1, \dots, P_n$ form a convex polygon (citing Proposition 2.2  and Theorem 1.2 ).
- **Note**: In the Introduction (`main.tex`, line 142) and in Propositions 2.1 and 2.2 (`main.tex`, lines 278 and 286), $\langle x_i \rangle$ is assumed **strictly increasing** ($x_1 < \dots < x_n$), and the sharpness remark immediately following Proposition 2.1 (`main.tex`, line 285) notes that positivity of $x_i - x_{i-1}$ cannot be dropped. When $\langle x_i \rangle_{i=1}^n$ is **strictly decreasing** ($x_1 > \dots > x_n$), reversing the sign of $x_{i+1} - x_i$ breaks the discrete slope monotonicity step in Propositions 2.1 and 2.2: consecutive segment slopes need not be monotone in either direction, and an interior vertex $P_k$ can lie strictly inside the convex hull of the remaining vertices so that $P_1, \dots, P_n$ fail to form a convex polygon under either orientation.
- **Lean 4 counterexamples (`Papers/arxiv_2404_12095/SequencePolygons.lean`)**:
  - For Theorem 2.3: `Papers.arxiv_2404_12095.thm23DecreasingXCounterexample` (`Papers.arxiv_2404_12095.thm23DecreasingXCounterexample_spec`) defines the four distinct points
    $$P_1 = (0, 0), \quad P_2 = (-1, 2), \quad P_3 = (-3, 5), \quad P_4 = (-6, 20)$$
    in `EuclideanSpace ℝ (Fin 2)`. Here $\langle x_i \rangle = (0, -1, -3, -6)$ is strictly decreasing and strictly concave (`differences` $-1, -2, -3$), and $\langle y_i \rangle = (0, 2, 5, 20)$ is strictly increasing and strictly convex (`differences` $2, 3, 15$). Yet
    $$P_2 = \frac{21}{30} P_1 + \frac{8}{30} P_3 + \frac{1}{30} P_4,$$
    so $P_2$ is not an extreme point of $\mathrm{conv}\{P_1, P_2, P_3, P_4\}$ (`Papers.arxiv_2404_12095.apply_one_notMem_extremePoints_thm23DecreasingXCounterexample`) and `¬ thm23DecreasingXCounterexample.IsWeaklyConvex stdPlaneOrientation`.
  - For Theorem 2.4: `Papers.arxiv_2404_12095.thm24DecreasingXCounterexample` (`Papers.arxiv_2404_12095.thm24DecreasingXCounterexample_spec`) defines the four distinct points
    $$P_1 = (0, 20), \quad P_2 = (-3, 5), \quad P_3 = (-5, 2), \quad P_4 = (-6, 0)$$
    in `EuclideanSpace ℝ (Fin 2)`. Here $\langle x_i \rangle = (0, -3, -5, -6)$ is strictly decreasing and strictly convex (`differences` $-3, -2, -1$), and $\langle y_i \rangle = (20, 5, 2, 0)$ is strictly decreasing ($y_{i+1} - y_i < 0$) and strictly convex (`differences` $-15, -3, -2$). Yet
    $$P_3 = \frac{1}{30} P_1 + \frac{8}{30} P_2 + \frac{21}{30} P_4,$$
    so $P_3$ is not an extreme point of $\mathrm{conv}\{P_1, P_2, P_3, P_4\}$ (`Papers.arxiv_2404_12095.apply_two_notMem_extremePoints_thm24DecreasingXCounterexample`) and `¬ thm24DecreasingXCounterexample.IsWeaklyConvex stdPlaneOrientation`.
- **Amended Lean 4 statements (`Papers/arxiv_2404_12095/SequencePolygons.lean`)**:
  Replacing "strictly monotone" with `StrictMono (fun i : Fin n ↦ P i 0)` (with $n \ge 3$ as in Section 1) restores both theorems in weak and strict form:
  - Theorem 2.3: `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConcaveFinSeq`, `Papers.arxiv_2404_12095.isWeaklyConvex_of_strictMono_isConcaveFinSeq`, `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isStrictConcaveFinSeq`, and `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isConcaveFinSeq_isStrictConvexFinSeq`.
  - Theorem 2.4: `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConvexFinSeq`, `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConvexFinSeq_antitone`, `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isStrictConvexFinSeq`, and `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isConvexFinSeq_isStrictConvexFinSeq`.

## Source & Attribution

- **Title**: *Convex Sequence and Convex Polygon*
- **Authors**: Angshuman Robin Goswami (Angshuman R. Goswami) and István Szalkai (Department of Mathematics, University of Pannonia, Veszprém, Hungary)
- **Copyright**: Copyright © 2024 Angshuman Robin Goswami and István Szalkai, retained under the source paper license below
- **Source**: [https://arxiv.org/abs/2404.12095](https://arxiv.org/abs/2404.12095) (formalized version: `arXiv:2404.12095v1`, `arXiv math.MG`, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2404_12095.lean` and `Papers/arxiv_2404_12095/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2404.12095v1`, translating its definitions, lemmas, propositions, theorems, remarks, and examples into machine-checked Lean 4 statements and proofs. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, corollary, proposition, theorem, remark, and counterexample in `arXiv:2404.12095v1` is formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars.

Planar polygons, piecewise-linear interpolants, and convex sequences are represented directly on standard Euclidean and affine types:

- **Planar polygons and half-spaces**: `Polygon (EuclideanSpace ℝ (Fin 2)) n` equipped with the standard right-handed orientation `EuclideanGeometry.stdPlaneOrientation`, closed and open left edge half-planes (`Polygon.closedEdgeHalfPlane`, `Polygon.openEdgeHalfPlane`), oriented weak and strict positive convexity (`Polygon.IsWeaklyPosConvex`, `Polygon.IsStrictlyPosConvex`), unoriented weak and strict convexity (`Papers.arxiv_2404_12095.IsWeaklyConvex`, `Papers.arxiv_2404_12095.IsStrictlyConvex`), convex hulls (`Polygon.hull`), extreme points (`Set.extremePoints`), simplicity (`Polygon.IsSimple`), and signed area (`Polygon.signedArea`).
- **Piecewise-linear nodal interpolation and planar epigraphs**: `TauCeti.polygonalInterp`, consecutive segment slopes `Papers.arxiv_2404_12095.nodalSlope`, planar epigraphs `Papers.arxiv_2404_12095.planarEpigraph`, and planar hypographs `Papers.arxiv_2404_12095.planarHypograph`.
- **Sequential convexity and concavity**: infinite (`ℕ → ℝ`) and finite (`Fin n → ℝ`) convex and concave real sequences (`Papers.arxiv_2404_12095.IsConvexRealSeq`, `Papers.arxiv_2404_12095.IsConcaveRealSeq`, `Papers.arxiv_2404_12095.IsConvexFinSeq`, `Papers.arxiv_2404_12095.IsConcaveFinSeq`), contiguous sub-sequence predicates (`Papers.arxiv_2404_12095.IsConvexFinSubseq`, `Papers.arxiv_2404_12095.IsConcaveFinSubseq`), and equivalences with `TauCeti.IsConvexSeq`.

Because the paper studies weak consecutive-slope inequalities $\frac{y_i - y_{i-1}}{x_i - x_{i-1}} \le \frac{y_{i+1} - y_i}{x_{i+1} - x_i}$ alongside strict $2$-dimensional $n$-gons whose $n$ vertices are all extreme points of the convex hull, the formalization provides **both**:

1. The exact weak half-plane characterizations (`Papers.arxiv_2404_12095.IsWeaklyConvex`, `Polygon.IsWeaklyPosConvex`) corresponding to `≤` / `≥` on consecutive slopes and non-strict sequential convexity; and
2. The strict $2$-dimensional $n$-gon counterparts (`Papers.arxiv_2404_12095.IsStrictlyConvex`, `Polygon.IsStrictlyPosConvex`) corresponding to `<` / `>` on consecutive slopes and strict sequential convexity/concavity, guaranteeing simplicity (`Polygon.IsSimple`), positive signed area, and `(P.hull ℝ).extremePoints ℝ = P.vertexSet`.

Two minor statement discrepancies in `arXiv:2404.12095v1` (the vertical-edge orientation conditions in Remark 1.3 and the "strictly monotone" vs. "strictly increasing" abscissa hypothesis in Theorems 2.3 and 2.4) are accompanied by concrete planar counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2404.12095v1`) | Source items | Lean 4 module | Key declarations |
|:--- |:--- |:--- |:--- |
| Umbrella | Full paper re-export | `Papers/arxiv_2404_12095.lean` | Re-exports all four modules below |
| Section 1 (`main.tex`, lines 150–256) | Lemma 1.1, AM & HM corollaries, slope/epigraph recalls, piecewise-linear interpolant & slope sandwich | `Papers/arxiv_2404_12095/MediantAndSlopes.lean` | `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum_and_le_sup'_div`, `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum_and_le_sup'_div_fin`, `Papers.arxiv_2404_12095.inf'_le_arithmeticMean_and_le_sup'`, `Papers.arxiv_2404_12095.inf'_le_harmonicMean_and_le_sup'`, `Papers.arxiv_2404_12095.convexOn_iff_convex_planarEpigraph`, `Papers.arxiv_2404_12095.nodalSlope_le_secant_and_secant_le_nodalSlope`, `Papers.arxiv_2404_12095.convexOn_polygonalInterp_Icc_iff` |
| Section 1 (`main.tex`, lines 195–274) | Theorem 1.2 (, , , hull-epigraph formula), Remark 1.3 (counterexample & repaired endpoint relaxation), Theorem 1.4 | `Papers/arxiv_2404_12095/HalfSpacePolygons.lean` | `Papers.arxiv_2404_12095.IsWeaklyConvex`, `Papers.arxiv_2404_12095.IsStrictlyConvex`, `Papers.arxiv_2404_12095.lowerChordHalfPlane`, `Papers.arxiv_2404_12095.upperChordHalfPlane`, `Papers.arxiv_2404_12095.isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_slope_mono`, `Papers.arxiv_2404_12095.hull_eq_lowerChordHalfPlane_inter_planarEpigraph`, `Papers.arxiv_2404_12095.remark13Counterexample_spec`, `Papers.arxiv_2404_12095.isWeaklyConvex_and_boundary_subset_lowerChordHalfPlane_iff_endpointRelaxed`, `Papers.arxiv_2404_12095.isWeaklyConvex_and_boundary_subset_upperChordHalfPlane_iff_slope_anti` |
| Introduction & Section 2 (`main.tex`, lines 124–129, 277–287, 300–313) | Sequential convexity/concavity definitions, Proposition 2.1, sharpness remark (line 285), Proposition 2.2, Proposition 2.5 | `Papers/arxiv_2404_12095/ConvexSequences.lean` | `Papers.arxiv_2404_12095.IsConvexRealSeq`, `Papers.arxiv_2404_12095.isConvexRealSeq_iff_isConvexSeq`, `Papers.arxiv_2404_12095.IsConvexFinSeq`, `Papers.arxiv_2404_12095.slope_le_of_strictMono_isConcaveRealSeq`, `Papers.arxiv_2404_12095.exists_strictAnti_isConcaveRealSeq_not_slope_le`, `Papers.arxiv_2404_12095.exists_strictMono_isConcaveRealSeq_antitone_not_slope_le`, `Papers.arxiv_2404_12095.slope_le_of_strictMono_isConvexRealSeq`, `Papers.arxiv_2404_12095.IsConvexFinSeq.exists_prefix_le_or_le_suffix`, `Papers.arxiv_2404_12095.slope_le_of_isMin_finSubseq` |
| Introduction & Section 2 (`main.tex`, lines 140–145, 288–299, 315–322) | Theorem 2.3, converse-failure triangle (line 294), Theorem 2.4, Theorem 2.6, intended-domain pentagon witness | `Papers/arxiv_2404_12095/SequencePolygons.lean` | `Papers.arxiv_2404_12095.thm23DecreasingXCounterexample_spec`, `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConcaveFinSeq`, `Papers.arxiv_2404_12095.thm23ConverseCounterexample_spec`, `Papers.arxiv_2404_12095.thm24DecreasingXCounterexample_spec`, `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_strictMono_isConvexFinSeq`, `Papers.arxiv_2404_12095.isWeaklyPosConvex_of_isMin_finSubseq`, `Papers.arxiv_2404_12095.isStrictlyPosConvex_of_strictMono_isMin_finSubseq`, `Papers.arxiv_2404_12095.thm26PentagonWitness_spec` |

## Verification

From the repository root, build and check the formalization with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2404_12095'
```
