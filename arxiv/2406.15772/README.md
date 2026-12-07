# Center and Radius of a Subset of Metric Space (`arXiv:2406.15772v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, propositions, theorems, corollaries, worked
examples, and homological conjecture from Akhilesh Badra and Hemant Kumar Singh, *Center and
radius of a subset of metric space* (`arXiv:2406.15772v2`, dated `2024-06-22`).

All formalized definitions, lemmas, propositions, theorems, corollaries, worked examples, and
counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorem axioms, inside `namespace Papers.arxiv_2406_15772`
(supported by general frontier and length-space distance lemmas in
`PaperLib/Topology/MetricSpace/FrontierDistance.lean`). The open homological conjecture in
Section 7 (Conjecture 7.1) is formalized explicitly as the `Prop` definition
`Papers.arxiv_2406_15772.SublevelBettiConjecture`, together with its conditional
finite-dimensional Betti-number consequence
`Papers.arxiv_2406_15772.SublevelBettiConjecture.bettiNumber_eq` assuming
`(hconj : SublevelBettiConjecture)`. Six mathematical discrepancies in `arXiv:2406.15772v2` are
documented in `## Formalization Notes` alongside compiling counterexamples and repaired
statements.

## Formalization Notes

The notes below record mathematical discrepancies identified in Akhilesh Badra and Hemant Kumar
Singh, *Center and radius of a subset of metric space* (`arXiv:2406.15772v2`, dated `2024-06-22`).
Each item below cites its exact compiled location in `main.tex` and
references compiling Lean 4 counterexamples on genuine metric-space carriers (satisfying all
standing and local assumptions) together with amended Lean results under
`namespace Papers.arxiv_2406_15772`.

---

### 1. Section 3, Example 3.10 (lines 176–180): Disjoint-Union Distance Fails the Triangle Inequality

- **Source location**: `main.tex`, Section 3, Example 3.10 (lines 176–180, `arXiv:2406.15772v2`).
- **Note**: On $X = \bigsqcup_{n \in \mathbb{N}} I_n$ with $I_n = [0, 1]$, the preprint defines
  $$d_X(a_i, b_j) = \tfrac{1}{2}(1 - \delta_i^j) + (2 - \delta_i^j)|a - b|$$
  and asserts that $(X, d_X)$ is a metric space. Because distinct-component pairs double $|a - b|$
  while same-component pairs use unit slope, $d_X$ violates the triangle inequality: for
  $x = (0, 0)$, $y = (1, 0)$, and $z = (1, 1)$,
  $$d_X(x, z) = \tfrac{1}{2} + 2 \cdot 1 = 2.5 > 0.5 + 1.0 = d_X(x, y) + d_X(y, z).$$
- **Lean counterexample & repair** (`Papers/arxiv_2406_15772/ErrataDisjointUnion.lean`):
  - `Papers.arxiv_2406_15772.erratum_line176_not_triangle` disproves the triangle inequality on
    $\mathbb{N} \times [0, 1]$.
  - `Papers.arxiv_2406_15772.RepairedCoprodPoint` and `repairedCoprod_example` replace
    $(2 - \delta_i^j)$ by $1$, instantiate `MetricSpace`, and prove that
    $A = \bigsqcup_{n \ge 3} [\frac{1}{n}, 1 - \frac{1}{n}]$ has empty center, infinite radius
    (`⊤`), and semi-radius $\frac{1}{2}$.

---

### 2. Section 5, Theorem 5.3(i)–(ii) (lines 625–633): Strict Semi-Radius Inequality Without Attainment

- **Source location**: `main.tex`, Section 5, Theorem 5.3, parts `(i)` and `(ii)` (lines 625–633,
  `arXiv:2406.15772v2`).
- **Note**: For nonclopen separated subsets $A, B \subseteq X$, Theorem 5.3 asserts:
  1. if $\mathrm{rad}_X(B) < \mathrm{rad}_X(A) < \infty$ and $\mathrm{Cent}_X(A) \setminus \widetilde{A} = \emptyset$, then $\mathrm{Srad}_X(A \cup B) < \mathrm{rad}_X(A)$;
  2. if $\mathrm{rad}_X(A) = \mathrm{rad}_X(B) < \infty$ and $(\mathrm{Cent}_X(A) \setminus \widetilde{A}) \cup (\mathrm{Cent}_X(B) \setminus \widetilde{B}) = \emptyset$, then $\mathrm{Srad}_X(A \cup B) < \mathrm{rad}_X(A)$.

  The proof establishes the strict pointwise inequality
  $d_X(x, \partial_X(A \cup B)) < \mathrm{rad}_X(A)$ for every $x \in A \cup B$, but without an
  attainment hypothesis (such as compactness of $A \cup B$ or $\mathrm{Cent}_X(A \cup B) \neq \emptyset$),
  the supremum $\mathrm{Srad}_X(A \cup B)$ over an unbounded family of segments can still equal
  $\mathrm{rad}_X(A)$.
- **Counterexample and formalization**:
  - **Counterexamples** (`Papers/arxiv_2406_15772/ErrataUnion.lean`, built on `ErrataTwoLine.lean`
    and `ErrataTailSet.lean`): On `TwoLineSpace` $= \{(x, y) \in \mathbb{R}^2 : y = 0 \text{ or } y = 1/2\}$,
    taking $A = ([-1, 1] \times \{0\}) \cup \bigcup_{n \ge 2} ([10n, 10n + 2 - \frac{1}{n}] \times \{0\})$
    ($\mathrm{Cent}(A) = \{(0, 0)\}$, $\mathrm{rad}(A) = 1$) with $B_1 = [-1/2, 1/2] \times \{1/2\}$
    for `(i)` and $B_2 = [-3/2, 1/2] \times \{1/2\}$ for `(ii)` satisfies all hypotheses (even
    with $\overline{A} \cap \overline{B_k} = \emptyset$), yet $\mathrm{Srad}(A \cup B_k) = 1 = \mathrm{rad}(A)$
    (`Papers.arxiv_2406_15772.erratum_thm4_2_part1` and `erratum_thm4_2_part2`).
  - **Repairs** (`Papers/arxiv_2406_15772/Union.lean`): `infEDist_frontier_union_lt_of_subsetRadius_gt`
    and `infEDist_frontier_union_lt_of_subsetRadius_eq` prove the strict pointwise bounds;
    `subsetSemiRadius_union_lt_of_subsetRadius_gt` and `subsetSemiRadius_union_lt_of_subsetRadius_eq`
    prove the strict semi-radius inequalities when $A \cup B$ is compact or has nonempty center.

---

### 3. Section 5, Theorem 5.6(ii) (lines 669–681): Strict Semi-Radius Inequality Without Attainment

- **Source location**: `main.tex`, Section 5, Theorem 5.6, part `(ii)` (lines 669–681,
  `arXiv:2406.15772v2`).
- **Note**: For nonclopen separated subsets $A, B \subseteq X$ with
  $\mathrm{rad}_X(B) < \mathrm{rad}_X(A) = \infty$, $\mathrm{rad}_X(B) \ge \mathrm{Srad}_X(A)$, and
  $\mathrm{Cent}_X(B) \setminus \widetilde{B} = \emptyset$, Theorem 5.6(ii) asserts
  $\mathrm{Srad}_X(A \cup B) < \mathrm{rad}_X(B)$. When $\mathrm{Srad}_X(A) = \mathrm{rad}_X(B)$,
  points of $A$ only satisfy $d_X(a, \partial_X A) < \mathrm{Srad}_X(A) = \mathrm{rad}_X(B)$
  pointwise, so an asymptotic tail in $A$ can force $\mathrm{Srad}_X(A \cup B) = \mathrm{rad}_X(B)$.
- **Counterexample and formalization**:
  - **Counterexample** (`Papers/arxiv_2406_15772/ErrataUnion.lean`): On `TwoLineSpace`, taking
    $A = \bigcup_{n \ge 2} ([10n, 10n + 2 - \frac{1}{n}] \times \{0\})$
    ($\mathrm{Cent}(A) = \emptyset$, $\mathrm{rad}(A) = \infty$, $\mathrm{Srad}(A) = 1$) and
    $B = [39/2, 43/2] \times \{1/2\}$ ($\mathrm{Cent}(B) = \{(41/2, 1/2)\}$, $\mathrm{rad}(B) = 1$)
    satisfies all hypotheses, yet $\mathrm{Srad}(A \cup B) = 1 = \mathrm{rad}(B)$
    (`Papers.arxiv_2406_15772.erratum_thm4_3_part2`).
  - **Repairs** (`Papers/arxiv_2406_15772/Union.lean`):
    `infEDist_frontier_union_lt_of_subsetRadius_eq_top` proves the strict pointwise bound,
    `subsetSemiRadius_union_lt_of_subsetRadius_eq_top` handles $\mathrm{Srad}_X(A) < \mathrm{rad}_X(B)$
    with compact $B$, and `subsetSemiRadius_union_lt_of_subsetRadius_eq_top_of_attains` handles
    $\mathrm{Srad}_X(A) \le \mathrm{rad}_X(B)$ when $A \cup B$ is compact or has nonempty center.

---

### 4. Section 5, Example 5.7 (lines 716–727): Solid vs. Wireframe Interior and Shared Vertex

- **Source location**: `main.tex`, Section 5, Example 5.7 (lines 716–727, `arXiv:2406.15772v2`).
- **Note**: Defining $X = R_1 \cup R_2$ where $R_1 = [0, 1] \times [0, 2]$ and
  $R_2 = [1, 2] \times [0, 2]$ gives the filled square $[0, 2]^2$, in which every 1D line segment
  $A, B$ in `(i)`–`(iv)` has empty interior and $\mathrm{rad}_X(A) = 0$ rather than $1$. Even if
  $X$ is interpreted as the 1D boundary wireframe $\partial R_1 \cup \partial R_2$, parts `(i)` and
  `(ii)` hold, whereas in `(iii)` and `(iv)` the bottom segment $A = [0, 2] \times \{0\}$ meets the
  middle vertical segment $\{1\} \times [0, 2]$ at $(1, 0) \in \partial_X A$, giving
  $\mathrm{Cent}_X(A) = \{(0.5, 0), (1.5, 0)\}$ and $\mathrm{rad}_X(A) = 1/2 \neq 1$.
- **Lean counterexamples & repair** (`Papers/arxiv_2406_15772/ErrataRectangles.lean`):
  - `Papers.arxiv_2406_15772.erratum_line716_solid` proves empty interior and zero radius for
    every horizontal or vertical segment in `TwoRectanglesSolid`.
  - `Papers.arxiv_2406_15772.erratum_line716_wireframe` proves `(i)`–`(ii)` and the
    $\mathrm{rad}_X(A) = 1/2$ discrepancy for `(iii)`–`(iv)` on `TwoRectanglesWireframe`.
  - `Papers.arxiv_2406_15772.repaired_line716_wireframe` detaches the middle vertical strut to
    $\{1\} \times [1/10, 2]$ (`RepairedRectanglesWireframe`) and proves all four behaviors
    `(i)`–`(iv)`.

---

### 5. Section 5, Example 5.8 (lines 729–731): Empty Interior on $S^2$

- **Source location**: `main.tex`, Section 5, Example 5.8 (lines 729–731, `arXiv:2406.15772v2`).
- **Note**: On the unit 2-sphere $S^2 \subseteq \mathbb{R}^3$, the 1D circular arcs
  $A = \{p \in S^2 : p_2 = 0,\; d(p, (1, 0, 0)) \ge 0.1\}$ and
  $B = \{p \in S^2 : p_3 = 0,\; d(p, (-1, 0, 0)) \ge 0.1\}$ have empty interior in the 2-manifold
  $S^2$, so $\mathrm{Cent}_{S^2}(A) = A$, $\mathrm{Cent}_{S^2}(B) = B$, and
  $\mathrm{rad}_{S^2}(A) = \mathrm{rad}_{S^2}(B) = 0$ rather than $\mathrm{Cent}_{S^2}(A) = \{(-1, 0, 0)\}$
  and $\mathrm{rad}_{S^2}(A) = 1.97$. Inside the 1D great circle $C_y = \{p \in S^2 : p_2 = 0\}$
  with the chordal metric, the unique center is $\{(-1, 0, 0)\}$ with exact radius
  $\sqrt{3.99} \approx 1.9975 \neq 1.97$.
- **Lean counterexample & repair** (`Papers/arxiv_2406_15772/ErrataSphere.lean`):
  - `Papers.arxiv_2406_15772.erratum_sphere_example` proves `interior A = ∅`, `interior B = ∅`,
    `subsetCenter A = A`, `subsetRadius A = 0`, and `subsetSemiRadius (A ∪ B) = 0` on $S^2$.
  - `Papers.arxiv_2406_15772.repaired_sphere_greatCircle` proves the intrinsic great-circle
    two-point frontier, unique center $\{(-1, 0, 0)\}$, and exact chordal radius $\sqrt{3.99}$.

---

### 6. Section 6, Remark 6.22 (lines 1015–1017): Unbounded Disconnected Proper Subsets Without Maximum Component Radius

- **Source location**: `main.tex`, Section 6, Remark 6.22 (lines 1015–1017, `arXiv:2406.15772v2`).
- **Note**: For Euclidean space $X = \mathbb{R}^d$, the remark asserts without a compactness
  or attainment hypothesis that the center of any disconnected proper subset $A \subsetneq \mathbb{R}^d$
  equals the union of centers of its connected components with maximum radius, and its radius equals
  the radius of a connected component with maximum radius. On $X = \mathbb{R}^1$, the closed
  disconnected proper subset
  $$A = \bigcup_{n \ge 1} \left[n + \tfrac{1}{n},\, n + 1\right]$$
  has connected components $C_n = [n + \frac{1}{n}, n + 1]$, each with nonempty center and radius
  $\mathrm{rad}_{\mathbb{R}}(C_n) = \frac{1 - 1/n}{2} < \frac{1}{2}$ (with supremum $\frac{1}{2}$).
  No connected component attains the supremum radius, and $\mathrm{Cent}_{\mathbb{R}}(A) = \emptyset$
  gives $\mathrm{rad}_{\mathbb{R}}(A) = \infty \neq \frac{1}{2} = \sup_{C} \mathrm{rad}_{\mathbb{R}}(C)$.
- **Counterexample and formalization**:
  - **Counterexample** (`Papers/arxiv_2406_15772/ErrataUnion.lean`):
    `Papers.arxiv_2406_15772.erratum_line1015_euclidean_connectedComponents` proves on
    `EuclideanSpace ℝ (Fin 1)` that $A$ is nonempty, proper, and disconnected, every connected
    component has nonempty center and radius $< 1/2$ with supremum $1/2$, no component attains $1/2$,
    and $\mathrm{rad}(A) = \infty \neq 1/2$.
  - **Repairs** (`Papers/arxiv_2406_15772/FiniteUnion.lean`):
    `euclidean_subsetCenter_connectedComponents_of_isCompact` and
    `euclidean_subsetRadius_connectedComponents_of_isCompact` prove the statement unconditionally for
    every nonempty compact subset $A \subseteq \mathbb{R}^d$ (where compactness guarantees both
    attainment of the maximum component radius and nonemptiness of every component center), while
    `euclidean_subsetCenter_connectedComponents` and `euclidean_subsetRadius_connectedComponents`
    prove it whenever $\mathrm{Cent}(A)$ and all component centers are nonempty.

## Source & Attribution

- **Title**: *Center and radius of a subset of metric space*
- **Authors**: Akhilesh Badra, Hemant Kumar Singh
- **Copyright**: Copyright © 2024 Akhilesh Badra, Hemant Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15772 (`arXiv:2406.15772v2`, dated `2024-06-22`;
  arXiv `math.GN`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: `Papers/arxiv_2406_15772.lean`,
  `Papers/arxiv_2406_15772/*.lean`, `README.md`, and
  `## Formalization Notes` are an AI-generated Lean 4 mathematical formalization and
  documentation adapted from `arXiv:2406.15772v2` (translated into Lean 4 and accompanied by
  counterexamples and repaired statements for compiled-source discrepancies). No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Canonical carriers**: Metric and topological spaces are modeled on Mathlib's
  `PseudoEMetricSpace`, `PseudoMetricSpace`, `MetricSpace`, `IsometryEquiv`, `frontier`,
  `connectedComponentIn`, and `Metric.infEDist`, together with `TauCeti.IsLengthSpace`,
  `EuclideanSpace ℝ (Fin n)`, real normed spaces, topological manifolds (`ChartedSpace`), and
  singular homology / Betti numbers (`TauCeti.bettiNumber ℝ`). Extended radii take values in
  `ℝ≥0∞`, representing finite and infinite (`⊤`) radii uniformly.
- **Path metric spaces**: Following Gromov's definition cited in the paper, path metric spaces are
  modeled via `TauCeti.IsLengthSpace`. The boundary-vs-complement distance identity
  `d_X(a, ∂_X A) = d_X(a, Aᶜ)` (`Metric.infEDist_frontier_eq_infEDist_compl`) and connected
  component preservation (`Metric.infEDist_frontier_eq_of_connectedComponentIn`) hold for every
  length space.
- **Section 7 homological conjecture (`SublevelBettiConjecture`)**: Conjecture 7.1 is stated as an
  explicit `Prop` definition over `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, where `(n - 1)`-st singular
  homology is defined; for `n = 0`, the ambient space is a singleton whose only proper subset `∅`
  is clopen with `subsetRadius ∅ = ⊤`), both in cardinal-rank form (`Module.rank ℝ`) and in
  finite-dimensional Betti-number form (`SublevelBettiConjecture.bettiNumber_eq`).

## Module Map

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Reusable metric/frontier background | `PaperLib/Topology/MetricSpace/FrontierDistance.lean` | Separated-union & finite-product frontier formulas, `infEDist` identities on length spaces & connected components, normed-space diameter bound |
| Sections 2, 3, 5, 6, 7 (Definitions) | `Papers/arxiv_2406_15772/Defs.lean` | `setEDist`, `subsetCenter`, `subsetRadius`, `subsetSemiRadius`, `subsetQuasiCenter`, `subsetQuasiRadius`, `subsetSemiQuasiRadius`, `centerTrim`, `excessSet`, `AreConcentric`, `boundarySublevel` |
| Section 3 & Section 6 | `Papers/arxiv_2406_15772/Basic.lean` | Clopen/empty-interior criteria, closedness in `A`, interior/closure/subspace inequalities, isometry invariance, quasi-radius theory, length-space coincidence, largest open balls, diameter bounds, interior concentricity |
| Section 4 | `Papers/arxiv_2406_15772/Product.lean` | Binary and `Fintype`-indexed finite product center/radius theorems |
| Section 5 | `Papers/arxiv_2406_15772/Union.lean` | Separated binary unions, pointwise strict bounds, compactness/attainment-amended Theorems 5.3 & 5.6(ii), excess-set remarks |
| Section 5 & Section 6 | `Papers/arxiv_2406_15772/FiniteUnion.lean` | Theorem 5.9, Corollary 6.21, and `connectedComponentIn` formulas in length spaces & Euclidean space |
| Section 7 | `Papers/arxiv_2406_15772/Sublevel.lean` | Sublevel filtration absorption, center & cavity disjointness, closedness in `A`, `SublevelBettiConjecture` |
| Section 3 (Real intervals) | `Papers/arxiv_2406_15772/Examples.lean` | Bounded intervals and two-interval/infinite-interval unions in `ℝ` |
| Sections 3 & 6 (Real subspaces) | `Papers/arxiv_2406_15772/ExamplesRealSubspaces.lean` | Rational/irrational interval subspaces, `[0, ∞)`, `ℕ ⊆ ℝ`, totally disconnected sets, punctured line, concentric intervals |
| Section 3 (Euclidean & manifolds) | `Papers/arxiv_2406_15772/ExamplesEuclidean.lean` | Normed closed/punctured balls, `S¹ ⊆ ℝ²`, lower-dimensional submanifolds, standard `n`-simplex |
| Sections 3 & 6 (Concentricity) | `Papers/arxiv_2406_15772/ExamplesConcentric.lean` | `(0, 1) × {0}` non-closed center, diameter vs. radius non-monotonicity, concentric discs & annuli |
| Sections 4 & 6 (Planar & cylinders) | `Papers/arxiv_2406_15772/ExamplesSpaces.lean` | Cylinders `S¹ × [0, 1]`, `D² × [0, 1]`, `D² × [0, 4]` and semicircle-plus-three-segments quasi-center example |
| Sections 4–6 (Product & union examples) | `Papers/arxiv_2406_15772/ExamplesProdUnion.lean` | Product examples in `ℤ × ℝ` and `ℝ × ℝ`, strip-union & strip-rungs subspaces, three-interval union |
| Section 3 Formalization note (Example 3.10) | `Papers/arxiv_2406_15772/ErrataDisjointUnion.lean` | Triangle-inequality counterexample and `RepairedCoprodPoint` metric repair |
| Sections 5 & 6 formalization notes (Theorems 5.3, 5.6(ii), Remark 6.22) | `Papers/arxiv_2406_15772/ErrataTwoLine.lean`, `ErrataTailSet.lean`, `ErrataUnion.lean` | `TwoLineSpace` carrier, tail-set semi-radius analysis, and strict-inequality / connected-component attainment counterexamples |
| Section 5 Formalization note (Example 5.7) | `Papers/arxiv_2406_15772/ErrataRectangles.lean` | Solid & 1D-wireframe two-rectangle discrepancies and detached-strut wireframe repair |
| Section 5 Formalization note (Example 5.8) | `Papers/arxiv_2406_15772/ErrataSphere.lean` | `S²` empty-interior discrepancy and intrinsic great-circle chordal analysis |
| Umbrella export | `Papers/arxiv_2406_15772.lean` | Re-exports all 18 paper modules |
