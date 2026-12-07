# Metric Dimension of Villarceau Grids (`arXiv:2410.08662`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to `MDVG22.tex` (`arXiv:2410.08662`, `v1`, 2024-10-11). Note that in the LaTeX preamble (`\newtheorem{lem}[thm]{Lemma}`), lemmas share the theorem counter, giving the compiled sequence Theorem 1, Lemma 2, Lemma 3, Lemma 4, Lemma 5, Theorem 6, Lemma 7, Lemma 8, Lemma 9, Theorem 10, and Conjecture 1.

### 1. Architecture Comparison Table (`\label{TI}` / `\label{Table1}`, Section 2, lines 122–138)

- **Diameter of $VG^2_{m,n}$ (line 126)**:
  - *Source statement*: Table 1 lists the diameter of $VG^2_{m,n}$ as $2n$.
  - *Discrepancy*: By definition of $VG^2_{m,n}$ ($1 \le m < n$, line 110), every vertex $(x, y)$ satisfies $0 \le x \le 2n - 2$ and $0 \le y \le 2m \le 2n - 2$, so every pair of vertices has Chebyshev shortest-path distance $\max(|x_1 - x_2|, |y_1 - y_2|) \le 2n - 2$, and $(0, 0)$ and $(2n - 2, 0)$ attain distance $2n - 2$. For instance, $VG^2_{1,2} \cong K_{1,4}$ has diameter $2 \ne 4$.
  - *Lean counterexample and repair*: `erratum_table1_vg2_diam_counterexample` (`ConjectureAndErrata.lean`) proves `(vg2Graph 1 2).diam = 2` (every pair has distance at most $2$ and $(0, 0), (2, 0)$ have distance $2 \ne 2 \cdot 2$); `diam_vg2Graph`, `vg2Graph_dist_le`, and `exists_vg2Graph_dist_eq_two_mul_sub_two` (`Defs.lean`) prove that the exact diameter of $VG^2_{m,n}$ is $2n - 2$ for all $1 \le m < n$.

- **Average distance of $VG^1_{m,n}$ (line 135) and Table 1 metric dimension at $(1, 1)$ (lines 128–130)**:
  - *Source statement*: Table 1 lists a degree-5 rational average-distance formula for $VG^1_{m,n}$ and writes `= 3 for n ≤ 2m + 1` in the metric dimension cell for $VG^1_{m,n}$.
  - *Discrepancy*: At $(m, n) = (1, 1)$, the rational expression in Table 1 evaluates to $246 / 180 = 41 / 30$, whereas $VG^1_{1,1} \cong C_4$ has four edges at distance $1$ and two non-edges at distance $2$, giving average distance $8 / 6 = 4 / 3$ over unordered (and ordered distinct) vertex pairs, and $16 / 16 = 1$ over all ordered vertex pairs. Moreover, $\dim(VG^1_{1,1}) = 2$, as noted in prose in Section 3 (line 149) and reflected in Theorem 6 (`\label{thm2}`, line 363) via the hypothesis $2 \le n \le 2m + 1$.
  - *Lean counterexamples*: `erratum_table1_vg1_avg_dist_one_one` (`ConjectureAndErrata.lean`) verifies `table1VG1AvgDist 1 1 = 41 / 30` alongside the exact average distances $4/3$ and $1$ on `vg1Graph 1 1`; `metricDim_vg1Graph_one_one` (`LowerBounds.lean`) proves `(vg1Graph 1 1).metricDim = 2`.

### 2. Proof of Lemma 2 (`\label{lem1}`, Section 3, lines 175–177 and 188–190)

- **Source statement and proof step**: Lemma 2 (`\label{lem1}`, lines 151–153) asserts that $\dim(VG^1_{m,n}) > 2$ whenever $2 \le n \le 2m + 1$ and $m \ne n$. In Cases 2.3 (lines 175–177) and 3.3 (lines 188–190) of the proof, the argument compares distances from $\{u, v\}$ to $(2n - 2m - 3, 2m)$, $(2n - 2m - 3, 2m - 2)$, $(2n - 2m - 3, 0)$, and $(2n - 2m - 3, 2)$.
- **Note**: Whenever $n = m + 1$ (which satisfies $2 \le n \le 2m + 1$ and $m \ne n$ for every $m \ge 1$), the first coordinate $2n - 2m - 3 = -1 < 0$ lies outside $[0, 2n]$, so those comparison points are not vertices of $VG^1_{m,n}$.
- **Counterexample and formalization**: `erratum_lemma2_proof_witness_out_of_bounds` (`ConjectureAndErrata.lean`) proves `¬ isVG1Vertex 1 2 (-1, 2)` and `¬ isVG1Vertex 1 2 (-1, 0)`. The statement of Lemma 2 itself remains unconditionally true and is proved for all $1 \le m$ and $n \ge 2$ (and in particular all $2 \le n \le 2m + 1$, $m \ne n$) in `lemma2_vg1_metricDim_gt_two` (`LowerBounds.lean`).

### 3. Unquantified Sphere-Intersection Statements in Lemma 4 (`\label{lem2}`, lines 248–250) and Lemma 8 (`\label{lem5}`, lines 409–411)

- **Source statements**:
  - Lemma 4 (`\label{lem2}`, lines 248–250): *"For the graph $VG^1_{m,n}$ where $2 \leq n \leq 2m + 1$, the intersection $N_{r_1}((1,0)) \cap N_{r_2}((2n-1,0))$ is non-empty."*
  - Lemma 8 (`\label{lem5}`, lines 409–411): *"For the graph $VG^2_{m,n}$ with $n \leq 2m + 1$, the intersection $N_{r_1}((0,0)) \cap N_{r_2}((2n-2,0))$ is non-empty."*
- **Note**: Both statements leave $r_1$ and $r_2$ unquantified/unconstrained. For arbitrary $r_1, r_2$, the intersections can be empty—for instance, by the triangle inequality when $r_1 + r_2 < 2n - 2$ (such as $r_1 = r_2 = 1$ at $m = 2, n = 3$, where $\mathrm{dist}((1, 0), (5, 0)) = 4$ in $VG^1_{2,3}$ and $\mathrm{dist}((0, 0), (4, 0)) = 4$ in $VG^2_{2,3}$), or whenever $r_1 \not\equiv r_2 \pmod 2$.
- **Counterexample and formalization**: `erratum_lemma4_vg1_sphere_inter_empty` and `erratum_lemma8_vg2_sphere_inter_empty` (`ConjectureAndErrata.lean`) exhibit the empty intersections at $m = 2, n = 3, r_1 = r_2 = 1$. In `UpperBounds.lean`, `lemma4_vg1_sphere_inter_nonempty_iff` and `lemma8_vg2_sphere_inter_nonempty_iff` prove the exact necessary and sufficient conditions on $(r_1, r_2)$ for non-emptiness, and `lemma4_vg1_pair_collision_cases` and `lemma8_vg2_pair_collision_cases` classify all pairs of distinct vertices sharing the same distance pair $(r_1, r_2)$, completing the proofs of Lemma 5, Theorem 6, Lemma 9, and Theorem 10.

### 4. Resolving Landmark Formula for $VG^1_{m,n}$ when $n > 2m + 1$ and $m \mid (n - 1)$ (Section 3, lines 541–547)

- **Source statement**: Following Conjecture 1 for $n > 2m + 1$ with $k = \lceil \frac{n - 1}{m} \rceil$, lines 541–547 define $R_1 = \{(1 + 2mt, m(1 + (-1)^{t+1})) : 0 \le t \le k - 1\}$ and state that $R_1 \cup \{(x, y)\}$ is a resolving set of $VG^1_{m,n}$ where
  $$(x, y) = \begin{cases}
    (2n,\, 2(n + m - km) - 1) & \text{if } k \text{ is odd}, \\
    (2n,\, 1 + 2(km - n)) & \text{if } k \text{ is even}.
  \end{cases}$$
- **Note**: Whenever $m \mid (n - 1)$ (so $km = n - 1$), $(x, y)$ evaluates to $(2n, 2m + 1)$ when $k$ is odd (violating $y \le 2m$, e.g., $(8, 3)$ at $m = 1, n = 4$) and to $(2n, -1)$ when $k$ is even (violating $y \ge 0$, e.g., $(10, -1)$ at $m = 1, n = 5$), so $(x, y) \notin V(VG^1_{m,n})$.
- **Counterexample and formalization**: `erratum_vg1_conjecture_witness_odd` and `erratum_vg1_conjecture_witness_even` (`ConjectureAndErrata.lean`) prove `¬ isVG1Vertex 1 4 (8, 3)` and `¬ isVG1Vertex 1 5 (10, -1)`. Replacing $(x, y)$ when $m \mid (n - 1)$ by $(2n - 1, 2m)$ for odd $k$ and $(2n - 1, 0)$ for even $k$ (`vg1ConjectureExtraVertex`) produces a valid resolving set `vg1ConjectureResolvingFinset` of cardinality $k + 1$, establishing the unconditional bound `vg1_metricDim_le_ceil` for all $1 \le m$ and $n > 2m + 1$.

## Source & Attribution

- **Title**: *Metric Dimension of Villarceau Grids*
- **Author(s)**: S. Prabhu, D. Sagaya Rani Jeba, Paul Manuel, Akbar Davoodi
- **Copyright**: Copyright © 2024 S. Prabhu, D. Sagaya Rani Jeba, Paul Manuel, Akbar Davoodi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08662 (`arXiv:2410.08662v1`, `v1`, 2024-10-11); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

This directory provides a formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) of the mathematical results in `MDVG22.tex` (`arXiv:2410.08662`, `v1`, 2024-10-11):

- **Constructed graph families and Chebyshev shortest-path metric (Section 2)**:
  - Type I Villarceau grids `vg1Graph m n` ($1 \le m \le n$) on odd-parity lattice points in $[0, 2n] \times [0, 2m]$ and Type II Villarceau grids `vg2Graph m n` ($1 \le m < n$) on even-parity lattice points in $[0, 2n - 2] \times [0, 2m]$, with diagonal adjacency $(|x_1 - x_2|, |y_1 - y_2|) = (1, 1)$.
  - Connectedness, exact shortest-path distance $d(u, v) = \max(|u_x - v_x|, |u_y - v_y|)$, exact vertex counts ($2mn + m + n$ and $2mn - m + n$), exact edge counts ($4mn$ and $4m(n - 1)$), vertex degree characterizations ($\{2, 4\}$ and $\{1, 2, 4\}$), exact diameters ($2n$ for $VG^1_{m,n}$ and $2n - 2$ for $VG^2_{m,n}$), and coordinate reflection automorphisms.
  - Note on Table 1 average-distance polynomials: the unproved degree-5 rational average-distance formulas stated in Table 1 are not proved constructively; instead, `erratum_table1_vg1_avg_dist_one_one` verifies that the Table 1 formula for $VG^1_{m,n}$ evaluates to $41/30$ at $(1, 1)$ whereas $VG^1_{1,1} \cong C_4$ has average distance $4/3$ over unordered (and ordered distinct) pairs.
- **Exact metric dimensions for $2 \le n \le 2m + 1$ (Section 3)**:
  - Base isomorphism $VG^1_{1,1} \cong C_4$ and $\dim(VG^1_{1,1}) = 2$ (`vg1GraphOneOneIsoCycleFour`, `metricDim_vg1Graph_one_one`).
  - Khuller–Raghavachari–Rosenfeld two-basis structural criteria (`thm1_vg1_two_basis_spec`, `thm1_vg2_two_basis_spec`, importing the general characterization from `PaperLib.Combinatorics.SimpleGraph.MetricDimensionTwo`).
  - Strict lower bounds $\dim(VG^1_{m,n}) > 2$ (`lemma2_vg1_metricDim_gt_two`, `lemma3_vg1_metricDim_gt_two`) and $\dim(VG^2_{m,n}) > 2$ (`lemma7_vg2_metricDim_gt_two`), exact sphere-intersection characterizations (`lemma4_vg1_sphere_inter_nonempty_iff`, `lemma8_vg2_sphere_inter_nonempty_iff`), three-element resolving-set upper bounds (`lemma5_vg1_metricDim_le_three`, `vg1_diag_metricDim_le_three`, `lemma9_vg2_metricDim_le_three`), and exact metric dimensions $\dim(VG^1_{m,n}) = 3$ for $2 \le n \le 2m + 1$ (`thm6_vg1_metricDim`) and $\dim(VG^2_{m,n}) = 3$ for $1 \le m < n \le 2m + 1$ (`thm10_vg2_metricDim`).
- **Conjecture 1 and unconditional upper bounds for $n > 2m + 1$ (Section 3)**:
  - Conjecture 1 is stated as an explicit `Prop` predicate `villarceauMetricDimConjecture` (without axioms).
  - Unconditional upper bounds $\dim(VG^1_{m,n}) \le \lceil (n - 1)/m \rceil + 1$ (`vg1_metricDim_le_ceil`) and $\dim(VG^2_{m,n}) \le \lceil (n - 1)/m \rceil + 1$ (`vg2_metricDim_le_ceil`) are proved via explicit resolving sets of size $\lceil (n - 1)/m \rceil + 1$, including the boundary-landmark repair for $VG^1_{m,n}$ when $m \mid (n - 1)$.
- **Source discrepancies**: Four mathematical discrepancies identified in `MDVG22.tex` (`arXiv:2410.08662`, `v1`, 2024-10-11), together with compiling Lean counterexamples and amended statements, are documented in `## Formalization Notes`.

## Module & Theorem Correspondence

| Source Reference (`MDVG22.tex`) | Module | Lean Declarations |
|:--- |:--- |:--- |
| Section 1, metric spheres & codes | `UpperBounds.lean` | `metricSphere`, `metricCode`, `isMetricGenerator_coe_toFinset_iff_injective_metricCode` |
| Section 2, $VG^1_{m,n}$ definition & metric | `Defs.lean` | `isVG1Vertex`, `VG1Vertex`, `vg1Graph`, `connected_vg1Graph`, `vg1Graph_dist` |
| Section 2, $VG^2_{m,n}$ definition & metric | `Defs.lean` | `isVG2Vertex`, `VG2Vertex`, `vg2Graph`, `connected_vg2Graph`, `vg2Graph_dist` |
| Section 2, Table 1 invariants & symmetries | `Defs.lean` | `card_vg1Vertex`, `card_edgeFinset_vg1Graph`, `vg1Graph_degree_mem`, `exists_vg1Graph_dist_eq_two_mul`, `diam_vg1Graph`, `card_vg2Vertex`, `card_edgeFinset_vg2Graph`, `vg2Graph_degree_mem`, `exists_vg2Graph_dist_eq_two_mul_sub_two`, `diam_vg2Graph`, `vg1ReflectX`, `vg1ReflectY`, `vg2ReflectX`, `vg2ReflectY` |
| Section 3, Theorem 1 | `LowerBounds.lean` | `thm1_vg1_two_basis_spec`, `thm1_vg2_two_basis_spec` |
| Section 3, $VG^1_{1,1} \cong C_4$ | `LowerBounds.lean` | `vg1GraphOneOneIsoCycleFour`, `metricDim_vg1Graph_one_one` |
| Section 3, Lemma 2 | `LowerBounds.lean` | `lemma2_vg1_metricDim_gt_two` |
| Section 3, Lemma 3 | `LowerBounds.lean` | `lemma3_vg1_metricDim_gt_two` |
| Section 3, Lemma 4 (`\label{lem2}`, repaired) | `UpperBounds.lean` | `lemma4_vg1_sphere_inter_iff`, `lemma4_vg1_sphere_inter_nonempty_iff`, `lemma4_vg1_pair_collision_cases` |
| Section 3, Lemma 5 | `UpperBounds.lean` | `vg1OffDiagResolvingFinset`, `isMetricGenerator_vg1OffDiagResolvingFinset`, `lemma5_vg1_metricDim_le_three` |
| Section 3, Theorem 6 | `UpperBounds.lean` | `vg1DiagResolvingFinset`, `vg1_diag_metricDim_le_three`, `thm6_vg1_metricDim`, `isMetricBasis_vg1OffDiagResolvingFinset`, `isMetricBasis_vg1DiagResolvingFinset` |
| Section 3, Lemma 7 | `LowerBounds.lean` | `lemma7_vg2_metricDim_gt_two` |
| Section 3, Lemma 8 (`\label{lem5}`, repaired) | `UpperBounds.lean` | `lemma8_vg2_sphere_inter_iff`, `lemma8_vg2_sphere_inter_nonempty_iff`, `lemma8_vg2_pair_collision_cases` |
| Section 3, Lemma 9 | `UpperBounds.lean` | `vg2ResolvingFinset`, `isMetricGenerator_vg2ResolvingFinset`, `lemma9_vg2_metricDim_le_three` |
| Section 3, Theorem 10 | `UpperBounds.lean` | `thm10_vg2_metricDim`, `isMetricBasis_vg2ResolvingFinset` |
| Section 3, Conjecture 1 & $n > 2m + 1$ bounds | `ConjectureAndErrata.lean` | `villarceauMetricDimConjecture`, `vg1ConjectureResolvingFinset`, `vg1_metricDim_le_ceil`, `vg2ConjectureResolvingFinset`, `vg2_metricDim_le_ceil`, `vg1_eq_vg2_metricDim_of_conjecture` |
