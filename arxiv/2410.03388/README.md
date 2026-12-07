# On the Intersection of Fractal Cubes (`arXiv:2410.03388v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrei Tetenov and Dmitry Drozdov, *On the intersection of fractal cubes* (`arXiv:2410.03388v1`, compiled TeX source `230823.tex`).

## Source & Attribution

- **Title**: *On the intersection of fractal cubes*
- **Author(s)**: Andrei Tetenov, Dmitry Drozdov
- **Copyright**: Copyright © 2024 Andrei Tetenov, Dmitry Drozdov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.03388 (`arXiv:2410.03388`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2410_03388` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin k)`, `dimH`, `MeasureTheory.Measure.hausdorffMeasure`, `Dynamics.IsHyperbolicIFSWith`, `Dynamics.SatisfiesOSC`, `Dynamics.similarityDim`, and centered Hausdorff density theorems).
- Every compiled definition, lemma, proposition, theorem, corollary, remark, boundary equation, and explicit example (Example 1) in `230823.tex` (`arXiv:2410.03388v1`, lines 129–740) is formalized. Minor typographical/statement discrepancies in the compiled source text (and their sharp repaired theorems plus explicit counterexamples under standard Lean axioms) are documented in [Formalization Notes](#formalization-notes).
- **Abstract vs. compiled text**: The abstract (`230823.tex:125`) mentions conditions under which a fractal cube is a dendrite, which does not appear in the compiled body of `arXiv:2410.03388v1` (`230823.tex:129-740`). Commented-out draft notes on fractal segments (`230823.tex:688-736`) are outside the compiled document.
- **Numbering note**: `230823.tex` shares a single LaTeX `thm` theorem counter across `thm`, `cor`, `lem`, and `prop`, and uses separate counters for `dfn` and `rmk`. Thus the compiled paper labels are Definition 1 (`INperp`), Lemma 1 (`lem1`), Proposition 2 (`c0inK`), Proposition 3 (`prop:2`), Theorem 4 (`bma0`), Definition 2 (refinement), Lemma 5 (`Dap`), Proposition 6 (`falfa`), Remark 1 (`galfa`), Remark 2 (`qbma`), Theorem 7 (`IFC`), Definition 3 (structure graph), Lemma 8, Definition 4 (`nubma`), Theorem 9 (`dimthm`), Lemma 10 (`230823.tex:636`), Theorem 11 (`230823.tex:670`), and Corollary 12 (`230823.tex:679`). Some Lean file and theorem names (`Lemma11ZeroReach.lean`, `lemma11_*`, `thm12_*`, `cor13_*`) use numbers incremented by 1 relative to the compiled LaTeX `thm` counter after Theorem 9; the tables below map every compiled label directly to its Lean declaration.

## Module Architecture

Root umbrella: [`Papers/arxiv_2410_03388.lean`](Papers/arxiv_2410_03388/) (`Papers.arxiv_2410_03388`).

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2410_03388/Defs.lean) | Core types and definitions: `FaceCode`, `unitCube`, `cubeCenter`, `faceCube`, `faceOriginCube`, `faceCompCube`, `faceSubspace`, `faceCompSubspace`, `faceProj`, `faceCompProj`, `FaceCode.le`, `FaceCode.compl`, `IsDigitSet`, `digitSim`, `fractalCube`, `refinementDigitSet`, `interSet`, `edgeDigit`, `interDigit`, `structOp`, `structEdge`, `structReach`, `structReachEq`. |
| [`UnitCubeFaces.lean`](Papers/arxiv_2410_03388/UnitCubeFaces.lean) | Section 1.1–1.2: opposite faces, face center symmetry, subspace orthogonality and dimensions (`finrank_faceSubspace`, `finrank_faceCompSubspace`), `J_α`-invariance, partial order `⊑` and complementarity `⊥` (Definition 1). |
| [`CubeBoundary.lean`](Papers/arxiv_2410_03388/CubeBoundary.lean) | Section 1.3–1.4: origin faces `P^0_α`, translation vectors `α^0`, complementary intersections, and cube/face boundary Equations (2)–(4) (`frontier_unitCube_eq`, `faceBoundary_eq_biUnion_compl`, `faceOriginBoundary_eq_biUnion_compl`). |
| [`ProjectionsSections.lean`](Papers/arxiv_2410_03388/ProjectionsSections.lean) | Section 2.1: Lemma 1 (`faceCompProj_fractalCube`), Proposition 2 (`fixedPoint_mem_fractalCube_iff`), Proposition 3 literal counterexample (`prop2_literal_counterexample`) and repaired section theorem (`section_eq_fractalCube`). |
| [`FaceSectionsRefinement.lean`](Papers/arxiv_2410_03388/FaceSectionsRefinement.lean) | Section 2.2–2.3: Theorem 4 (`fractalCube_inter_faceCube`, `fractalCube_inter_faceCube_addOfCompl`), Equation (5) (`fractalCube_cubeBoundary_eqs`) and topological frontier distinction (`eq5_topological_frontier_counterexample`), $p$-th refinement and Lemma 5 (`faceDigitSet_refinementDigitSet`). |
| [`IntersectionGraph.lean`](Papers/arxiv_2410_03388/IntersectionGraph.lean) | Section 3.1–3.2: Proposition 6 (`interSet_eq_faceFractal_inter`), Remark 1 (`faceDigitSet_inter_eq_interDigit`), Remark 2 (`fractalCube_interDigit_eq_structOp`, `fractalCube_interDigit_subset_interSet`), Theorem 7 (`interSet_eq_biUnion_structOp`), $3^k$/$5^k$ bounds (`card_faceCode`, `card_faceCode_le_pairs`), Lemma 8 (`interSet_eq_empty_iff_chain_prod_eq_zero`), self-intersection symmetry (`interSet_self_neg`, `interDigit_self_neg`, `edgeDigit_self_neg`). |
| [`Example1.lean`](Papers/arxiv_2410_03388/Example1.lean) | Section 3.2 Example 1: exact order-6 fractal squares $D_1, D_2$, edge digit sets (`ex1_edge_00_M10`, `ex1_edge_00_0M1`), and `example1_intersection_ncard` (`#F_0 = 24`, `#F_{(-1,0)} = #F_{(0,-1)} = 2`, `#F_{(-1,-1)} = 1`). |
| [`DimensionMeasure.lean`](Papers/arxiv_2410_03388/DimensionMeasure.lean) | Section 3.3 (Part 1): OSC and dimension/measure for $K_D$ and $Q_α$, dimension invariance of `structOp`, Definition 4 (`nuDeg`, `dimExp`), Equation `FviaB` (`interSet_eq_fractalCube_union_iUnion_digitOp`), Theorem 9 Parts 1–2 (`interSet_dimH`, `interSet_hausdorffMeasure_pos`). |
| [`Lemma11ZeroReach.lean`](Papers/arxiv_2410_03388/Lemma11ZeroReach.lean) | Section 3.3 (Part 2a): literal Lemma 10 counterexample (`lemma11_literal_counterexample`) and repaired origin-source Lemma 10 (`interSet_hausdorffMeasure_eq_top_of_zero_reach`). |
| [`MeasureFiniteness.lean`](Papers/arxiv_2410_03388/MeasureFiniteness.lean) | Section 3.3 (Part 2b): graph shift reduction via Proposition 6 yielding general Lemma 10 (`interSet_hausdorffMeasure_eq_top_of_reach`) and Theorem 9 Part 3 (`hausdorffMeasure_interSet_lt_top_iff`). |
| [`Cardinality.lean`](Papers/arxiv_2410_03388/Cardinality.lean) | Section 3.4: repaired Theorem 11.1 (`interSet_ncard_eq_one_of_chain`), Theorem 11.2 finiteness, chain-product bound, and disjointness equality (`interSet_finite_and_ncard_le_of_max_eq_one`, `interSet_ncard_eq_of_pairwiseDisjoint`), Theorem 11.3 (`interSet_countable_of_le_one`), Theorem 11.4 (`interSet_uncountable_of_two_le`). |
| [`CardinalityCounterexamples.lean`](Papers/arxiv_2410_03388/CardinalityCounterexamples.lean) | Section 3.4 counterexamples: shortcut-edge counterexample to literal Theorem 11.1 (`thm12_1_shortcut_counterexample`) and branch-collision counterexample to literal Theorem 11.2 equality (`thm12_2_eq_counterexample`). |
| [`IntersectionProperties.lean`](Papers/arxiv_2410_03388/IntersectionProperties.lean) | Section 3.4 Corollary 12: piecewise and neighbor OIP/FIP definitions, bridge `digitSim_inter_eq_image_interSet`, repaired OIP criterion (`oip_of_disjoint_chains`) with witness (`oip_of_disjoint_chains_witness`), counterexample `cor13_1_oip_counterexample`, repaired neighbor FIP iff (`hasNeighborFIP_iff`), and counterexamples `cor13_2_fip_counterexample`, `cor13_2_piecewise_ne_neighbor_counterexample`. |

## Compiled Source-to-Lean Correspondence

| Compiled source (`230823.tex`) | Lean declaration(s) |
| :--- | :--- |
| Eq. (1), §0 (`:129-136`) | `IsDigitSet`, `digitSim`, `fractalCube`, `fractalCube_eq_biUnion`, `fractalCube_subset_unitCube` |
| §1.1–1.2, Def. 1 `INperp` (`:144-199`) | `FaceCode`, `faceCube_neg_add`, `unitCube_inter_add_eq_faceCube`, `isCompl_faceSubspace`, `finrank_faceSubspace`, `finrank_faceCompSubspace`, `FaceCode.le_iff_faceCube_subset`, `faceCube_addOfCompl`, `FaceCode.isMax_iff_faceIdx_empty` |
| §1.3–1.4, Eqs. (2)–(4) (`:201-238`) | `faceCube_eq_faceShift_add_faceOriginCube`, `faceOriginCube_addOfCompl`, `frontier_unitCube_eq`, `faceBoundary_eq_biUnion_compl`, `faceBoundary_eq_biUnion_gt`, `faceOriginBoundary_eq_biUnion_compl` |
| Lemma 1 `lem1` (`:258`) | `faceCompProj_fractalCube`, `isDigitSet_faceCompProjInt` |
| Proposition 2 `c0inK` (`:265`) | `fixedPoint_mem_digitWordMap_unitCube_iff`, `fixedPoint_mem_fractalCube_iff` |
| Proposition 3 `prop:2` (`:287`) | `section_eq_fractalCube` (repaired), `prop2_literal_counterexample` |
| Theorem 4 `bma0` (`:317`) | `fractalCube_inter_faceCube`, `fractalCube_inter_faceCube_addOfCompl` |
| Eq. (5) `kpk` (`:331-336`) | `fractalCube_cubeBoundary_eqs`, `eq5_topological_frontier_counterexample` |
| Def. 2 & Lemma 5 `Dap` (`:340-359`) | `refinementDigitSet`, `isDigitSet_refinementDigitSet`, `fractalCube_refinement`, `faceDigitSet_refinementDigitSet` |
| Proposition 6 `falfa` (`:378`) | `interSet_eq_faceFractal_inter` |
| Remarks 1–2 `galfa`, `qbma` (`:392-397`) | `faceDigitSet_inter_eq_interDigit`, `fractalCube_interDigit_eq_structOp`, `fractalCube_interDigit_subset_interSet`, `fractalCube_interDigit_dimH`, `fractalCube_interDigit_hausdorffMeasure_pos_and_lt_top`, `fractalCube_dimH` |
| Theorem 7 `IFC`, Eqs. (7)–(8) (`:411-438`) | `interSet_eq_biUnion_structOp` |
| Def. 3, Eq. (9) `Tempty`, Lemma 8 (`:446-485`) | `structEdge`, `structReach`, `card_faceCode`, `card_faceCode_le_pairs`, `structOp_eq_empty_of`, `interSet_eq_empty_iff_chain_prod_eq_zero`, `dimH_structOp_eq` |
| §3.2 Example 1 (`:488-586`) | `ex1D1`, `ex1D2`, `ex1_edge_00_M10`, `ex1_edge_00_0M1`, `example1_intersection_ncard` |
| §3.2 bis Self-intersection (`:588-592`) | `interSet_self_zero`, `interSet_self_neg`, `interDigit_self_neg`, `edgeDigit_self_neg` |
| Def. 4 `nubma` & Eq. `FviaB` (`:596-608`) | `nuDeg`, `dimExp`, `interSet_eq_fractalCube_union_iUnion_digitOp` |
| Theorem 9 `dimthm` (`:601-604`) | `interSet_dimH`, `interSet_hausdorffMeasure_pos`, `hausdorffMeasure_interSet_lt_top_iff` |
| Lemma 10 (`:636`) | `interSet_hausdorffMeasure_eq_top_of_zero_reach`, `interSet_hausdorffMeasure_eq_top_of_reach`, `lemma11_literal_counterexample` |
| Theorem 11.1 (`:671-672`) | `interSet_ncard_eq_one_of_chain` (repaired), `thm12_1_shortcut_counterexample` |
| Theorem 11.2 (`:673-674`) | `interSet_finite_and_ncard_le_of_max_eq_one`, `interSet_ncard_eq_of_pairwiseDisjoint`, `thm12_2_eq_counterexample` |
| Theorem 11.3–11.4 (`:675-676`) | `interSet_countable_of_le_one`, `interSet_uncountable_of_two_le` |
| Corollary 12.1 (OIP, `:679-680`) | `HasNeighborOIP`, `HasPiecewiseOIP`, `HasNeighborOIP.hasPiecewiseOIP`, `oip_of_disjoint_chains`, `oip_of_disjoint_chains_witness`, `cor13_1_oip_counterexample` |
| Corollary 12.2 (FIP, `:682`) | `HasNeighborFIP`, `HasPiecewiseFIP`, `HasNeighborFIP.hasPiecewiseFIP`, `hasNeighborFIP_iff`, `hasPiecewiseFIP_of_max_eq_one`, `cor13_2_fip_counterexample`, `cor13_2_piecewise_ne_neighbor_counterexample` |

## Formalization Notes

This note documents minor typographical and hypothesis discrepancies encountered while formalizing Andrei Tetenov and Dmitry Drozdov, *On the intersection of fractal cubes* (`arXiv:2410.03388v1`, compiled TeX source `230823.tex`). Every counterexample and repaired theorem below is formally proved in `namespace Papers.arxiv_2410_03388` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

*(Numbering note: in `230823.tex`, `thm`, `cor`, `lem`, and `prop` share a single counter, so lines 636, 670, and 679 compile as Lemma 10, Theorem 11, and Corollary 12; some Lean identifiers use `lemma11_*`, `thm12_*`, `cor13_*`.)*

---

### 1. Proposition 3 (`prop:2`, `230823.tex:288`): $P_{\bm{\alpha}}$ vs. $P^0_{\bm{\alpha}}$ in section formula

- **Compiled text (`230823.tex:288`)**: States $K(\sigma_0) = (\sigma_0 + P_{\bm{\alpha}}) \cap K = K_{\Delta_0}$, whereas line 285 defines the cube section using the origin-containing face $P^0_{\bm{\alpha}}$: $(\mathrm{pr}'_{\bm{\alpha}})^{-1}(\sigma_0) \cap P = \sigma_0 + P^0_{\bm{\alpha}}$.
- **Formal counterexample**: `Papers.arxiv_2410_03388.prop2_literal_counterexample` (`ProjectionsSections.lean`) — for $k = 1$, $n = 2$, $D = \{0, 1\}$, $\bm{\alpha} = 1$, and $\delta_0 = 1$, we have $\sigma_0 = 1$, so $\sigma_0 + P_1 = \{2\}$ misses $[0,1]$ while $K_{\Delta_0} = \{1\} \ne \emptyset$.
- **Repaired theorem**: `Papers.arxiv_2410_03388.section_eq_fractalCube` establishes both $(\mathrm{pr}'_{\bm{\alpha}})^{-1}(\sigma_0) \cap K_D = K_{\Delta_0}$ and $(\sigma_0 + P^0_{\bm{\alpha}}) \cap K_D = K_{\Delta_0}$.

---

### 2. Equation (5) (`eq:kpk`, `230823.tex:331-336`): Unit-cube boundary intersection vs. topological frontier

- **Compiled text (`230823.tex:332`)**: Writes $\partial K = \bigcup_{\bm{\alpha} \in A \setminus \{0\}} K_{\bm{\alpha}}$, applying Equations (2)–(4) (`230823.tex:220-238`) for $\partial P^k$, $\partial P_{\bm{\alpha}}$, and $\partial P^0_{\bm{\alpha}}$. In $\mathbb{R}^k$, the right-hand side equals $K \cap \partial P^k$, not the ambient topological frontier $\mathrm{frontier}(K)$ whenever $K$ has boundary points in the interior of $P^k$.
- **Formal counterexample**: `Papers.arxiv_2410_03388.eq5_topological_frontier_counterexample` (`FaceSectionsRefinement.lean`) — for the middle-thirds Cantor set ($k = 1, n = 3, D = \{0, 2\}$), $2/3 \in \mathrm{frontier}(K_D) \setminus (K_D \cap \partial P^1)$.
- **Formalized identity**: `Papers.arxiv_2410_03388.fractalCube_cubeBoundary_eqs` proves the exact cube-boundary and face-boundary identities for $K \cap \partial P^k$, $K_{\bm{\alpha}} \cap \partial P_{\bm{\alpha}}$, and $K^0_{\bm{\alpha}} \cap \partial P^0_{\bm{\alpha}}$.

---

### 3. Example 1 (`230823.tex:514`): Swapped labels for $G_{0,(-1,0)}$ and $G_{0,(0,-1)}$

- **Compiled text (`230823.tex:514-515`)**: Prints $G_{(-1,0)(-1,-1)} = \{(0,2),(0,4)\}$ and $G_{0(-1,0)} = \{(1,2),(1,4),(2,3),(3,2),(3,4),(4,3)\}$, stating that $G_{(0,-1)(-1,-1)}$ and $G_{0(0,-1)}$ are obtained by swapping coordinates. From $D_1, D_2$ (`230823.tex:498,500`) and $G_{\bm{\alpha}\bm{\beta}} = D_1 \cap (D_2 + 6\bm{\alpha} - \bm{\beta})$, the displayed set $\{(1,2),(1,4),(2,3),(3,2),(3,4),(4,3)\}$ is actually $G_{0,(0,-1)}$, while $G_{0,(-1,0)} = \{(2,1),(4,1),(3,2),(2,3),(4,3),(3,4)\}$. Both sets have cardinality $6$, so $\#F_0 = 24$ remains valid.
- **Formalized theorems**: `Papers.arxiv_2410_03388.ex1_edge_00_M10`, `Papers.arxiv_2410_03388.ex1_edge_00_0M1`, and `Papers.arxiv_2410_03388.example1_intersection_ncard` (`Example1.lean`).

---

### 4. Theorem 9, Part 2 (`dimthm`, `230823.tex:601-602`): Nonemptiness hypothesis for positive Hausdorff measure

- **Compiled text (`230823.tex:601-602`)**: States for any $\bm{\alpha} \in A_k$ that the $s(\bm{\alpha})$-dimensional Hausdorff measure $H^{s(\bm{\alpha})}(F_{\bm{\alpha}})$ is positive, without explicitly assuming $F_{\bm{\alpha}} \ne \emptyset$ (implicitly restricting to vertices of the reduced structure graph $\Gamma_\Sigma$). When $F_{\bm{\alpha}} = \emptyset$, $\mu_H^{s(\bm{\alpha})}(\emptyset) = \mu_H^0(\emptyset) = 0$.
- **Repaired theorem**: `Papers.arxiv_2410_03388.interSet_hausdorffMeasure_pos` (`DimensionMeasure.lean`) adds the necessary nonemptiness hypothesis `(interSet n D₁ D₂ α).Nonempty` to establish $0 < \mu_H^{s(\bm{\alpha})}(F_{\bm{\alpha}})$. (Parts 1 and 3, `interSet_dimH` and `hausdorffMeasure_interSet_lt_top_iff`, hold unconditionally.)

---

### 5. Lemma 10 (`230823.tex:636`): Omitted strict reachability assumption $0 \prec \bm{\alpha}$

- **Compiled text (`230823.tex:636-639`)**: States that if $\#G_0 = \#G_{\bm{\alpha}} = l$, $s = \log_n l$, and $\#G_{\bm{\beta}} \le l$ for all $\bm{\beta} \succ 0$, then $H^s(F_0) = \infty$, without explicitly stating $0 \prec \bm{\alpha}$ (intended from line 630 in the Theorem 9 proof, $\bm{\beta} \succ \bm{\alpha}$).
- **Formal counterexample**: `Papers.arxiv_2410_03388.lemma11_literal_counterexample` (`Lemma11ZeroReach.lean`) — for $k = 2$, $n = 4$, $D_1 = \{(0,0),(0,2),(3,0),(3,2)\}$, $D_2 = \{(0,0),(0,1),(0,2),(0,3)\}$, $\bm{\alpha} = (1, 0) \ne 0$, and $l = 2$, we have $\#G_0 = \#G_{\bm{\alpha}} = 2$ and $\#G_{\bm{\beta}} \le 2$ for every $\bm{\beta} \succ 0$ (with $0 \prec (0,-1)$ nonempty and $\#G_{(0,-1)} = 1$), yet $F_0$ has finite $\log_4 2$-dimensional Hausdorff measure.
- **Repaired theorems**: `Papers.arxiv_2410_03388.interSet_hausdorffMeasure_eq_top_of_zero_reach` (`Lemma11ZeroReach.lean`) and `Papers.arxiv_2410_03388.interSet_hausdorffMeasure_eq_top_of_reach` (`MeasureFiniteness.lean`) assume $0 \prec \bm{\alpha}$ and $\bm{\alpha} \prec \bm{\beta}$, respectively.

---

### 6. Theorem 11, Part 1 (`230823.tex:671-672`): Shortcut edges within a chain

- **Compiled text (`230823.tex:671-672`)**: States that $F_{\bm{\alpha}}$ is a singleton if $\Gamma_{\bm{\alpha}}$ is a chain $\bm{\alpha} = \bm{\alpha}_1 \prec \dots \prec \bm{\alpha}_p$ with $\#G_{\bm{\alpha}_j \bm{\alpha}_{j+1}} = 1$, $G_{\bm{\alpha}_j} = \emptyset$ ($j \le p - 1$), and $\#G_{\bm{\alpha}_p} = 1$, without ruling out direct shortcut edges $G_{\bm{\alpha}_j \bm{\alpha}_m} \ne \emptyset$ ($j + 1 < m$).
- **Formal counterexample**: `Papers.arxiv_2410_03388.thm12_1_shortcut_counterexample` (`CardinalityCounterexamples.lean`) — for $k = 2, n = 4, D_1 = \{0,2\}^2, D_2 = \{(1,0),(1,1),(3,1),(3,3)\}, \bm{\alpha} = 0$, $\Gamma_0$ is the chain $0 \prec (-1,0) \prec (-1,-1)$ satisfying every literal hypothesis, yet the shortcut $G_{0,(-1,-1)} = \{(2,2)\}$ gives $F_0 = \{(1/2,1/8), (1/2,1/2)\}$ (`ncard = 2 ≠ 1`).
- **Repaired theorem**: `Papers.arxiv_2410_03388.interSet_ncard_eq_one_of_chain` (`Cardinality.lean`) adds the shortcut-exclusion assumption $G_{\gamma_j, \gamma_m} = \emptyset$ for $j + 1 < m$.

---

### 7. Theorem 11, Part 2 (`230823.tex:673-674`): Branch collisions in cardinality sum

- **Compiled text (`230823.tex:673-674`)**: Claims $\#F_{\bm{\alpha}}$ equals the sum $\sum \prod_{j=1}^{p-1} \#G_{\bm{\alpha}_j \bm{\alpha}_{j+1}}$ over maximal directed chains from $\bm{\alpha}$, omitting a disjointness hypothesis across branches.
- **Formal counterexample**: `Papers.arxiv_2410_03388.thm12_2_eq_counterexample` (`CardinalityCounterexamples.lean`) — for $k = 2, n = 3, D_1 = \{(1,0),(0,1),(0,2),(2,0)\}, D_2 = \{(0,0),(2,2)\}, \bm{\alpha} = 0$, $\Gamma_0$ consists of $0 \to (-1,0)$ and $0 \to (0,-1)$ with chain-product sum $2$, yet both branches map to $(1/3, 1/3)$, so $\#F_0 = 1 \ne 2$.
- **Repaired theorems**: `Papers.arxiv_2410_03388.interSet_finite_and_ncard_le_of_max_eq_one` proves finiteness and the sharp upper bound, and `Papers.arxiv_2410_03388.interSet_ncard_eq_of_pairwiseDisjoint` (`Cardinality.lean`) establishes exact equality under branchwise disjointness.

---

### 8. Corollary 12, Part 1 (`230823.tex:679-680`): OIP characterization

- **Compiled text (`230823.tex:679-680`)**: States that $K$ has the one-point intersection property if and only if $\Gamma(\Sigma)$ is a union of chains $0 \prec \bm{\alpha}_{i1} \prec \dots \prec \bm{\alpha}_{i p_i}$ with all $\bm{\alpha}_{ij}$ distinct, $\#G_{\bm{\alpha}_{i p_i}} = 1$, $\#G_{\bm{\alpha}_{ij}\bm{\alpha}_{i,j+1}} = 1$, and $G_{\bm{\alpha}_{ij}} = \emptyset$. Even for `HasNeighborOIP` (and hence `HasPiecewiseOIP`), necessity fails because nonempty vertices $\bm{\alpha} \ne 0$ can be unreachable from $0$ and chains from $0$ can share vertices while each $F_{\bm{\alpha}}$ remains a singleton; sufficiency also requires excluding shortcuts as in Theorem 11.1.
- **Formal counterexample**: `Papers.arxiv_2410_03388.cor13_1_oip_counterexample` (`IntersectionProperties.lean`) — $k = 3, n = 3, D = \{(0,0,1),(0,0,2),(0,1,0),(0,2,0),(2,0,0),(2,2,2)\}$ satisfies both `HasNeighborOIP` and `HasPiecewiseOIP`, yet $(1,0,0)$ is nonempty and unreachable from $0$ while $(0,1,0)$ and $(0,0,1)$ merge at $(0,1,1)$.
- **Repaired theorem**: `Papers.arxiv_2410_03388.oip_of_disjoint_chains` (`IntersectionProperties.lean`, with non-vacuity witness `oip_of_disjoint_chains_witness`).

---

### 9. Corollary 12, Part 2 (`230823.tex:682`): Maximal root $\bm{\alpha} = 0$ and neighbor vs. piecewise FIP

- **Compiled text (`230823.tex:682`)**: States that $K$ has FIP if and only if $\#G_{\bm{\alpha}} = 1$ for all maximal $\bm{\alpha}$ in $\Gamma(\Sigma)$ and $\#G_{\bm{\alpha}} = 0$ for all other $\bm{\alpha} \ne 0$. When $\bm{\alpha} = 0$ is maximal in $\Gamma(\Sigma)$ (because every $F_{\bm{\alpha}}$ for $\bm{\alpha} \ne 0$ is empty), `#G_0 = #D` need not equal $1$ for $K$ to have FIP. Moreover, piecewise FIP (`HasPiecewiseFIP`, finiteness of $S_{d_1}(K) \cap S_{d_2}(K)$ for $d_1 \ne d_2$) is strictly weaker than neighbor FIP (`HasNeighborFIP`, finiteness of $F_{\bm{\alpha}}$ for $\bm{\alpha} \ne 0$).
- **Formal counterexamples**: `Papers.arxiv_2410_03388.cor13_2_fip_counterexample` ($k = 1, n = 4, D = \{1, 2\}$ satisfies both neighbor and piecewise FIP while $0$ is maximal with $\#G_0 = 2 \ne 1$) and `Papers.arxiv_2410_03388.cor13_2_piecewise_ne_neighbor_counterexample` ($k = 2, n = 3, D = \{0, 2\}^2$ satisfies piecewise OIP/FIP while $F_{(1,0)}$ is uncountable) (`IntersectionProperties.lean`).
- **Repaired theorems**: `Papers.arxiv_2410_03388.hasNeighborFIP_iff` and `Papers.arxiv_2410_03388.hasPiecewiseFIP_of_max_eq_one` (`IntersectionProperties.lean`).
