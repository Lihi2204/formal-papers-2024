# Formalization of *Theorem Discovery Amongst Cyclic Polygons* (`arXiv:2401.13002`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philip Todd, *Theorem Discovery Amongst Cyclic Polygons*
(`arXiv:2401.13002`, DOI: `10.4204/EPTCS.398.18`), verified unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Theorem Discovery Amongst Cyclic Polygons*
- **Author(s)**: Philip Todd
- **Copyright**: Copyright © 2024 Philip Todd (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13002 (`arXiv:2401.13002v1`); DOI: https://doi.org/10.4204/EPTCS.398.18
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, theorems, matrix derivations, examples,
combinatorial orbit counts, and angle-propagation proofs in `arXiv:2401.13002`:

1. **Cyclic polygons and angle geometry** (`Papers.arxiv_2401_13002.CyclicPolygon`):
   unit-circle polygons in `EuclideanSpace ℝ (Fin 2)`, directed turning angles
   $\alpha(u_{i-1}, u_i) \in (-\pi, \pi]$, cumulative angles $\theta_i$, existence and
   uniqueness of the integer winding number $W$ ($\theta_m = \theta_0 + 2\pi W$), bisector
   angles $\phi_i = \frac{1}{2}(\theta_i + \theta_{i-1})$, pairwise differences
   $\delta_{ij} = \phi_j - \phi_i$, supporting lines $L_i$, Cramer-rule intersections $q_{ij}$,
   geometric angles $\psi_{ij} = \angle p_{i-1} q_{ij} p_j$, and the convex winding-number-1
   angle relation $\delta_{ij} = \pi - \mathrm{sgn}(w_i \wedge w_j) \cdot \psi_{ij}$
   (`main.tex:296-300`).
2. **General $2n$-gon theorem, cyclic quadrilateral, parallel opposite sides, and decagon
   example** (`Papers.arxiv_2401_13002.GeneralTheorem`):
   the $7 \times 9$ and reduced/triangularized $4 \times 6$ cyclic quadrilateral systems and
   opposite-angle supplement (`main.tex:66-180`), the general $2n \times 3n$ matrix equation
   and Tupero triangularization proof of Theorem 2.1 (`\label{generaltheorem}`,
   `main.tex:185-267`), the Section 1 parallel opposite-sides theorem for odd $n$ (hexagon,
   decagon, and general odd $n$) with a concrete convex cyclic octagon counterexample
   (`main.tex:36`), and both orientation regimes of the Section 4 cyclic decagon example
   (`main.tex:302-358`) with concrete geometric witnesses.
3. **Combinatorics of conforming side pairings** (`Papers.arxiv_2401_13002.SidePairings`,
   `SidePairingRotations`, `SidePairingOrbits`):
   parity-reversing involutions on `ZMod (2 * n)`, bijections with `Equiv.Perm (Fin n)` and
   unordered sets of $n$ odd-difference ordered pairs ($n!$ total), and Burnside's lemma
   proofs of the exact dihedral $D_{2n}$ orbit counts `1, 3, 5, 17, 53, 260` for
   $n = 2, 3, 4, 5, 6, 7$ (`main.tex:271-285`).
4. **Automated problem generator, point merging, and pentagon theorem**
   (`Papers.arxiv_2401_13002.ProblemGenerator`):
   the seven angle-generation rules (`main.tex:376-384`), soundness of the symbolic
   linear-combination angle propagation algebra and auxiliary-angle elimination
   (`main.tex:391-418`), Figure 5(a)–(c) point-merging identities (`main.tex:363-373`),
   Figure 6's cyclic hexagon identity $\angle BDE = \angle ACE + \angle AFB$
   (`main.tex:388, 396-416`), and Theorem 5.1 (`main.tex:428-459`, Figure 7) with a concrete
   non-regular Pythagorean-triple witness.
5. **Distinct cyclic hexagon and pentagon diagram collections**
   (`Papers.arxiv_2401_13002.HexagonDiagrams`, `PentagonDiagramAdj`, `PentagonDiagrams`):
   Burnside's lemma enumeration of distinct marked angle-pair diagrams modulo dihedral symmetry:
   exactly `49` cyclic hexagon diagrams modulo $D_6$ (`main.tex:463`), and exactly `54`
   vertex-merged cyclic pentagon diagrams modulo $D_5$ (`main.tex:465`), partitioned into
   `40` adjacent-merged (tangent/center) diagrams and `14` opposite-merged (two-triangle)
   diagrams.

## Main Results

| Source (`main.tex`) | Lean declaration (`Papers.arxiv_2401_13002`) |
| :--- | :--- |
| Section 1 parallel opposite sides, odd $n$ (`L36`) | `parallel_opposite_sides_of_odd`, `hexagon_parallel_opposite_sides`, `decagon_parallel_opposite_sides` |
| Section 1 cyclic octagon counterexample (`L36`) | `octagon_parallel_opposite_sides_counterexample` |
| Section 2 winding number $\theta_m = \theta_0 + 2\pi W$ (`L58`) | `CyclicPolygon.existsUnique_windingNumber`, `CyclicPolygon.theta_last_eq_two_pi_mul_windingNumber` |
| Section 2.1 cyclic quadrilateral systems & supplement (`L80-180`) | `quadSystemMatrix_mulVec`, `triangularizeRows_quadMatrix`, `quad_delta_sum_eq_pi`, `quad_psi_sum_eq_pi` |
| Theorem 2.1 (`\label{generaltheorem}`, `L185-267`) | `generalMatrix_mulVec`, `triangularizeRows_generalMatrix_last`, `general_theorem`, `general_theorem_psi` |
| Section 3.1 $n!$ pairings & $D_{2n}$ orbit counts (`L279-285`) | `ParityMatching.equivPerm`, `card_conformingPairSet`, `card_sidePairing_orbits_two`..`seven` |
| Section 3.3 $\delta_{ij} = \pi - s \cdot \psi_{ij}$ (`L296-300`) | `CyclicPolygon.IsConvexWindingOne.delta_eq_pi_sub_sign_mul_psi`, `delta_first_last_eq_pi_add_interior_angle` |
| Section 4 decagon example, both regimes (`L309-357`) | `decagon_delta_eq`, `decagon_psi_eq_cw`, `decagon_psi_eq_ccw`, `decagon_cw_witness`, `decagon_ccw_witness` |
| Section 5 Figure 5(a)–(c) (`L363-373`) | `figure5a_convex_cyclic_hexagon`, `figure5b_convex_cyclic_pentagon`, `figure5c_convex_cyclic_pentagon_center` |
| Section 5 seven angle rules (`L376-384`) | `rule1_angle_add_of_ray_between`, `rule2_triangle_angle_sum`, `rule3_linear_pair_angle_sum`, `rule4_inscribed_angle_same_side`, `rule5_cyclicQuad_opposite_angles`, `rule6_central_angle_same_side`, `rule6_central_angle_opp_side`, `rule7_isosceles_radius_angle` |
| Section 5 linear-combination engine (`L391-418`) | `AngleExpr.eval_sub_eq_zero_of_eq`, `AngleExpr.coeff_last_eq_zero_of_two_values`, `AngleExpr.figure6_generator_vector_trace` |
| Section 5 Figure 6 (`L388, 396-416`) | `figure6_cyclic_hexagon_angle` |
| Theorem 5.1 (`L428-459`, Figure 7) | `theorem_pentagon_intersections`, `pentagon_theorem_witness` |
| Section 5 distinct cyclic hexagon diagrams (`L463`) | `card_hexagonDiagram_orbits` (`= 49`) |
| Section 5 distinct cyclic pentagon diagrams (`L465`) | `card_adjPentagonDiagram_orbits` (`= 40`), `card_oppPentagonDiagram_orbits` (`= 14`), `card_pentagonDiagram_orbits` (`= 54`) |

## Upstream Reuse

* `PaperLib.Geometry.Euclidean.AnnulusTrilateration`: `EuclideanGeometry.planarCross` and
  `EuclideanGeometry.planarCross_ne_zero_iff_not_collinear` (for planar cross products, line
  intersections, and half-plane characterizations).
* `PaperLib.Geometry.Euclidean.Concircular.Basic`: `EuclideanGeometry.concyclic_of_subset_sphere_of_le`,
  `EuclideanGeometry.cyclicQuad_same_side_angles_eq`, and
  `EuclideanGeometry.cyclicQuad_opposite_angles_add_eq_pi` (for Rules 4 and 5 and Theorem 5.1).
* `Mathlib`: `EuclideanSpace ℝ (Fin 2)`, `EuclideanGeometry.angle`, `AffineSubspace.SOppSide`,
  `AffineSubspace.SSameSide`, `Complex.arg`, `DihedralGroup`, `MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group`,
  `Sym2`, and `Matrix.mulVec`.

## Conventions and Scope

- **Angle units in Theorem 5.1 (`main.tex:428-459`, `arXiv:2401.13002`)**: While Sections 2–4
  and Figure 5 use radians ($\pi$, $2\pi$, $3\pi/2$), Theorem 5.1 and its proof write angles in
  degrees ($90$, $180$, $360$). In `theorem_pentagon_intersections`, angles use Mathlib's
  canonical radian convention (`EuclideanGeometry.angle`), where $90^\circ = \pi / 2$.
- **Diagram order and side conditions (`main.tex:363, 428-459, 471`, `arXiv:2401.13002`)**: As
  the author notes in Section 6 (`main.tex:471`), identities phrased in terms of undirected
  non-reflex angles depend on the relative order and half-plane configuration of the diagram.
  Accordingly, `theorem_pentagon_intersections` states explicitly the strict betweenness, ray,
  and opposite-side incidence conditions depicted in Figure 7 and used in `main.tex:432-458`,
  and `pentagon_theorem_witness` verifies that all hypotheses are jointly inhabited by a
  non-regular rational-coordinate cyclic pentagon on the unit circle. Similarly,
  `figure5c_convex_cyclic_pentagon_center` states the center-position condition
  $\pi \le \theta_E - \theta_A$ placing $O$ on the $B, C, D$-side of chord $AE$ (which holds
  whenever the circumcenter lies inside the convex pentagon).
- **Wraparound adjacent pair $(1, 2n)$ in Section 3.3 (`main.tex:65, 299`, `arXiv:2401.13002`)**:
  For every pair $1 \le i < j \le 2n$ with $(i, j) \neq (1, 2n)$ and non-parallel sides,
  `CyclicPolygon.IsConvexWindingOne.delta_eq_pi_sub_sign_mul_psi` establishes
  $\delta_{ij} = \pi - \mathrm{sgn}(w_i \wedge w_j) \cdot \psi_{ij}$ literally for
  $\psi_{ij} = \angle p_{i-1} q_{ij} p_j$. For the wraparound adjacent pair $(1, 2n)$, the
  lines $L_1$ and $L_{2n}$ intersect at $q_{1, 2n} = p_0 = p_{2n}$ (making the literal vertex
  triple $(p_0, q_{1, 2n}, p_{2n})$ coincide), while the non-degenerate interior angle
  $\angle p_1 p_0 p_{2n-1}$ satisfies the same relation
  $\delta_{1, 2n} = \pi + \angle p_1 p_0 p_{2n-1}$
  (`CyclicPolygon.IsConvexWindingOne.delta_first_last_eq_pi_add_interior_angle`).
