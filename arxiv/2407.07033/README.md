# The Dyn–Farkhi Conjecture and the Convex Hull of a Sumset in Two Dimensions (`arXiv:2407.07033`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Meyer's paper *"The Dyn–Farkhi conjecture and the convex hull of a
sumset in two dimensions"* (`arXiv:2407.07033`, *Proceedings of the American Mathematical
Society*). Every definition, theorem, lemma, claim, remark, and example in the compiled source is
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. All definitions, lemmas, claims, remarks, examples, and theorems in Mark Meyer, *"The
Dyn–Farkhi conjecture and the convex hull of a sumset in two dimensions"* (`arXiv:2407.07033`,
DOI `10.1090/proc/17313`) hold as stated and are formalized directly under standard Lean axioms.

## Source & Attribution

- **Title**: *The Dyn–Farkhi conjecture and the convex hull of a sumset in two dimensions*
- **Author(s)**: Mark Meyer
- **Copyright**: Copyright © 2025 Mark Meyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07033 (`arXiv:2407.07033v2`); DOI: https://doi.org/10.1090/proc/17313; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Structure

For a compact set $A \subseteq \mathbb{R}^n$, let
$$d(A) := \sup_{a \in \mathrm{conv}(A)} \inf_{x \in A} \|x - a\|$$
denote the Hausdorff distance from $A$ to its convex hull (`hullHausdorffDist`). Dyn and Farkhi
(2004) conjectured that $d^2(A + B) \le d^2(A) + d^2(B)$ for all compact sets
$A, B \subseteq \mathbb{R}^n$. While Fradelizi, Madiman, Marsiglietti, and Zvavitch (2018)
disproved this conjecture in dimensions $n \ge 3$, Meyer proves that the conjecture holds — and
gives the sharp upper bound for $d(A + B)$ in terms of $d(A)$ and $d(B)$ — in dimension $n = 2$.

All declarations live in `namespace Papers.arxiv_2407_07033` across five leaf modules exported
by `Papers/arxiv_2407_07033.lean`:

| Module | Contents | Key Lean Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Core non-convexity functionals ($d(A)$, $\mathrm{rad}(A)$, $v(A)$, $d^{(K)}(A)$), Cassels's Theorem, Starr's Theorem, Lemma 3.4, Remark 3.2, and Section 4 gauge identity | `hullHausdorffDist`, `minEnclosingRadius`, `effectiveVariance`, `effectiveStdDev`, `cassels_theorem`, `starr_theorem`, `infDist_add_le_hullHausdorffDist`, `hullHausdorffDist_add_le_of_convex`, `genHullHausdorffDist_eq_sSup_sInf_gauge` |
| `TrianglesParallelograms.lean` | Acute, right, and obtuse triangle formulas (Lemmas 3.1–3.2, Remark 3.1), parallelogram inequality (Lemma 3.3), and Examples 2.1–2.2 | `hausdorff_distance_acute_triangle`, `hausdorff_distance_right_triangle`, `hausdorff_distance_obtuse_triangle`, `hullHausdorffDist_rectangle`, `hausdorff_distance_parallelogram`, `hullHausdorffDist_parallelogram_le`, `example_2_1`, `example_2_2` |
| `OneDimensional.lean` | One-dimensional sumset bound in $\mathbb{R}^n$ (Lemma 3.5), Meyer's optimal $m$-set bound in $\mathbb{R}$, and Fradelizi et al.'s $q$-subadditivity threshold in $\mathbb{R}^3$ (Theorem 1.3) | `one_set_one_dimensional`, `hullHausdorffDist_sum_le_real`, `exists_eq_hullHausdorffDist_sum_real`, `fradelizi_rpow_subadditive_iff` |
| `PlanarSumsetHull.lean` | Boundary sumset convex-hull decomposition, planar supporting-line segment lemma, opposite-halfspace minimum-distance estimate (Claim 3.1), and full-dimensional planar sumset decomposition (Lemma 3.6) | `convexHull_add_eq_union_frontier_add`, `exists_segment_mem_frontier_diff`, `exists_min_dist_opposite_halfspaces`, `exists_segment_bridge_add`, `sumset_convexhull_two_dimension` |
| `MainTheorem.lean` | Resolution and optimality of the planar Dyn–Farkhi conjecture (Theorem 1.4) and full-dimensional intended-domain non-vacuity witness | `hullHausdorffDist_add_sq_le_two_dim`, `exists_compact_hullHausdorffDist_eq_two_dim`, `dyn_farkhi_2_dimension`, `intended_domain_planar_sumset_witness` |
