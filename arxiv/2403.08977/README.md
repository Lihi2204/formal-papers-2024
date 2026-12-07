# On maximum-sum matchings of bichromatic points (`arXiv:2403.08977`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oscar Chacón-Rivera and Pablo Pérez-Lantero,
*On maximum-sum matchings of bichromatic points* (`arXiv:2403.08977`).
Every compiled lemma, proposition, and theorem of the paper is formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On maximum-sum matchings of bichromatic points*
- **Author(s)**: Oscar Chacón-Rivera, Pablo Pérez-Lantero
- **Copyright**: Copyright © 2024 Oscar Chacón-Rivera, Pablo Pérez-Lantero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08977 (`arXiv:2403.08977v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2403_08977` and are exported through the root
module `Papers/arxiv_2403_08977.lean`:

- `Papers/arxiv_2403_08977/Defs.lean`: planar geometry definitions on `EuclideanSpace ℝ (Fin 2)`
  (`Point`, `quadrance`, `diametralDisk`, `lineThrough`, `projOntoLine`, `ray`, `wedge`,
  `triangle`), admissible continuous semi-metrics (`IsAdmissibleSemiMetric`, properties P1--P4),
  max-sum bichromatic matchings (`IsMaxSumMatching`, `IsMaxSumMatchingFin`, `IsMaxSumTriple`),
  and the regions `H(p, q)` (`upperRegion`), `h(p, q)` (`lowerRegion`), and `S(p, q)` (`strip`).
- `Papers/arxiv_2403_08977/Characterization.lean`: proofs that both Euclidean distance and squared
  Euclidean distance satisfy properties P1--P4 (`dist_isAdmissibleSemiMetric`,
  `quadrance_isAdmissibleSemiMetric`), together with Section 2 (`sec:characterization`):
  Lemma 2.1 (`lemma_one`), Lemma 2.2 (`lemma_two`), Theorem 2.3 (`theorem_characterization`), and
  a concrete non-collinear witness (`theorem_characterization_witness`).
- `Papers/arxiv_2403_08977/CommonIntersection.lean`: Section 3 (`sec:proof`): Helly's theorem in
  `ℝᵐ` (`theorem_helly`, via Mathlib's `Convex.helly_theorem_set`), triple strip nonemptiness
  (`strip_inter_nonempty_of_isMaxSumTriple`), Propositions 3.2 and 3.3 (`prop_one`, `prop_two`),
  the 2- and 3-pair common-intersection theorems (`common_intersection_two`,
  `common_intersection_three`), Huemer et al.'s common-intersection theorem (`theorem_huemer`,
  `theorem_huemer_indexed`), a 4-pair non-degenerate witness (`theorem_huemer_witness`), and the
  obtuse-angle Case 3 counterexample (`case3_obtuse_counterexample`).

## Main Results

| Source item (`main.tex`) | Lean declaration |
| :--- | :--- |
| Lemma 2.1 (`lem:1`, `main.tex:172-174`) | `Papers.arxiv_2403_08977.lemma_one` |
| Lemma 2.2 (`lem:2`, `main.tex:214-216`) | `Papers.arxiv_2403_08977.lemma_two` |
| Theorem 2.3 (`theo:characterization`, `main.tex:240-246`) | `Papers.arxiv_2403_08977.theorem_characterization` |
| Theorem 3.1 (Helly, `thm:helly`, `main.tex:254-256`) | `Papers.arxiv_2403_08977.theorem_helly` |
| Proposition 3.2 (`prop:1`, `main.tex:262-267`) | `Papers.arxiv_2403_08977.prop_one` |
| Proposition 3.3 (`prop:2`, `main.tex:303-305`) | `Papers.arxiv_2403_08977.prop_two` |
| Theorem 3.4 (Huemer et al., `main.tex:388-390`) | `Papers.arxiv_2403_08977.theorem_huemer` (and `Papers.arxiv_2403_08977.theorem_huemer_indexed`) |

## Formalization Notes

- **Obtuse-angle subcase in Case 3 (`main.tex:337`, `arXiv:2403.08977`)**: In the proof of the
  3-point common-intersection step for Theorem 3.4, Case 3 assumes without loss of generality that
  `z` lies outside all three wedges with `c ∈ Δabz` and asserts that the orthogonal projection of
  `z` onto `ℓ(ac)` lies in `τ(ac) \ ac`, concluding `c ∈ ℬ(aa')`. That intermediate projection
  claim holds whenever `∠acb ≤ π / 2`, but fails when `∠acb` is obtuse. The compiling theorem
  `Papers.arxiv_2403_08977.case3_obtuse_counterexample` verifies this on the concrete 6-point
  non-collinear configuration `a = (1, 0)`, `b = (-1, 1)`, `c = (0, 0)`, `a' = (1, -3)`,
  `b' = (4, -1)`, `c' = (3, -2)`, and `z = (2, -3)` under all standing hypotheses: the matching is
  max-sum for `quadrance`, `z ∈ S(a, b) ∩ S(b, c) ∩ S(c, a)`, `c ∈ Δabz`, and `z` lies outside
  `ω(abc)`, `ω(bca)`, and `ω(cab)`, yet `projOntoLine a c z ∉ ray a c \ segment ℝ a c` and
  `c ∉ diametralDisk a a'`. Nevertheless, the common intersection `ℬ(aa') ∩ ℬ(bb') ∩ ℬ(cc')` is
  still nonempty (containing `a` in this example), and our formalization proves Case 3 and Theorem
  3.4 in full generality by handling the obtuse subcases (yielding either `projOntoLine a c z` or
  `a`, and symmetrically `projOntoLine b c z` or `b`).
- **Proof structure for Lemma 2.2 (`main.tex:227-229`) and Helly's theorem (`main.tex:254-256`)**:
  Property P4 is formalized using `IsPreconnected` so that empty level sets are considered
  connected (matching standard topology and ensuring that Euclidean distance satisfies P4 for all
  `t ∈ ℝ`, as verified by `dist_isAdmissibleSemiMetric`). Lemma 2.2 is proved directly via the
  connectedness of closed superlevel sets (`isConnected_superlevel_of_isConnected_levelSet`) and
  the Intermediate Value Theorem on the level sets of P4, avoiding boundary-connectedness edge
  cases when a half-region equals `ℝ²`. In `theorem_helly`, the standard cardinality assumption
  `m + 1 ≤ F.card` is stated explicitly, and the unused closedness hypothesis for finite families
  is omitted via Mathlib's `Convex.helly_theorem_set`.
