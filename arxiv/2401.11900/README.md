# Showing Proofs, Assessing Difficulty with GeoGebra Discovery (`arXiv:2401.11900`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the algebraic proof-certificate framework, syzygy-degree complexity
measure, and worked geometric examples from Zoltán Kovács, Tomás Recio, and M. Pilar Vélez,
*Showing Proofs, Assessing Difficulty with GeoGebra Discovery* (`arXiv:2401.11900`), proved
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Showing Proofs, Assessing Difficulty with GeoGebra Discovery*
- **Author(s)**: Zoltán Kovács, Tomás Recio, M. Pilar Vélez
- **Copyright**: Copyright © 2024 Zoltán Kovács, Tomás Recio, M. Pilar Vélez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11900 (`arXiv:2401.11900v1`); DOI: https://doi.org/10.4204/EPTCS.398.8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all algebraic definitions, general proof-certificate theorems, and concrete
geometric-algebraic case studies appearing in the compiled source `main.tex`
(Sections 1–3). Informal software-interface descriptions (GeoGebra Discovery UI screenshots in
Figures 1–3, which are not bundled in the source archive) and open research questions (Section 4)
are outside the scope of formalization.

### Module Structure

All declarations live in `namespace Papers.arxiv_2401_11900` and are re-exported by
`Papers/arxiv_2401_11900.lean`:

- **`Papers/arxiv_2401_11900/Defs.lean`** — Core algebraic definitions (`main.tex:85-158`):
  syzygies (`IsSyzygy`, `syzygySubmodule`), Rabinowitsch negation (`embedSlack`, `negatedThesis`,
  `negatedThesisSystem`), formal and geometric truth (`IsFormallyTrue`, `IsGeometricallyTrue`,
  `VanishesOnZeroLocus`), total degree with `deg 0 = ⊥` (`polyDegree`, `syzygyDegree`), and
  minimum direct and refutation complexities (`directComplexity`, `refutationComplexity`).
- **`Papers/arxiv_2401_11900/Theory.lean`** — General theorems (`main.tex:86-158, 217, 310`):
  `(1, -h)` syzygy characterizations (`isFormallyTrue_iff_exists_syzygy`,
  `isGeometricallyTrue_iff_exists_syzygy`), formal-to-geometric implication, the Rabinowitsch
  equivalence over arbitrary commutative rings (`isGeometricallyTrue_iff_mem_radical`),
  Hilbert's Nullstellensatz characterization over algebraically closed fields
  (`isGeometricallyTrue_iff_vanishesOnZeroLocus`), insertion of elimination-ideal non-degeneracy
  conditions (`elimination_nondegeneracy_isGeometricallyTrue`,
  `eval_eq_zero_of_elimination_nondegeneracy`), sharp Rabinowitsch degree-shift bounds
  (`hasRefutationSyzygyOfDegree_add_one_of_direct`,
  `not_hasRefutationSyzygyOfDegree_one_of_not_direct_zero`,
  `refutationComplexity_eq_two_of_direct_one`), four-point and parallelogram degree obstructions,
  and monotonicity under variable specialization (`directComplexity_aeval_le`).
- **`Papers/arxiv_2401_11900/Example1Midpoint.lean`** — Section 3.1 (`main.tex:155-158`):
  midpoint equidistance `|FA|² = |FB|²`, showing that the substituted thesis simplifies identically
  to `0` (`example1Thesis_eq_zero`) with direct complexity `⊥ < 0`
  (`example1_directComplexity_eq_bot`) and refutation complexity `0`, alongside the un-eliminated
  2-hypothesis formulation (exact direct complexity `1`, refutation complexity `2`) and the
  coordinate-plane squared-distance equidistance identity (`example1_midpoint_sqDist_eq`).
- **`Papers/arxiv_2401_11900/Example2Medians.lean`** — Section 3.2 (`main.tex:160-230`):
  concurrence of the three medians of a triangle, establishing an explicit degree-`1` direct
  syzygy (`example2_direct_syzygy`), exact complexities `directComplexity = 1` and
  `refutationComplexity = 2`, a non-degenerate triangle witness (`example2_nondegenerate_witness`),
  the repaired general `plex` decomposition (`example2_plex_identity`), a compiling counterexample
  for the literal vector printed at `main.tex:213` (`example2_line213_literal_counterexample`),
  and exact verification of the specialized `A = (0, 0), B = (0, 1)` `tdeg` Gröbner-basis
  decomposition (`example2Spec_tdeg_identity`, `example2Spec_tdeg_G7_and_G8_degree_two`).
- **`Papers/arxiv_2401_11900/Example3Altitudes.lean`** — Section 3.3 & Figures 1–2
  (`main.tex:114-131, 233-303`): concurrence of triangle altitudes across four algebraic encodings:
  direct perpendicularity (general and specialized `A = (0, 0), B = (0, 1)`: exact direct
  complexity `0`, refutation complexity `1`), the substitution identity (`main.tex:268-271`), the
  Figure 1 8-generator translation-vector ideal (exact direct complexity `1`, refutation complexity
  `2`), the specialized Figure 2 system (exact direct complexity `1`, exact refutation complexity
  `2`), and the comparative complexity hierarchy across Examples 1–3
  (`examples_complexity_hierarchy`).

## Formalization Notes

1. **General `plex` coefficient vector for `G[7]` in Example 2 (`main.tex:211-213`, `arXiv:2401.11900`)**:
   In the general (unspecialized) medians calculation at `main.tex:213`, the printed coefficient
   vector for `G[7]`, `[0, 2g₂ - 2, -2g₁, -2g₂, 0, 2, 2g₁, -2]`, matches verbatim the specialized
   `A = (0, 0), B = (0, 1)` vector for `G[7]` at `main.tex:226` rather than a general-vertex
   combination. Theorem `Papers.arxiv_2401_11900.example2_line213_literal_counterexample` proves
   that substituting the literal `main.tex:213` vectors into the `plex` identity (`main.tex:211`)
   does not reproduce the general thesis polynomial (witnessed at `e₂ = 1` with all other
   coordinates `0`). The exact repaired general `plex` element
   `G[7] = (g₁ - f₁)(2f₂ - d₂ - e₂) - (g₂ - f₂)(2f₁ - d₁ - e₁)` (`example2PlexG7_eq`, expressed as
   a degree-`1` combination of `H₁, …, H₈`) satisfies the `plex` identity (`main.tex:211`)
   identically (`Papers.arxiv_2401_11900.example2_plex_identity`), confirming the paper's
   conclusion that the general medians statement has exact direct complexity `1`
   (`example2_directComplexity_eq_one`).
2. **Degree-`2` summands in the specialized `tdeg` medians expression (`main.tex:219-230`, `arXiv:2401.11900`)**:
   Under the specialized ordering `[H_{f₁}, H_{d₁}, H_{d₂}, H_{e₁}, H_{f₂}, H_{BD}, H_{e₂}, H_{AE}]`
   with `A = (0, 0), B = (0, 1)`, the paper's `tdeg` Gröbner-basis identity at `main.tex:219-229`
   holds identically (`Papers.arxiv_2401_11900.example2Spec_tdeg_identity`). While `main.tex:230`
   remarks that only the summand involving `G[7]` rises to degree `2`, expanding the hypothesis
   multipliers shows that both `(g₂ - 1/2) G[7]` and `-G[8]` have exact syzygy degree `2`
   (`Papers.arxiv_2401_11900.example2Spec_tdeg_G7_and_G8_degree_two`). Moreover, their degree-`2`
   terms cancel upon summation, so the minimum direct complexity of the specialized system remains
   `1` (`example2Spec_directComplexity_eq_one`), illustrating `directComplexity_aeval_le` (minimum
   complexity never increases under specialization, even when a particular `tdeg` Gröbner basis
   produces higher-degree intermediate terms).
3. **Direct vs. refutation complexity on the specialized Figure 1 altitude system (`main.tex:122-130, 302`, `arXiv:2401.11900`)**:
   Specializing `A = (0, 0), B = (0, 1)` in the 8-generator Figure 1 altitude ideal preserves the
   minimum direct ideal-membership complexity `1` (`example3Fig1Spec_directComplexity_eq_one`),
   while the reductio-ad-absurdum (Rabinowitsch) refutation complexity—expressing `1` in
   `⟨H₁, …, H₈, T · t - 1⟩`, as displayed by `ShowProof` in Figure 2 (`main.tex:123`)—is proved
   to be **exact** difficulty `2` (`example3Fig1Spec_refutationComplexity_eq_two`).
