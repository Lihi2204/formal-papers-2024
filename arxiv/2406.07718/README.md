# Non-spherical sets versus lines in Euclidean Ramsey theory (`arXiv:2406.07718v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of David Conlon and Jakob Führer's paper *Non-spherical sets versus lines in Euclidean Ramsey theory* (`arXiv:2406.07718v1`, dated 2024-06-11), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2406_07718`.

## Formalization Notes

None. See `## Formalization Notes`. Note that in the informal prose preceding Corollary 1 (`main.tex` line 239), the leading coefficient of $\langle h, z_j \rangle$ in $j$ is written $\sum_{k=1}^r h_k a_k$ rather than $\frac{1}{p} \sum_{k=1}^r h_k a_k$; because $p \ge 1$ is a positive prime, dividing an irrational real number by $p$ preserves irrationality (`irrational_sum_intCast_mul_div_natCast_of_linearIndependent` and `irrational_sum_intCast_mul_div_of_irrational`), so Corollary 1 and Lemma 1 hold verbatim as stated.

## Source & Attribution

- **Title**: *Non-spherical sets versus lines in Euclidean Ramsey theory*
- **Author(s)**: David Conlon, Jakob Führer
- **Copyright**: Copyright © 2024 David Conlon, Jakob Führer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07718 (`arXiv:2406.07718v1`, dated 2024-06-11; compiled source `main.tex`); DOI: https://doi.org/10.4153/S0008439525101082; Canadian Mathematical Society (*Canad. Math. Bull.*)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, corollary, and theorem in `main.tex` (ending at `\end{document}`) is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms, stated directly on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `EuclideanGeometry.Cospherical`, `Set.AreCongruent`, `NumberTheory.Discrepancy.seqExtremeDiscrepancy`, `NumberTheory.Discrepancy.seqPeriodicDiscrepancy`, `CircleMethod.stdExp`).

- **Open-conjecture hypotheses**: Theorem 1 (`exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical`) and all intermediate lemmas and corollaries of the paper are proved without any conjecture hypotheses. In addition, formalizing the conditional remark in the Introduction (`main.tex` line 153), `conlonWuLineRamseyConjecture_of_sphericalSetsRamseyConjecture` proves under standard Lean axioms that the canonical open conjecture `Combinatorics.SphericalSetsRamseyConjecture` implies `Combinatorics.ConlonWuLineRamseyConjecture` (`PaperLib.Combinatorics.Ramsey.EuclideanRamsey`).

### Shared Library Prerequisites (`PaperLib`)

All cited external results are proved under standard Lean axioms in `PaperLib/`:

- `PaperLib.Combinatorics.Ramsey.EuclideanRamsey`: sphere-embeddability equivalence (`EuclideanGeometry.cospherical_iff_exists_sphere_congruent`), copy-invariant weighted squared-norm obstruction of Erdős–Graham–Montgomery–Rothschild–Spencer–Straus (`EuclideanGeometry.exists_zeroSum_sq_norm_areCongruent_of_not_cospherical`), necessity of sphericity (`Combinatorics.IsEuclideanRamsey.cospherical`), Szlam's orthogonal-product lemma (`Combinatorics.IsEuclideanRamsey.exists_euclideanRamseyArrow₂`), unit-step line progressions `Combinatorics.euclideanLineProg` ($\ell_m$) with Conlon–Wu quadratic squared-norm parameterization (`Combinatorics.exists_sq_norm_eq_quadratic_of_areCongruent_lineProg`), and canonical `Prop` formulations of the open characterization conjectures (`Combinatorics.SphericalSetsRamseyConjecture`, `Combinatorics.SubtransitiveRamseyConjecture`, `Combinatorics.ConlonWuLineRamseyConjecture`).
- `PaperLib.NumberTheory.Discrepancy.PeriodicDiscrepancy`: Cochrane's tensor-product Vaaler proof of the multidimensional Erdős–Turán–Koksma inequality (`NumberTheory.Discrepancy.seqExtremeDiscrepancy_fract_le_erdos_turan_koksma`, `NumberTheory.Discrepancy.seqPeriodicDiscrepancy_fract_le_erdos_turan_koksma`) and quantitative box-hitting corollaries (`NumberTheory.Discrepancy.exists_mem_Icc_fract_mem_axisBox_of_seqExtremeDiscrepancy_lt`).
- `PaperLib.NumberTheory.Equidistribution.QuadraticWeyl`: coefficient-uniform van der Corput bounds and $o(m)$ decay for quadratic Weyl exponential sums with irrational leading coefficient (`Real.isLittleO_iSup_norm_sum_stdExp_quadratic`).

### Paper Modules (`Papers/arxiv_2406_07718/`)

All declarations below reside in `namespace Papers.arxiv_2406_07718`:

| Module | Source section & labels | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2406_07718.lean`](Papers/arxiv_2406_07718/) | Top-level export module | Re-exports `Construction`, `LineDiscrepancy`, and `MainTheorem` |
| [`Construction.lean`](Papers/arxiv_2406_07718/Construction.lean) | Sections 2.1–2.2 | `fract_div_natCast_lt_inv_iff_floor_emod_eq_zero`, `conlonFuhrerColoring`, `exists_pos_mul_notMem_span_rat`, `irrational_sum_intCast_mul_of_linearIndependent`, `not_forall_floor_emod_eq_zero_of_weighted_sq_eq`, `not_exists_areCongruent_conlonFuhrerColoring_eq_zero`, `exists_conlonFuhrer_construction_of_not_cospherical` |
| [`LineDiscrepancy.lean`](Papers/arxiv_2406_07718/LineDiscrepancy.lean) | Section 2.3 | `quadNormSeq`, `lineTorusSeq`, `seqExtremeDiscrepancy_fract_lineTorusSeq_le_etk`, `seqPeriodicDiscrepancy_fract_lineTorusSeq_le_etk`, `isLittleO_iSup_norm_sum_stdExp_quadratic_eval`, `isLittleO_iSup_norm_sum_stdExp_lineTorusSeq`, `exists_forall_seqExtremeDiscrepancy_lineTorusSeq_lt` |
| [`MainTheorem.lean`](Papers/arxiv_2406_07718/MainTheorem.lean) | Abstract, Section 1, Section 2.3 conclusion | `exists_forall_not_areCongruent_lineProg_conlonFuhrerColoring_eq_one`, `exists_conlonFuhrerColoring_no_red_no_blue_lineProg`, `exists_threshold_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical`, `exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_cospherical`, `exists_forall_not_euclideanRamseyArrow₂_lineProg_of_not_sphereCopy`, `cospherical_of_forall_exists_euclideanRamseyArrow₂_lineProg`, `conlonWuLineRamseyConjecture_of_sphericalSetsRamseyConjecture`, `exists_forall_not_euclideanRamseyArrow₂_lineProg_three`, `exists_forall_not_euclideanRamseyArrow₂_planarNonSphericalFour`, `not_exists_forall_not_euclideanRamseyArrow₂_lineProg_two` |
