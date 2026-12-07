# Partitions of the Hypercube $\mathbf{Z}_q^n$ into Large Subcubes (`arXiv:2411.04479`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Yuriy Tarannikov's preprint *On the number of partitions of the
hypercube ${\bf Z}_q^n$ into large subcubes* (`arXiv:2411.04479`), proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the number of partitions of the hypercube ${\bf Z}_q^n$ into large subcubes*
- **Author(s)**: Yuriy Tarannikov
- **Copyright**: Copyright © 2024 Yuriy Tarannikov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.04479 (`arXiv:2411.04479v2`); DOI:
  https://doi.org/10.33048/semi.2024.21.096; Siberian Electronic Mathematical Reports,
  Volume 21 (2024), N 2, pp. 1503-1521
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All theorems, lemmas, properties, observations, remarks, and corollaries in
  `main.tex` (`arXiv:2411.04479`), including the `[Tar22]`
  Theorems 1–3 proved directly alongside Footnote 2 Theorems 4–5, the main Theorems 6–7, the
  Section 7 corollary on subcubes of dimension at least $n - m$, fractal invariance under
  arbitrary bangs, and worked matrix examples (Figures 1, 3, 4, 5, 6).

## Section-to-Module Mapping

| Source Section | Contents | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| §1, §2, §7 | Star patterns, subcubes, counting functions, star matrices, Lemmas 1–3 | [`StarMatrix.lean`](Papers/arxiv_2411_04479/StarMatrix.lean) | `StarPattern`, `IsSubcubePartition`, `IsAPrimitivePartition`, `cCoord`, `cCoordStar`, `cCoordLe`, `cCoordLeStar`, `nCoord`, `StarMatrix`, `exists_ne_some_of_ne_row`, `card_col_eq_some_const`, `card_add_perm_const` |
| §4 (part 1) | Fractal matrices $M_{q,m}$, permutations, Remarks 1–2, Properties 1–4, Observation 1 | [`Fractal.lean`](Papers/arxiv_2411_04479/Fractal.lean) | `geomSum`, `fractalMatrix`, `IsFractalMatrix`, `fractalMatrix_isEquidimPartitionMatrix`, `fractalMatrix_isAPrimitiveMatrix`, `number_of_different_partitions_for_fractal` |
| §1, §3 | `[Tar22]` Theorems 1–3, $N_q^{\mathrm{coord}}(m)$ bounds, recursive distinct-cut lower bound | [`IntroductionBounds.lean`](Papers/arxiv_2411_04479/IntroductionBounds.lean) | `exists_nCoord_bound`, `nCoord_le_mul_pow_sub_one`, `eq_coord_formula_modified`, `cCoord_isEquivalent`, `descFactorial_geomSum_le_cCoord`, `geomSum_le_nCoord`, `cCoord_asymp_lower_bound` |
| §4 (part 2) | Transfractals, leading columns, Observations 2–3, Lemma 4, Corollary 1 | [`Transfractal.lean`](Papers/arxiv_2411_04479/Transfractal.lean) | `IsTransfractal`, `IsLeadingCol`, `existsUnique_isLeadingCol`, `rows_of_transfractal`, `disjoint_or_inserted_and_eq_of_transfractal` |
| §5 | 5-step bang operation, preservation invariants, column count formula | [`BangOperation.lean`](Papers/arxiv_2411_04479/BangOperation.lean) | `bangMatrix`, `bangKeepCard`, `bangMatrix_isEquidimPartitionMatrix`, `bangMatrix_isAPrimitiveMatrix`, `bangMatrix_colCount_formula` |
| §6, §7 | Non-expandable matrices, Lemma 5, Corollary 2, Observation 4, Theorems 6–7 | [`MainTheorems.lean`](Papers/arxiv_2411_04479/MainTheorems.lean) | `IsNonExpandable`, `nonExpandable_col_leadingCol`, `nonExpandable_isFractal`, `isFractal_isNonExpandable`, `tight_values`, `th_asymp` |
| §7 | Corollary 3 for subcubes of dimension at least $n - m$ | [`CorollaryAtLeast.lean`](Papers/arxiv_2411_04479/CorollaryAtLeast.lean) | `cCoordLe_isEquivalent` |
| Abstract, §1 fn. 2, §2–5, §8 | Fractal bang invariance, Theorems 4–5, $N_q^{\mathrm{coord}}(2)$, `cutPartition` link, Figs. 1, 4–6 | [`Specializations.lean`](Papers/arxiv_2411_04479/Specializations.lean) | `bangMatrix_isFractal`, `nCoord_two_eq`, `some_tight_values`, `some_asymptotics`, `rowSet_insertStarCols_fractalMatrix_eq_cutPartition`, `rivestMatrix`, `fig4Matrix`, `fig5Matrix`, `fig6Matrix` |
| Root umbrella | Re-exports all modules | [`../arxiv-2411.04479.lean`](Papers/arxiv_2411_04479/) | `Papers.arxiv_2411_04479` |
