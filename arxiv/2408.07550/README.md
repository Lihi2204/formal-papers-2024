# Formalization of `arXiv:2408.07550v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Exact values of generic subrank*  
**Authors**: Paweł Pielasa, Matouš Šafránek, and Anatoli Shatsila  
**Source**: `Generic_subrank.tex`  
**Umbrella module**: `Papers.arxiv_2408_07550` (`Papers/arxiv_2408_07550.lean`)  
**Axiom footprint**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — `0` `sorry`, `0` custom axioms, `0` megatheorems.

---

## Formalization Notes

None.

*Editorial note (non-formalization note generalization)*: In `Generic_subrank.tex`, Section 3, `Theorem \ref{dmz-gen}` (line 557), the stated hypothesis writes $n_i - r \le r^2$ (a copy-paste from the $k = 3$ case `Theorem \ref{thmgen}`), whereas the higher-order proof and `HighOrderMainCor` use $n_i - r \le r^{k-1}$. In `Papers/arxiv_2408_07550/GenericSubrank.lean`, `Arxiv240807550.genericSubrank_ge_iff_exists_sliceInsert_eq_top` and `Arxiv240807550.genericSubrank_ge_iff_exists_sliceInsert_eq_top_of_charZero` are proved with the sharper, intended hypothesis `∀ t, n t - r ≤ r ^ (k - 1)`, which strictly generalizes `n_i - r ≤ r^2` for all $k \ge 3$ and $r \ge 1$ (and matches it identically at $k = 3$). No theorem is false and no repair hypothesis was added.

## Source & Attribution

- **Title**: *Exact values of generic subrank*
- **Author(s)**: Paweł Pielasa, Matouš Šafránek, and Anatoli Shatsila
- **Source**: [https://arxiv.org/abs/2408.07550](https://arxiv.org/abs/2408.07550) (latest arXiv record: [`arXiv:2408.07550v1`](https://arxiv.org/abs/2408.07550v1), 2024-08-14)
- **Copyright**: Copyright © 2024 Pawe{\l} Pielasa, Matou\v{s} \v{S}afr\'anek, Anatoli Shatsila (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2408_07550.lean` and `Papers/arxiv_2408_07550/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Architecture Overview

### Layer 3 (`PaperLib`) Domain-Agnostic Foundations

Reusable mathematical theory imported by this formalization:

- `PaperLib.LinearAlgebra.PiTensorProduct.Basic` & `PaperLib.LinearAlgebra.PiTensorProduct.Subrank` (`PaperLib/LinearAlgebra/PiTensorProduct`): coordinate tensors `(∀ t, Fin (n t)) → K`, tensor rank / subrank (`PiTensorProduct.subrank`, `PiTensorProduct.coordSubrankLocus`), Zariski-generic subrank (`PiTensorProduct.genericSubrank`), `PiTensorProduct.le_genericSubrank_iff`, and `PiTensorProduct.genericSubrank_le_dim`.
- `PaperLib.AlgebraicGeometry.Variety.AffineZariski` & `PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim` (`PaperLib/AlgebraicGeometry/Variety`): affine Zariski topology (`AlgebraicGeometry.affineZariskiTopology`), Zariski closure (`MvPolynomial.zariskiClosure`), topological Krull dimension (`topologicalKrullDim`) upper bounds via finite polynomial covers and lower bounds via full-rank Jacobian submatrices (`AlgebraicGeometry.le_topologicalKrullDim_image_poly_of_det_submatrix_ne_zero`).

### Layer 4 (`Papers/arxiv_2408_07550/`) Paper Modules

| Module | Lines | Scope |
|---|---:|---|
| `UniqueMonomial.lean` | 771 | §2.1 Symbolic `Option`-valued matrices (`NoRepeatInRowCol`), greedy crossing-out (`crossOutStep`, `HasUniqueRowMonomial`), unit-coefficient minor and Zariski-open full row rank theorems, and the `4 × 4` worked example (`Example \ref{cross-out}`) |
| `OrbitsAndBlocks.lean` | 1,125 | §2.2, §3 Good tuples (`IsGoodTuple`, `GoodTuple`), `ZMod r` orbit counting (`Orbit`), `t`-blocks and intersection bounds (`IsTBlock`), maximal uncrossed blocks (`maximalUncrossedBlock`), symbolic projection matrix (`ProjCol`, `ProjVar`, `projEntry`), and greedy crossing-out (`Theorem \ref{supertheorem}`, `Theorem \ref{supermegatheorem}`) |
| `ProjectionMatrix.lean` | 1,121 | §2.1–2.3, §3 Slice-insertion subspaces (`sliceInsert`), complement space `subrankComplementSpace`, transfer equivalence (`iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff`), generic full row rank (`supermegatheorem_projMatrix`, `supertheorem_projMatrix`), column-padding full column rank (`exists_projMatrix_rank_eq_card_col`), and the worked `24 × 24` example (`Example \ref{matrix4}`) |
| `UpperBoundCharts.lean` | 1,103 | §1.1, §3, §4 Finite polynomial quotient-chart cover (`ChartSlotTag`, `ChartTag`, `chartPoly`, `chartEval`, `chartOpen`, `coordSubrankLocus_subset_iUnion_chartEval`), upper bounds on Zariski dimensions and generic subrank (`genericSubrank_le_of_gt`, `genericSubrank_le_bound`), and standard-chart Jacobian formulas (`stdChartBase`, `pderiv_chartPoly_stdBase_*`) |
| `GenericSubrank.lean` | 1,361 | §1.1, §2.3, §3, §4 Block lower-triangular Jacobian reduction (`jacobiMatrixAt_chartPoly_stdBase_blockMinor`), DMZ lower bound & equivalences (`Theorem \ref{thmgen}`, `Theorem \ref{dmz-gen}`), exact generic subrank formulas (`HighOrderMainCor`, `Theorem \ref{maincor}`, `Corollary \ref{simplemaincor}`), exact Zariski dimension (`Theorem \ref{dimension}`), and witnesses on `ℚ` |

---

## Source-to-Lean Correspondence

| Paper Item | Lean Declarations | Module |
|---|---|---|
| `Theorem \ref{maincor}` (Exact 3-tensor generic subrank) | `Arxiv240807550.genericSubrank_finThree_eq_min_sqrt`, `Arxiv240807550.genericSubrank_finThree_eq_min_floor_sqrt` | `GenericSubrank.lean` |
| `Corollary \ref{simplemaincor}` (Symmetric 3-tensor formula) | `Arxiv240807550.genericSubrank_finThree_const_eq_sqrt`, `Arxiv240807550.genericSubrank_finThree_const_eq_floor_sqrt` | `GenericSubrank.lean` |
| `HighOrderMainCor` (Arbitrary order `k ≥ 3` generic subrank) | `Arxiv240807550.genericSubrank_eq_min_floor_rpow`, `Arxiv240807550.genericSubrank_eq_min_floor_rpow_of_le`, `Arxiv240807550.genericSubrank_const_eq_floor_rpow`, `Arxiv240807550.genericSubrank_const_eq_floor_rpow_of_pos`, `Arxiv240807550.genericSubrank_eq_sSup` | `GenericSubrank.lean` |
| `Theorem \ref{dimension}` (Exact Zariski dimension of subrank locus) | `Arxiv240807550.topologicalKrullDim_coordSubrankLocus_eq`, `Arxiv240807550.topologicalKrullDim_zariskiClosure_coordSubrankLocus_eq`, `Arxiv240807550.topologicalKrullDim_coordSubrankLocus_eq_of_charZero`, `Arxiv240807550.coordSubrankLocus_subset_iUnion_chartEval`, `Arxiv240807550.topologicalKrullDim_zariskiClosure_coordSubrankLocus_le_of_le` | `GenericSubrank.lean`, `UpperBoundCharts.lean` |
| `Theorem \ref{thmgen}` (3-tensor DMZ criterion) | `Arxiv240807550.genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top`, `Arxiv240807550.genericSubrank_finThree_ge_iff_exists_sliceInsert_eq_top_of_charZero` | `GenericSubrank.lean` |
| `Theorem \ref{dmz-gen}` (Higher-order DMZ criterion) | `Arxiv240807550.genericSubrank_ge_iff_exists_sliceInsert_eq_top`, `Arxiv240807550.genericSubrank_ge_iff_exists_sliceInsert_eq_top_of_charZero` | `GenericSubrank.lean` |
| `Remark \ref{equivalence-remark}` | `Arxiv240807550.genericSubrank_le_sqrt_of_charZero` | `GenericSubrank.lean` |
| `Lemma \ref{transfer}`, `Lemma \ref{transfergen}` | `Arxiv240807550.finrank_iSup_sliceInsert_sup_subrankComplementSpace`, `Arxiv240807550.iSup_sliceInsert_sup_subrankComplementSpace_eq_top_iff`, `Arxiv240807550.sliceInsert_finThree_sup_subrankComplementSpace_eq_top_iff` | `ProjectionMatrix.lean` |
| `Example \ref{matrix4}`, `Example \ref{crossed_out_matrix}` | `Arxiv240807550.occCount_projSymbolicMatrix_exampleFour`, `Arxiv240807550.hasUniqueRowMonomial_crossedOutExample`, `Arxiv240807550.rank_projMatrix_exampleFour`, `Arxiv240807550.genericSubrank_finThree_six_rat` | `ProjectionMatrix.lean`, `GenericSubrank.lean` |
| `Example \ref{cross-out}` | `Arxiv240807550.crossOutExampleMatrix`, `Arxiv240807550.hasUniqueRowMonomial_crossOutExampleMatrix`, `Arxiv240807550.rank_evalMatrix_crossOutExampleMatrix` | `UniqueMonomial.lean` |
| `Definition \ref{unique}`, `Lemma \ref{unique-enough}` | `Arxiv240807550.NoRepeatInRowCol`, `Arxiv240807550.HasUniqueRowMonomial`, `Arxiv240807550.exists_submatrix_det_coeff_eq_one_of_hasUniqueRowMonomial`, `Arxiv240807550.rank_evalMatrix_eq_of_hasUniqueRowMonomial` | `UniqueMonomial.lean` |
| `Example \ref{blocks-example}`, `Lemma \ref{intersection}`, `Lemma \ref{intgen}` | `Arxiv240807550.exampleBlock`, `Arxiv240807550.isTBlock_exampleBlock`, `Arxiv240807550.Orbit`, `Arxiv240807550.IsTBlock`, `Arxiv240807550.card_inter_le_one_of_isTBlock`, `Arxiv240807550.card_inter_le_one_of_isTBlock_finThree` | `OrbitsAndBlocks.lean` |
| `Definition \ref{defblock}`, `Lemma \ref{all-in-block}`, `Theorem \ref{block}`, `Theorem \ref{bigblock}` | `Arxiv240807550.maximalUncrossedBlock`, `Arxiv240807550.occRows_subset_blockRows`, `Arxiv240807550.occCols_subset_blockCols`, `Arxiv240807550.exists_crossOut_block` | `OrbitsAndBlocks.lean` |
| `Theorem \ref{supertheorem}`, `Theorem \ref{supermegatheorem}` | `Arxiv240807550.exists_crossOut_all_rows_of_bound`, `Arxiv240807550.exists_crossOut_all_rows_finThree`, `Arxiv240807550.supermegatheorem_projMatrix`, `Arxiv240807550.supermegatheorem_subrankComplement`, `Arxiv240807550.supertheorem_projMatrix`, `Arxiv240807550.supertheorem_subrankComplement` | `OrbitsAndBlocks.lean`, `ProjectionMatrix.lean` |

---

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2408_07550'
```
