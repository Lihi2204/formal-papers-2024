# Cokernels of Random Matrix Products and Flag Cohen--Lenstra Heuristic (`arXiv:2403.09909v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yifeng Huang, *Cokernels of random matrix products and flag Cohen--Lenstra heuristic* (`arXiv:2403.09909v1`, DOI `10.1515/forum-2024-0129`, *Forum Mathematicum*).

## Verification Scope

Every compiled definition, lemma, proposition, theorem, corollary, and proof-bearing remark in `flag-cohen-lenstra-arxiv.tex` (`arXiv:2403.09909v1`) is formalized in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero external `megatheorem` dependencies. All paper declarations reside in `namespace Papers.arxiv_2403_09909`.

The open research question at the end of Section 1.4 ("Are there arithmetic settings that naturally produce a flag of finite abelian groups? ...") and the conjectures mentioned in prose (universality analogues in Sections 1.3 and 1.4) are not theorems of the paper.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2403_09909.lean` | Umbrella re-exporting all ten paper modules. |
| `Papers/arxiv_2403_09909/Defs.lean` | Surjective flags (`SurjFlag`), flag equivalences and automorphisms (`SurjFlagEquiv`, `SurjFlagAut`), injective flags (`InjFlag`), the dictionary of flags (`quotFlag`, `kerFlag`, `quotFlagKerFlagEquiv`, `kerFlag_eq_iff_exists_smul`), flag isomorphism classes (`FlagClass`), $\mathbb{F}_p$-rank (`padicRank`), and matrix-chain image and cokernel flags (`MatrixChain`, `imFlag`, `cokerFlag`). |
| `Papers/arxiv_2403_09909/QuotientCount.lean` | Finite $\mathbb{Z}_p$-module $p$-group structure, step exponents $n_j(\mathbf{G})$, Nakayama surjection count (`natCard_surj_padicInt`), Lemma 3.1 (`natCard_injFlag_quotFlag_equiv`, `natCard_injFlag_toFlagClass_eq`), and finiteness and countability of bounded flag classes. |
| `Papers/arxiv_2403_09909/MainTheorems.lean` | Lemma 4.1 (`prob_surjective_comp_free_padicInt`), Lemma 4.2 (`prob_imFlag_nonsquare_eq`), Lemma 3.2 (`prob_imFlag_sq_eq`), almost-sure finiteness (`ae_finite_cokerFlag_nonsquare`), Theorem 1.2 (`prob_cokerFlag_nonsquare_eq`, `tendsto_prob_cokerFlag_nonsquare`), and Theorem 1.1 (`prob_cokerFlag_sq_eq`, `prob_cokerFlag_sq_eq_zero_of_infinite_or_lt_rank`, `tendsto_prob_cokerFlag_sq`) in both flag-class and concrete `SurjFlagEquiv` forms. |
| `Papers/arxiv_2403_09909/FlagMeasures.lean` | Definition 1.3 (`flagWeightFinite`, `flagWeightInf`, `flagMeasureFinite`, `flagMeasureInf`), Corollary 1.4 (`hasSum_flagWeightFinite_one`, `isProbabilityMeasure_flagMeasureFinite`, `hasSum_flagWeightInf_one`, `isProbabilityMeasure_flagMeasureInf`), and Equation (1.8) (`flagCohenLenstraSeriesPadic`, `flagCohenLenstraSeriesPadic_eq_tsum`, `flagCohenLenstraSeriesPadic_eq_tprod`). |
| `Papers/arxiv_2403_09909/RemarkCorollaries.lean` | Explanatory remarks and corollaries in Sections 1.3–1.4: rank upper bound $r(G_k) \le n$ (`padicRank_cokerFlag_le`, `padicRank_cokerFlag_sq_le`), determinant-zero characterization and null-set bound for infinite top cokernels (`infinite_cokerFlag_sq_imp_exists_det_eq_zero`, `addHaarProb_exists_det_eq_zero`), subproduct cokernel isomorphism $\mathrm{cok}(M_{i+1}\cdots M_j) \simeq \ker(G_j \twoheadrightarrow G_i)$ (`subprodLin`, `cokerSubprodEquivKerCompMap`, `ae_nonempty_cokerSubprodEquivKerCompMap`), explicit equivalence between Corollary 1.4 and Equation (1.8) (`hasSum_flagWeightInf_one_iff_series_eval`), concrete `SurjFlagEquiv` limit form of Theorem 1.2 (`tendsto_prob_cokerFlag_nonsquare_equiv`), and non-vacuity witness (`exists_surjFlag_two_witness`). |
| `Papers/arxiv_2403_09909/DiagramPGroup.lean` | Principal specializations of finite and stable Hall--Littlewood functions (`hallLittlewoodQ_eval_geom`, `principalPsumSpec_eq_tendsto_eval_geom`, `principalPsumSpec_stableHallLittlewoodQ`) and finite abelian $p$-group automorphism order (`pGroupOfDiagram`, `natCard_addEquiv_pGroupOfDiagram`). |
| `Papers/arxiv_2403_09909/HallLittlewoodBridge.lean` | Elementary-abelian quotient count (`elemQuotCount_eq_hlPieriCoeff`), Hall--Littlewood structure constants (`hlStructConst`), and skew Hall--Littlewood principal specializations (`skewHallLittlewoodQ_principalPsumSpec`, `skewHallLittlewoodPEval_eq_quotSubgroupCount`). |
| `Papers/arxiv_2403_09909/JointDistribution.lean` | Flag type predicate (`FlagClass.HasType`), orbit-stabilizer chain count (`sum_inv_autCard_hasType`), Proposition 5.1 (`jointTypeProbFinite_eq_hl`, `jointTypeProbFinite_one_eq_hl`, `jointTypeProbInf_eq_hl`), Equation (5.2) (`jointTypeProbFinite_eq_ratio_mul_one`), and concrete $p = 2, k = 2, n = 2$ non-vacuity witnesses (`sum_inv_autCard_hasType_two_witness`, `jointTypeProbFinite_two_witness`, `exists_jointTypeProbFinite_two_witness`). |
| `Papers/arxiv_2403_09909/ParabolicModel.lean` | Section 5.1 finite-dimensional $\mathbb{F}_q[\![T]\!]$-modules and nilpotent endomorphisms (`IsFiniteDimF`, `isNilpotent_smulX_of_isFiniteDimF`, `modulePowerSeriesOfNilpotent`), parabolic block-lower-triangular matrices (`ParabolicMat`, `ParabolicGL`, `ParabolicNilp`), and flag parametrization (`flagOfParabolicNilp`, `exists_smul_eq_iff_toFlagClass_eq`, `stabilizerParabolicEquivAut`, `exists_parabolicNilp_of_surjFlag`). |
| `Papers/arxiv_2403_09909/FunctionField.lean` | Section 5.1 flag Cohen--Lenstra series (`flagCohenLenstraSeriesPowerSeries`, `flagCohenLenstraSeriesPowerSeries_eq_tsum`), orbit-stabilizer correspondence (`orbitQuotientEquivFlagClass`), Equation (5.4) (`flagCohenLenstraSeriesPowerSeries_coeff`), and Proposition 5.2 (`flagCohenLenstraSeriesPowerSeries_eq_tprod`). |

### Supporting Library Modules (`PaperLib`)

Reusable paper-independent foundations introduced for this formalization:

- `PaperLib.NumberTheory.Padics.HaarMatrix`: normalized probability Haar measures on compact additive topological groups, Haar measures of finite-index $\mathbb{Z}_p$-submodules, Nakayama surjectivity probabilities for random $p$-adic matrices and surjective compositions, and singularity null-set results.
- `PaperLib.LinearAlgebra.Matrix.NilpotentCount`: Fine--Herstein nilpotent matrix count over finite fields, block-triangular and block-lower-triangular invertible/nilpotent counts, and univariate/multivariate Euler $q$-series product identities.

## Main Result Correspondence

| Paper Result (`flag-cohen-lenstra-arxiv.tex`) | Lean Declaration(s) (`Papers.arxiv_2403_09909.*`) |
| :--- | :--- |
| §1.1 Notation | `SurjFlag`, `SurjFlagAut`, `FlagClass`, `cokerFlag` |
| §1.3 Theorem 1.1 | `prob_cokerFlag_sq_eq`, `tendsto_prob_cokerFlag_sq`, `prob_cokerFlag_sq_equiv_eq`, `tendsto_prob_cokerFlag_sq_equiv`, `exists_surjFlag_two_witness` |
| §1.3 Remark after Theorem 1.1 | `prob_cokerFlag_sq_eq_zero_of_infinite_or_lt_rank`, `prob_cokerFlag_sq_equiv_eq_zero_of_infinite_or_lt_rank`, `padicRank_cokerFlag_le`, `padicRank_cokerFlag_sq_le`, `infinite_cokerFlag_sq_imp_exists_det_eq_zero`, `addHaarProb_exists_det_eq_zero` |
| §1.3 Subproduct cokernel remark | `subprodLin`, `chainProdLin_eq_comp_subprodLin`, `imQuotEquivKerCompMap`, `cokerSubprodEquivKerCompMap`, `ae_nonempty_cokerSubprodEquivKerCompMap` |
| §1.4 Theorem 1.2 | `prob_cokerFlag_nonsquare_eq`, `prob_cokerFlag_nonsquare_equiv_eq`, `tendsto_prob_cokerFlag_nonsquare`, `tendsto_prob_cokerFlag_nonsquare_equiv`, `hasSum_prob_cokerFlag_nonsquare_one`, `exists_surjFlag_two_witness` |
| §1.4 Remark after Theorem 1.2 | `addHaarProb_infinite_cokerFlag_nonsquare`, `ae_finite_cokerFlag_nonsquare` |
| §1.4 Definition 1.3 | `flagWeightFinite`, `flagWeightInf`, `flagMeasureFinite`, `flagMeasureInf` |
| §1.4 & §5 Corollary 1.4 | `hasSum_flagWeightFinite_one`, `isProbabilityMeasure_flagMeasureFinite`, `hasSum_flagWeightInf_one`, `isProbabilityMeasure_flagMeasureInf` |
| §1.4 Equation (1.8) | `flagCohenLenstraSeriesPadic`, `flagCohenLenstraSeriesPadic_eq_tsum`, `flagCohenLenstraSeriesPadic_eq_tprod`, `hasSum_flagWeightInf_one_iff_series_eval` |
| §2.1 Dictionary of flags | `InjFlag`, `SurjFlag.Surj`, `quotFlag`, `kerFlag`, `quotFlagKerFlagEquiv`, `kerFlag_quotFlag`, `imFlag`, `cokerFlag_eq_quotFlag_imFlag` |
| §3 Lemma 3.1 | `natCard_surj_padicInt`, `orbitEquivInjFlag`, `natCard_injFlag_quotFlag_equiv`, `natCard_injFlag_toFlagClass_eq` |
| §3 Lemma 3.2 | `prob_imFlag_sq_eq` |
| §4 Lemma 4.1 | `prob_surjective_comp_free_padicInt`, `prob_surjective_comp_free_padicInt_of_le` |
| §4 Lemma 4.2 | `addHaarProb_imFlag_nonsquare_eq`, `prob_imFlag_nonsquare_eq` |
| §5 Proposition 5.1 & Eq. (5.2) | `hlJointProbFinite`, `hlJointProbInf`, `jointTypeProbFinite_eq_hl`, `jointTypeProbFinite_one_eq_hl`, `jointTypeProbFinite_eq_ratio_mul_one`, `jointTypeProbInf_eq_hl`, `exists_jointTypeProbFinite_two_witness` |
| §5.1 Eq. (5.3)–(5.4) | `flagCohenLenstraSeriesPowerSeries`, `flagCohenLenstraSeriesPowerSeries_eq_tsum`, `flagCohenLenstraSeriesPowerSeries_coeff` |
| §5.1 Proposition 5.2 | `flagCohenLenstraSeriesPowerSeries_eq_prod_subst`, `flagCohenLenstraSeriesPowerSeries_eq_tprod` |

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Cokernels of random matrix products and flag Cohen--Lenstra heuristic*
- **Author(s)**: Yifeng Huang
- **Copyright**: Copyright © 2024 Yifeng Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09909 (`arXiv:2403.09909v1`); DOI: https://doi.org/10.1515/forum-2024-0129; Forum Mathematicum (Rank #195)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
