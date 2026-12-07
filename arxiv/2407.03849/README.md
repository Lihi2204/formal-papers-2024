# A Sequential Multilinear Nyström Algorithm for Streaming Low-Rank Approximation of Tensors in Tucker Format (`arXiv:2407.03849v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, algorithms,
identities, and deterministic accuracy analysis of:

- **Authors**: Alberto Bucci, Behnam Hashemi
- **Title**: *A sequential multilinear Nyström algorithm for streaming low-rank approximation of tensors in Tucker format*
- **Preprint**: `arXiv:2407.03849v2` (2024), https://arxiv.org/abs/2407.03849

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A sequential multilinear Nystr\"om algorithm for streaming low-rank approximation of tensors in Tucker format*
- **Author(s)**: Alberto Bucci, Behnam Hashemi
- **Copyright**: Copyright © 2024 Alberto Bucci, Behnam Hashemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03849 (`arXiv:2407.03849v2`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, equation, algorithm specification, and theorem in the revised `v2`
manuscript (`accepted_paper.tex`) is formalized inside `namespace Papers.arxiv_2407_03849` on
canonical `Mathlib` and `PaperLib` tensor and matrix carriers (`Matrix.TuckerDecomp`,
`Matrix.multilinearContract`, `Matrix.modeProd`, `Matrix.seqModeProd`, `Matrix.modeEndo`,
`Matrix.modeUnfold`, `Matrix.modeKronOp`, `Matrix.frobeniusNorm`, `Matrix.IsOrthonormalCols`,
`Matrix.pinv`, `Matrix.spectralNorm`).

All theorems in this formalization are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorems. In Section 6
(*Numerical experiments*), the empirical timing, relative-accuracy, and PSNR comparisons
(Figure 1 `\label{fig: artificial experiment 2}` for order-4 synthetic tensors and Figure 2
`\label{fig:video}` for video compression) are numerical benchmarks rather than mathematical
theorems; the algebraic streaming partial Tucker3 identities of Subsection 6.1 (outer-product
frame decomposition, core-sketch factorization and summation, mode-4 frame sketch localization,
partial Tucker3 recovery, and the Algorithm 1 skip-mode specialization with ordering
`(1, 2, 4, 3)`) are formalized in `Tucker3.lean`.

## Module Map

| Module | Paper Section(s) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_03849/Defs.lean` | Sections 1–4 | All-but-mode-$k$ contraction `modeProdCompl` ($\mathcal{A} \times_{-k} Y = \mathcal{A}_k Y$), all-mode matricization–Kronecker identity (`modeUnfold_multilinearContract_eq`), Matrix Generalized Nyström QR factorization equivalence (`gnQRApprox_eq_pinv`), non-sequential Multilinear Nyström (`mlnModeProj`, `mlnApprox`, `mlnApprox_eq_multilinearContract_proj`), prefix Kronecker embedding `prefixKronEmbed` ($I \otimes Y_{\otimes_{< k}}$), prefix-sketch unfolding identity (`modeUnfold_prefixSketchedTensor_eq`), Equation (1) (`smlnModeProj`, `smlnModeProj_mul_self`), Equation (2) (`smlnApprox`, `smlnApprox_eq_core_contract`, `smlnApprox_eq_smlnCoreTucker_eval`), and `SMLNSketchOutput`. |
| `Papers/arxiv_2407_03849/Streaming.lean` | Sections 3–4 | Algorithm 1 (`\label{alg:sequential MLN}`: `smlnAlg1Tucker`, `smlnApproxPermuted`, `smlnAlg1TuckerPermuted`, `smlnAlg1TuckerPermuted_eval_eq`, and general skip-mode partial Tucker `smlnAlg1PartialTuckerPermuted`, `smlnAlg1PartialTuckerPermuted_eval_eq`, `smlnAlg1PartialTuckerPermuted_j_eq_d`), Algorithm 2 (`SMLN_Sketch`, `\label{alg:SMLN_Sketch}`: `smlnSketchStep`, `smlnSketchStep_eq_prefixSketchedTensor`, `modeProdCompl_smlnSketchStep_eq_smlnOmega`, `smlnSketch`), streaming linear-combination preservation (`smlnSketch_sum_smul`), Algorithm 3 (`SMLN_Recovery`, `\label{alg:SMLN_Recovery}`: `smlnRecovery`, `exists_qr_of_smlnPsi_inj`), and streaming recovery equivalence (`smlnRecovery_eval_eq_smlnApprox`, `streaming_smln_eval_eq_smlnApprox`). |
| `Papers/arxiv_2407_03849/Tucker3.lean` | Subsection 6.1 | Order-4 video stream outer-product decomposition (`frameOuterProd`, `timeFrameSlice`, `eq_sum_frameOuterProd_single`), partial Tucker3 mode-3-uncompressed sketch and factor families (`tucker3SketchFamily`, `tucker3YFamily`, `tucker3QFamily`, `tucker3FactorFamily`, `tucker3ProjFamily`, `tucker3StreamFactorFamily`), core-sketch outer-product factorization and summation (`tucker3_coreSketch_frameOuterProd`, `tucker3_coreSketch_sum_eq`), mode-4 frame sketch localization (`tucker3_omega4_frameOuterProd_eq_zero_of_ne`), partial Tucker3 recovery (`tucker3_partialRecovery_eval_eq`, `tucker3_streaming_partialRecovery_eval_eq`), and Algorithm 1 skip-mode bridge for ordering `(1, 2, 4, 3)` (`tucker3Perm`, `tucker3_alg1_partial_eq`). |
| `Papers/arxiv_2407_03849/ErrorDecomp.lean` | Section 5 | Multi-mode Kronecker spectral norm submultiplicativity (`spectralNorm_modeKronOp_le`), QR column-space reduction of `smlnFactor` and `smlnModeProj` (`smlnFactor_and_proj_eq_of_qr`), Equation (4) telescoping and matricization decomposition (`\label{eq: sum_and_substract}`: `smln_error_le_sum_and_substract`), and the matricized addend bound (`\label{eq: matricized_addend}`: `matricized_addend_bound`, `matricized_addend_qr_eq`). |
| `Papers/arxiv_2407_03849/ErrorBound.lean` | Section 5 | Orthogonal complement annihilation and projection identity (`oblique_compl_proj_eq`, `frobenius_norm_sub_obliqueProj_le`), **Theorem 1** (`\label{thm: deterministic_theorem}`: `thm_deterministic_error_bound`, `thm_deterministic_error_bound_alg1`, `thm_deterministic_error_bound_canonical`, `thm_deterministic_error_bound_alg1_canonical`, `thm_deterministic_error_bound_permuted`, `thm_deterministic_error_bound_alg1_permuted`, `thm_deterministic_error_bound_alg1_partial`), and joint non-vacuity (`exists_joint_nonvacuous_smln_theorem1`). |
| `Papers/arxiv_2407_03849.lean` | All | Top-level entry module re-exporting `Defs`, `Streaming`, `Tucker3`, `ErrorDecomp`, and `ErrorBound`. |
