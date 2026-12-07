# Formalization of `arXiv:2407.06306v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A Hybrid Algorithm for Computing a Partial Singular Value Decomposition Satisfying a
  Given Threshold*
- **Authors**: James Baglama, Jonathan A. Chávez-Casillas, and Vasilije Perović
- **Copyright**: Copyright © 2024 James Baglama, Jonathan A. Chávez-Casillas, and Vasilije Perović
  (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2407.06306](https://arxiv.org/abs/2407.06306)
  (`arXiv:2407.06306v3`, `BagCP2024_ARXIV_Version_Submission.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of
  any kind; see Section 5 of the
  [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2407_06306/` and
  `Papers/arxiv_2407_06306.lean`, together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint. Mathematical definitions, statements,
  and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Scope

- **Scope**: The source preprint is primarily a numerical-software paper presenting MATLAB/Octave
  and R implementations (`svt_svds.m`, `svt_irlba.m`, `svt_irlba.R`), parameter tables, and
  empirical benchmarks. This formalization covers all formalizable mathematical statements and
  exact algorithmic invariants in the compiled paper:
  - **Section 1** (Introduction): partial singular value decomposition (Equation (1)),
    singular-value threshold specification, matrix-Pythagoras lemma in the Frobenius norm,
    **Proposition 1**, and **Equation (2)** relating NRMSE and Frobenius energy.
  - **Section 2** (Algorithms): exact algebraic properties of the one-sided explicit
    deflation scheme in **Algorithm 1**, block concatenation of deflated PSVDs,
    hybrid trigger predicates `C1`/`C2`/`C3`, prefix truncation, singular-value and energy exit
    criteria, and exact one-sided GKLB structure restoration by **Algorithm 2** (`blksvdpwr`).
  - **Section 4 error measures** (Example 1): spectral-2-norm combined residual error
    $\mathcal{E}_{tot}^{err}$ and orthogonality error $\mathcal{UV}^{err}$ (together with their
    Frobenius-norm upper bounds).
  - **Out of scope**: MATLAB/R software documentation and parameter tables (Section 3), and
    empirical floating-point timing/accuracy benchmarks on SuiteSparse matrices, matrix completion,
    and image compression (Section 4).

## Section-to-Module Mapping

| Paper section | Source references | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) & Section 4 error norms | Equation (1), Proposition 1, Equation (2), Example 1 | `Papers/arxiv_2407_06306/PartialSVD.lean` | `Papers.arxiv_2407_06306.frobenius_norm_add_sq_of_transpose_mul_eq_zero`, `PartialSVD` (`Matrix.CompactSVD`), `PartialSVD.IsOneSided`, `PartialSVD.totalResidualNorm`, `PartialSVD.orthogonalityErr`, `PartialSVD.rank_eval_eq`, `PartialSVD.frobenius_norm_eval_sq_eq_sum_sq`, `PartialSVD.frobenius_norm_sub_eval_sq_of_isOneSided`, `PartialSVD.nrmse_sq_eq_one_sub_energy`, `PartialSVD.exists_nondegenerate_oneSided_fin_three_four` |
| Section 2 (Algorithm 1 deflation & concatenation) | Algorithm 1, Remark 2 | `Papers/arxiv_2407_06306/Deflation.lean` | `deflateLeft`, `deflateRight`, `deflateMatrix`, `transpose_mul_deflateLeft`, `deflateRight_mul_self`, `deflateLeft_preserves_orthogonal_triplet`, `PartialSVD.append`, `PartialSVD.append_rightResidual_of_deflateLeft`, `PartialSVD.append_leftResidual_of_deflateRight` |
| Section 1 threshold & Section 2 (Algorithm 2 `blksvdpwr` & triggers) | Section 1, Algorithm 1, Algorithm 2 | `Papers/arxiv_2407_06306/BlockPower.lean` | `blkSvdPwr`, `blkSvdPwr_restores_oneSided`, `blkSvdPwr_frobenius_pythagoras`, `blkSvdPwr_restores_nrmse_energy`, `SatisfiesSigmaThreshold`, `existsUnique_satisfiesSigmaThreshold`, `satisfiesSigmaThreshold_of_orderedThinSVD_exit`, `satisfiesSigmaThreshold_of_canonicalThinSVD_exit`, `SatisfiesEnergyThreshold`, `HybridTriggerC1`, `HybridTriggerC2`, `HybridTriggerC3`, `exists_blkSvdPwr_both_branches_witness` |
| Umbrella | — | `Papers/arxiv_2407_06306.lean` | Re-exports `PartialSVD`, `Deflation`, and `BlockPower` |
