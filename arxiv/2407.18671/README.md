# Hierarchical Super-Localized Orthogonal Decomposition Method (`arXiv:2407.18671`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
José C. Garay, Hannah Mohr, Daniel Peterseim, and Christoph Zimmer,
*"Hierarchical Super-Localized Orthogonal Decomposition Method"*,
`arXiv:2407.18671v1` (`https://arxiv.org/abs/2407.18671v1`), compiled from
`HSLODmanuscript.tex`.

## Source & Attribution

- **Title:** Hierarchical Super-Localized Orthogonal Decomposition Method
- **Authors:** José C. Garay, Hannah Mohr, Daniel Peterseim, Christoph Zimmer
- **Source e-print:** `arXiv:2407.18671v1` (`https://arxiv.org/abs/2407.18671v1`)
- **Copyright:** Original paper copyright © 2024 the author(s), licensed under
  Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  `https://creativecommons.org/licenses/by/4.0/`).
- **License & Warranty:** Provided without warranties; see the full legal code at
  `https://creativecommons.org/licenses/by/4.0/legalcode`.
- **Adaptation Notice:** This directory contains an AI-generated Lean 4 adaptation and formal
  proof translation of the mathematical definitions, lemmas, propositions, theorems, and remarks
  in `arXiv:2407.18671`. No endorsement by the original authors is implied.
- **Plot & Numerical Figures:** Section 5 numerical illustrations (`coeffs.pdf`, `sp_*.pdf`,
  `errH1_*.pdf` in `figs/`) depict empirical experiments rather than
  formal mathematical claims and are not formalized.

## Formalization Notes

Every mathematical definition, construction, lemma, theorem, and remark in Sections 1–4 and
Appendices A–B of `arXiv:2407.18671` is formalized on canonical Sobolev (`TauCeti.W1p`,
`TauCeti.W1p0`), quotient trace, Euclidean, and matrix carriers. Note that `HSLODmanuscript.tex`
shares the `[theorem]` counter across `theorem`, `lemma`, and `remark` environments (`Eq.` and
theorem/lemma/remark numbers below match compiled LaTeX output). Four localized discrepancies in
`HSLODmanuscript.tex` (`arXiv:2407.18671`) are minor repairable issues:
each is accompanied by a formal counterexample on genuine Sobolev/matrix
carriers under standard Lean axioms and a sharp verified repair wired through all downstream
theorems.

1. **Entrywise thresholding bound (`HSLODmanuscript.tex:865–881`, `Eq. 4.17` /
   `matrix-difference-2-norm-bound-by-max` & Theorem 4.10, `arXiv:2407.18671`):**
   Defining $N_\epsilon$ as the maximum number of retained nonzeros per row/column of
   $\mathbb{S}_\epsilon$ fails when all entries of $S_k$ have magnitude strictly below $\epsilon$
   ($N_\epsilon = 0$ while $\|S_k\|_2 > 0$). Counterexamples are formalized in
   `Papers.arxiv_2407_18671.erratum_thresholdMatrix_opNorm_bound_false` and
   `Papers.arxiv_2407_18671.erratum_stage4_error_bound_false`, and the sharp repair using the
   maximum discarded nonzero entries per row/column
   $N_\epsilon^{\mathrm{disc}} := \mathrm{maxRowColNNZ}(S_k - \mathbb{S}_\epsilon)$ is proved in
   `Papers.arxiv_2407_18671.l2_opNorm_thresholdMatrix_sub_le`,
   `Papers.arxiv_2407_18671.energyNorm_stage3Op_sub_stage4Op_le`, and
   `Papers.arxiv_2407_18671.overall_compression_error_le`.
2. **Interior-patch Poincaré step (`HSLODmanuscript.tex:279–291`, `Eq. 2.9` in proof of
   Lemma 2.2, `arXiv:2407.18671`):**
   Applying a Dirichlet Poincaré–Friedrichs inequality on an interior patch $\omega \Subset \Omega$
   to $v|_{\omega}$ without boundary conditions on $\partial\omega \setminus \partial\Omega$ fails
   when $v \in H^1_0(\Omega)$ is constant ($= 1$) on $\omega$. This is refuted in
   `Papers.arxiv_2407_18671.erratum_interior_patch_poincare_false`, and the sharp repair uses the
   global $H^1_0(\Omega)$ Poincaré–Friedrichs inequality directly in
   `Papers.arxiv_2407_18671.localization_error_bound_conormalDer` (and downstream in Lemma 3.5,
   Theorem 4.3, and Theorem 4.11).
3. **Multi-level patch overlap multiplicity (`HSLODmanuscript.tex:726–731` & `887–904`,
   `Eq. 4.3`, `Eq. 4.6`, & `Eq. 4.19`, `arXiv:2407.18671`):**
   Across $L + 1$ hierarchy levels with $L \ge 2$, the multi-level overlap multiplicity and
   $L^2$-restriction sum can exceed the single-level element-per-patch bound $N_E$ (for instance, at
   $x = 1/3$ on $(0, 1)$ with $m = 0$). This is refuted in
   `Papers.arxiv_2407_18671.erratum_multilevel_overlap_exceeds_NE`, and the sharp repair uses the
   multi-level overlap factor $M_{\mathrm{ov}} \le N_E L$ ($L \ge 1$) / $N_E (L + 1)$ proved in
   `Papers.arxiv_2407_18671.DyadicMeshHierarchy.hierPatch_overlap_le_mul_levels`,
   `Papers.arxiv_2407_18671.EllipticCoefficient.sum_norm_restrictL2_sq_hierPatch_le`, and
   Theorems 4.3, 4.9, 4.10, and 4.11.
4. **3D Krylov CG sparsity bound (`HSLODmanuscript.tex:818–820`, `Eq. 4.11` / `nnz-bound`,
   `arXiv:2407.18671`):**
   `Eq. 4.11` claims an $O(k m_j^2)$ bound $8(2^d - 1)(2(2k - 1)m_j^2 + m_j)$ on the number of
   nonzero entries of the $k$-step CG iterate on a $d$-dimensional Cartesian grid, whereas a
   radius-$r_0 = 2 m_j$ Chebyshev ball of Krylov path length $k - 1$ grows as
   $(2^d - 1)(4(k - 1)m_j + 1)^d$. On a $5 \times 5 \times 5 \times 7$ ($d = 3$, $m_j = 1$,
   $k = 2$) SPD block $M = I + 10^{-3} B$, the $2$-step CG iterate has at least $874$ nonzeros,
   strictly exceeding the literal bound $392$. This is refuted in
   `Papers.arxiv_2407_18671.erratum_nnz_bound_d3_false`, and the sharp $d$-dimensional bound is
   proved in `Papers.arxiv_2407_18671.card_graphReachable_cartesian_le` and
   `Papers.arxiv_2407_18671.card_support_cgIterate_cartesian_le`.

## Formalization Map

| Paper Reference | Formalized Declarations (`Papers.arxiv_2407_18671.*` / `PaperLib`) | Lean File |
| :--- | :--- | :--- |
| Sharp $H^1_0(\Omega)$ Poincaré–Friedrichs | `Sobolev.norm_value_le_diam_div_pi_mul_norm_gradient`, `Sobolev.norm_w1p0_le_one_add_diam_div_pi_mul_norm_gradient` | `PaperLib/Analysis/Sobolev/SharpPoincare.lean` |
| §1.1 Weak formulation (`Eq. 1.1`–`1.2`), Céa's lemma | `EllipticCoefficient`, `EllipticCoefficient.energyForm`, `EllipticCoefficient.energyNorm`, `EllipticCoefficient.solOp`, `EllipticCoefficient.galerkinSolOp`, `EllipticCoefficient.cea_energyNorm_le` | `Papers/arxiv-2407.18671/Defs.lean` |
| §1.2 Dyadic meshes, $L^2$-projection $\Pi_H$, coarse space $\mathcal{V}_H$ | `CartesianMesh`, `DyadicMeshHierarchy`, `CartesianMesh.l2Proj`, `EllipticCoefficient.coarseSpace`, `EllipticCoefficient.coarseSolOp`, `EllipticCoefficient.coarseSolOp_l2Proj_eq_fineSolOp`, `DyadicMeshHierarchy.coarseSpace_mono` | `Papers/arxiv-2407.18671/MeshHierarchy.lean`, `Papers/arxiv-2407.18671/Localization.lean` |
| §2.1–2.2 Quotient trace space $X_\omega$ & conormal derivative $\gamma_{\bar\psi_g}$ | `TraceSpace`, `traceMap`, `EllipticCoefficient.conormalFunctional`, `EllipticCoefficient.conormalFunctional_apply_traceMap`, `globalOrthMatrix`, `globalOrthMatrix_mulVec_eq_zero_iff` | `Papers/arxiv-2407.18671/PatchTrace.lean`, `Papers/arxiv-2407.18671/Localization.lean` |
| **Lemma 2.2** (`Lemma-Localization-Error-bound-conormalDer`, `Eq. 2.8`) | `EllipticCoefficient.localization_error_bound_conormalDer` | `Papers/arxiv-2407.18671/Localization.lean` |
| §2.3 Local basis indexing & **Remark 2.4** | `localOrthMatrix`, `localOrthMatrix_mulVec_eq_zero_iff`, `EllipticCoefficient.energyForm_localSol_eq_conormal_of_zero_coarse_integral`, `EllipticCoefficient.abs_energyForm_localSol_le_of_zero_coarse_integral` | `Papers/arxiv-2407.18671/Localization.lean` |
| §3.1 LOD saddle-point problem & elimination | `IsLODSaddlePointSol`, `lodSchurMatrix`, `lodSchurMatrix_posDef_iff`, `existsUnique_isLODSaddlePointSol`, `lodStiffness` | `Papers/arxiv-2407.18671/SLODBasis.lean` |
| §3.1 SLOD basis, $\ell^\infty$ least-squares & truncated SVD | `slodUnnorm`, `slodNormalized`, `slodBoundaryResidual`, `slod_stability_linfty_iff`, `exists_slod_stabilizing_tol`, `exists_slod_stabilizing_rank` | `Papers/arxiv-2407.18671/SLODBasis.lean`, `Papers/arxiv-2407.18671/SLODStability.lean` |
| App. A SLOD stiffness condition-number stability | `tendsto_l2CondNumber_slodStiffness_of_linfty` | `Papers/arxiv-2407.18671/SLODStability.lean` |
| **Lemma 3.4** (`Riesz-basis`, Riesz basis stability) | `gramMatrix`, `riesz_basis_inequality`, `energy_riesz_inequality` | `Papers/arxiv-2407.18671/SLODStability.lean` |
| §3.2 HSLOD basis & App. B constrained least-squares | `hslodUnnorm`, `hslodNormalized`, `hslodOrthMatrix`, `hslod_lsqr_unique_of_posDef`, `energyNorm_hslodUnnorm_le` | `Papers/arxiv-2407.18671/HSLODBasis.lean` |
| **Lemma 3.5** (HSLOD localization error) | `hslod_localization_error_le` | `Papers/arxiv-2407.18671/HSLODBasis.lean` |
| **Theorem 3.8** & App. B eigenvalue / QR rescaling | `minEigenvalue_stiffnessMatrix_ge_of_l2Proj_eq_zero`, `minEigenvalue_stiffnessMatrix_ge_poincare`, `l2CondNumber_stiffnessMatrix_le_of_l2Proj_eq_zero`, `l2CondNumber_stiffnessMatrix_le_poincare`, `minEigenvalue_idealBlockMatrix_eq`, `qr_rescaling_invariance_and_swap` | `Papers/arxiv-2407.18671/StiffnessConditioning.lean` |
| §4.1 Stage-1 operator & **Theorem 4.3** (`Eq. 4.3`) | `loadVec`, `reconstruct`, `stage1Op`, `stage1Op_eq_galerkinSolOp`, `stage1Op_error_le`, `hslod_stage1Op_error_le` | `Papers/arxiv-2407.18671/CompressionStages.lean`, `Papers/arxiv-2407.18671/CompressionError.lean` |
| §4.2 Stage-2 operator, **Lemma 4.5**, **Theorem 4.6** | `stage2Op`, `blockDiagMatrix`, `diagBlock`, `offBlockDiag`, `offBlockRow`, `norm_sub_blockDiag_sol_le`, `energyNorm_stage1Op_sub_stage2Op_le` | `Papers/arxiv-2407.18671/CompressionStages.lean` |
| §4.3 Stage-3 CG convergence, Krylov sparsity, **Theorem 4.9** | `compressedOp`, `stage3Matrix`, `stage3Op`, `cg_block_col_error_le`, `graphReachable`, `cgIterate_support_subset_graphReachable`, `card_support_cgIterate_le`, `card_support_cgIterate_cartesian_le`, `norm_loadVec_sq_le`, `energyNorm_stage2Op_sub_stage3Op_le`, `energyNorm_stage2Op_sub_stage3Op_cg_le` | `Papers/arxiv-2407.18671/CompressionStages.lean` |
| §4.4 Stage-4 thresholding & **Theorem 4.10** (repaired) | `thresholdMatrix`, `discardedMatrix`, `maxRowColNNZ`, `stage4Op`, `l2_opNorm_thresholdMatrix_sub_le`, `energyNorm_stage3Op_sub_stage4Op_le` | `Papers/arxiv-2407.18671/CompressionStages.lean` |
| §4.5 **Theorem 4.11** (`Eq. 4.19`) & **Remark 4.12** | `overall_compression_error_le`, `overall_compression_error_stage3_le`, `levelSubspace`, `levelGalerkinSol`, `sum_levelGalerkinSol_eq_stage2Op` | `Papers/arxiv-2407.18671/CompressionError.lean` |
| Concrete Sobolev non-vacuity & source-repair counterexamples | `unitInterval_galerkin_riesz_cond_nonvacuous`, `dyadicInterval_lodSchurMatrix_posDef`, `unitInterval_slod_saddlePoint_and_localization_nonvacuous`, `hat1DOsc_projMatrix_minEigenvalue_pos`, `unitInterval_hslod_and_compression_nonvacuous`, `erratum_thresholdMatrix_opNorm_bound_false`, `erratum_stage4_error_bound_false`, `erratum_interior_patch_poincare_false`, `erratum_multilevel_overlap_exceeds_NE`, `erratum_nnz_bound_d3_false` | `Papers/arxiv-2407.18671/Witnesses.lean`, `Papers/arxiv-2407.18671/ErrataCounterexamples.lean` |
