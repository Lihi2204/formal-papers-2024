# Learned RESESOP for solving inverse problems with inexact forward operator

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound`) of all mathematical definitions, constructions, algorithms, lemmas, corollaries,
remarks, and proofs from `arXiv:2410.23061` (as recorded in `NOTICE`;
published in *Inverse Problems*, 2025-07-25).

## Formalization Notes

See `## Formalization Notes` for statement discrepancies encountered in
`arXiv:2410.23061` and their compiling Lean 4 counterexamples.

Source: Mathias S. Feinler and Bernadette N. Hahn, *Learned RESESOP for solving inverse problems
with inexact forward operator*, `arXiv:2410.23061` (`NOTICE`,
published in *Inverse Problems*, 2025-07-25; `templateArxiv.tex`).

Three compiled claims in `templateArxiv.tex` are false as printed under the paper's standing
hypotheses and are accompanied by compiling counterexamples on genuine carriers:

1. **Section 3.4.1 (`templateArxiv.tex`, line 545) — Extraneous norm square in non-interference**:
   In the proof of Lemma 3.1 (`line 545`), the paper writes
   `\|y_i - \mathcal{A}_i(s^{(k)} + \kappa_j u_j)\| = \|y_i - \mathcal{A}_i s^{(k)}\|^2`
   with an extraneous square on the right-hand side norm. Under `\mathcal{A}_i \mathcal{A}_j^* = 0`,
   the residual vector itself is unchanged (`y_i - \mathcal{A}_i(s^{(k)} + \kappa_j u_j) = y_i - \mathcal{A}_i s^{(k)}`),
   so the identity holds without the square (`ReSeSOp.orthogonal_subproblem_noninterference_add`)
   and fails whenever `\|y_i - \mathcal{A}_i s^{(k)}\| \notin \{0, 1\}`.
   - **Counterexample (`Papers/arxiv_2410_23061/OrthogonalSuboperators.lean`)**:
     `ReSeSOp.counterexample_line545_noninterference_sq_false` instantiates orthogonal coordinate
     projections `A 0 = proj 0`, `A 1 = proj 1` on `EuclideanSpace ℝ (Fin 2)` at `y = (0, 0)`,
     `s = (2, 3)`, and `\kappa_1 = 1`, where `\|y_0 - A_0(s + \kappa_1 u_1)\| = 2 \ne 4 = \|y_0 - A_0 s\|^2`.

2. **Section 3.4.1 (`templateArxiv.tex`, lines 541 and 561) — Reversed `+` sign in single-subproblem step**:
   Line 541 (`\eqref{eq:simplified_quadratic_optimality_form}`) and line 561
   (`\eqref{eq:Ei_equals_}`) write `s^{(k)} + \kappa_i u_i` with a `+` sign in place of the
   subtraction convention `s^{(k)} - \kappa_i u_i` of `\eqref{eq:all_projection}` (`line 386`) and
   `\eqref{eq:projection_simplified}` (`line 301`). With `u_i = \mathcal{A}_i^*(\mathcal{A}_i s^{(k)} - y_i)`
   and `\kappa_i = \|w_i\|(\|w_i\| - \mathcal{E}_i)/\|u_i\|^2 > 0` (when `\|w_i\| > \mathcal{E}_i > 0`),
   adding `+\kappa_i u_i` moves away from the target stripe rather than achieving residual norm
   `\mathcal{E}_i`.
   - **Counterexample (`Papers/arxiv_2410_23061/OrthogonalSuboperators.lean`)**:
     `ReSeSOp.counterexample_line561_plus_sign_false` instantiates orthogonal coordinate projections
     `A 0 = proj 0`, `A 1 = proj 1` (`\mathcal{A}_i \mathcal{A}_i^* = I`) on
     `EuclideanSpace ℝ (Fin 2)` with `y = (1, 2)`, `\mathcal{E} = (1/2, 1)`, and `s = (3, 5)`,
     showing `\|y_0 - A_0(s + \kappa_0 u_0)\|^2 = (7/2)^2 \ne (1/2)^2 = \mathcal{E}_0^2` while
     `\|y_0 - A_0(s - \kappa_0 u_0)\| = \mathcal{E}_0`.

3. **Section 3.4.3 (`templateArxiv.tex`, line 635) — Missing transpose on `\Sigma^+ \in \mathbb{R}^{N \times M}`**:
   For `\mathcal{A} = U \Sigma V^* \in \mathbb{C}^{M \times N}` with `\Sigma^+ \in \mathbb{R}^{N \times M}`
   (`lines 624, 631`), line 635 prints `\bar{u}_i = \mathcal{A}_i^* U_i \Sigma^+ V^* u^\Sigma`
   without transposing `\Sigma^+` (whereas line 640 correctly writes `(\Sigma^+)^\intercal`).
   Whenever `M \ne N`, `V^* u^\Sigma` has length `N` and `U_i` has `M` columns, so the un-transposed
   product `U_i \Sigma^+ V^* u^\Sigma` is dimensionally incompatible; replacing `\Sigma^+` with
   `(\Sigma^+)^\intercal \in \mathbb{R}^{M \times N}` restores dimensional consistency and yields the
   error identity in `ReSeSOp.subGrad_sub_svdApproxSubGrad_eq`.
   - **Counterexample (`Papers/arxiv_2410_23061/RedundancyAnalysis.lean`)**:
     `ReSeSOp.counterexample_line635_missing_transpose_dim_mismatch` constructs a `2 \times 1`
     stacked system (`M = 2 \ne 1 = N`) with full unitary SVD `\mathcal{A} = U \Sigma V^*`,
     proving `Fin N \ne Fin M` (`\Sigma^+ : \mathbb{R}^{1 \times 2}` cannot accept `V^* u^\Sigma \in \mathbb{R}^1`)
     while `(\Sigma^+)^\intercal : \mathbb{R}^{2 \times 1}` produces `\bar{u}_0 \ne u_0`.

## Source & Attribution

- **Title**: *Learned RESESOP for solving inverse problems with inexact forward operator*
- **Author(s)**: Mathias S Feinler, Bernadette N Hahn
- **Copyright**: Copyright © 2025 Mathias S Feinler, Bernadette N Hahn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23061 (`arXiv:2410.23061v2`; `NOTICE` records the base identifier without a version suffix); DOI: https://doi.org/10.1088/1361-6420/adef73; *Inverse Problems* (2025-07-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, constructions, algorithms, lemmas,
corollaries, remarks, and proofs of `arXiv:2410.23061`
(`templateArxiv.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- Section 1 motivates inexact inverse problems and surveys prior regularization and learned
  primal-dual schemes together with convergence references from Blanke et al. (2020).
- Section 2 (`HyperplaneStripe.lean`, `DynamicReSeSOp.lean`) formalizes the exact SESOP and
  inexact ReSeSOp hyperplane/stripe geometry, static and dynamic imaging forward models, and
  classical Kaczmarz-ReSeSOp (Algorithm 1).
- Section 3 (`LearnedReSeSOp.lean`, `OrthogonalSuboperators.lean`, `RedundancyAnalysis.lean`)
  formalizes reference inexactnesses, the quadratic optimality system, the consistency manifold,
  the augmented regularized system, Algorithm 2 and Figure 1, the consistency loss, orthogonal
  suboperators (Definition 3.1, Lemmas 3.1–3.2), row-independence (Lemma 3.3, Corollary 3.1), and
  unitary SVD redundancy error bounds (Remark 3.1), together with compiling counterexamples and
  adjusted formulations for three printed formula discrepancies logged in
  `## Formalization Notes`.
- Sections 4 and 5 report empirical CT and MRI imaging experiments, reconstruction plots,
  SSIM/PSNR/MSE benchmark tables, and concluding remarks.

## Module Map

All declarations live in `namespace Papers.arxiv_2410_23061.ReSeSOp` and are re-exported by
`Papers/arxiv_2410_23061.lean`:

- `Papers/arxiv_2410_23061/HyperplaneStripe.lean` — Section 2.1 (`lines 209–303`): exact and
  bounded solution sets (`solutionSet`, `bddSolutionSet`), residual bound
  `norm_inexact_apply_sub_le`, hyperplanes, half-spaces, stripes (`hyperplane`, `halfSpaceLe`,
  `halfSpaceGe`, `halfSpaceLt`, `halfSpaceGt`, `stripe`), orthogonal hyperplane projection
  `projHyperplane`, metric stripe projection `projStripe`, exact SESOP intersection
  `hyperplaneIntersection` and `sesopStep`, inexact ReSeSOp update `resesopStep` /
  `resesopSimplifiedStep`, Fejér monotonicity, strict squared-distance decrease, and a non-vacuity
  witness on nontrivial real Hilbert spaces.
- `Papers/arxiv_2410_23061/DynamicReSeSOp.lean` — Section 2.2 (`lines 306–367`): static and
  dynamic imaging forward models (`staticTimeSlice`, `mriStaticSubop`, `ctStaticSubop`,
  `dynamicForwardFunApply`, `dynamicSubop` over `[NontriviallyNormedField 𝕜]`), subproblem
  decompositions (`jointSolutionSet`, `jointBddSolutionSet`), local stripe inclusions, Algorithm 1
  (`kaczmarzReSeSOpSubstep`, `kaczmarzReSeSOpTrace`, `kaczmarzReSeSOpSweep`,
  `kaczmarzReSeSOpIter`), unconditional stripe-projected Kaczmarz sweeps
  (`kaczmarzProjStripeSweep`), telescoping Fejér monotonicity, and a strict two-subproblem
  non-vacuity witness.
- `Papers/arxiv_2410_23061/LearnedReSeSOp.lean` — Sections 3, 3.1–3.3 (`lines 371–514`, Figure 1):
  reference inexactness `refInexactness`, simultaneous multi-direction update `multiDirStep`,
  quadratic optimality system `quadSystemEval` and equivalence
  `norm_subResidual_multiDirStep_eq_iff_quadSystemEval_eq_zero`, consistency manifold
  `consistencyManifold` / `bddConsistencyManifold`, augmented regularized operator
  `augmentedForwardOp` on `WithLp 2 (Y × Z)`, unrolled Algorithm 2 (`learnedReSeSOpStep`,
  `learnedReSeSOpTrace`, `learnedReSeSOpPred`, `learnedReSeSOpOutInexactness`), training
  consistency loss `inexactnessConsistencyLoss`, and a nontrivial non-vacuity witness.
- `Papers/arxiv_2410_23061/OrthogonalSuboperators.lean` — Section 3.4.1 (`lines 520–577`):
  Definition 3.1 (`AreOrthogonalSuboperators` + symmetry/adjoint orthogonality), Lemma 3.1
  (`orthogonal_quadSystem_decouples`, `orthogonal_subproblem_noninterference`), Lemma 3.2
  (`optimalMetricStepSize`, `oneStep_optimal_of_eigen_dir`,
  `pairwise_orthogonal_oneStep_simultaneous_convergence`), a coordinate-projection witness on
  `EuclideanSpace ℝ (Fin 2)`, and compiling counterexamples
  (`counterexample_line545_noninterference_sq_false`, `counterexample_line561_plus_sign_false`).
- `Papers/arxiv_2410_23061/RedundancyAnalysis.lean` — Sections 3.4.2–3.4.3 (`lines 579–690`, over
  `[RCLike 𝕜]`): stacked block matrices (`stackedBlockMatrix`, `matFullGrad`,
  `matFullGrad_eq_sum_matSubGrad`), Lemma 3.3 (`lem_linIndepRows_recover_stackedResidual`,
  `lem_linIndepRows_extract_matSubGrad`), Corollary 3.1 (`rowSpace`,
  `cor_rowSpace_indep_unique_extraction`, `cor_rowSpace_indep_existsUnique_extraction`,
  `cor_intrinsic_redundancy_ker_invariance`), Remark 3.1 (`IsUnitaryFullSVD`,
  `exists_unitaryFullSVD`, `svdSigmaPinv`, `svdNullSingProj`, `svdApproxSubGrad`,
  `subGrad_sub_svdApproxSubGrad_eq`, `redundancyErrorFactor`,
  `norm_subGrad_sub_svdApproxSubGrad_le`, `relativeRedundancy_smul`), nontrivial dependent-block
  witnesses (`exists_svdRedundancy_witness`), and a missing-transpose counterexample
  (`counterexample_line635_missing_transpose_dim_mismatch`).
