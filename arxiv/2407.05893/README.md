# Inexact Splitting Algorithms with Relative Errors (`arXiv:2407.05893v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, convergence theorems, splitting applications, and variational optimization models from M. Marques Alves, Dirk A. Lorenz, and Emanuele Naldi, *"A general framework for inexact splitting algorithms with relative errors and applications to Chambolle-Pock and Davis-Yin methods"*.

## Formalization Notes

Notes on two compiled-source statement discrepancies encountered while formalizing M. Marques Alves, Dirk A. Lorenz, and Emanuele Naldi, *"A general framework for inexact splitting algorithms with relative errors and applications to Chambolle-Pock and Davis-Yin methods"* (`arXiv:2407.05893v2`, source `main.tex`).

### 1. Missing Surjectivity of $\mathcal{C}^*$ in Theorem 2.7

- **Source location**: Section 2, Theorem 2.7 (`main.tex` lines 682–687, `arXiv:2407.05893v2`).
- **Note**: The statement of Theorem 2.7 assumes that $\mathcal{A}$ is maximal monotone with a zero, $\mathcal{C} : \mathcal{D} \to \mathcal{H}$ is bounded linear and injective, and $\mathcal{C}\mathcal{C}^*$ is an admissible preconditioner of $\mathcal{A}$, and concludes that the reduced HPE iterates $(w^k)$ converge weakly to some $w^* \in \mathrm{zer}(\mathcal{C}^* \triangleright \mathcal{A})$ with $u^* = (\mathcal{C}\mathcal{C}^* + \mathcal{A})^{-1}(\mathcal{C} w^*) \in \mathrm{zer}(\mathcal{A})$. However, the proof (lines 688–716) lifts $(w^k, z^k)$ to $(u^k, v^k)$ satisfying $\mathcal{C}^* u^k = w^k$ and $\mathcal{C}^* v^k = z^k$, relies on maximal monotonicity of $\mathcal{C}^* \triangleright \mathcal{A}$ (which in `[BCLN22, Theorem 2.13]` requires $\mathrm{ran}(\mathcal{C}^*) = \mathcal{D}$ or domain qualification), and forms $(\mathcal{C}\mathcal{C}^* + \mathcal{A})^{-1}(\mathcal{C} w^*)$. Without surjectivity of $\mathcal{C}^*$, the lifting step need not exist, $w^k$ may converge strongly (hence weakly) to a limit $w^* \notin \mathrm{zer}(\mathcal{C}^* \triangleright \mathcal{A})$, and $\mathcal{C} w^*$ need not lie in the domain of $(\mathcal{C}\mathcal{C}^* + \mathcal{A})^{-1}$.
- **Counterexample (`Witnesses.lean`)**: `Papers.arxiv_2407_05893.thm_reduced_HPE_without_surjective_adjoint_counterexample` constructs $\mathcal{D} = \mathcal{H} = \ell^2(\mathbb{N}, \mathbb{R})$ (`L2`), the diagonal operator $(\mathcal{C} z)_n = 2^{-(n+1)} z_n$ (`erratumC`, injective and self-adjoint with non-surjective adjoint), and the normal cone $\mathcal{A} = N_K$ (`erratumA`) of the closed convex unit cube $K = \{u \in \ell^2 \mid \forall n,\, |u_n| \le 1\}$. Then $\mathcal{C}\mathcal{C}^*$ is an admissible preconditioner of $\mathcal{A}$ and `(erratumW, erratumZ, erratumUTilde)` satisfies `ReducedHPEIter` with $\lambda_k \equiv 1$ and $\sigma = 3/4$. The iterates converge strongly (and weakly) to $w^* = (2^{-(n+1)})_n$, yet $w^* \notin \mathrm{zer}(\mathcal{C}^* \triangleright \mathcal{A})$ and $\mathcal{C} w^*$ has no preimage under $\mathcal{C}\mathcal{C}^* + \mathcal{A}$.
- **Amended statement (`DegenerateHPE.lean`)**: `Papers.arxiv_2407_05893.thm_convergence_reduced_HPE`, which adds the surjectivity hypothesis `Function.Surjective C.adjoint`.

### 2. Sign in the Eckstein–Yao Reduction Substitution (Section 3.2, Remark 3.3)

- **Source location**: Section 3.2, Remark 3.3 (`main.tex` lines 926–928, `arXiv:2407.05893v2`).
- **Note**: Remark 3.3 states that Algorithm 3 recovers the Eckstein–Yao method (Algorithm 2) when $K = I$ and $\theta = \tau = 1$ under the variable substitution $w^k = x^k + y^k$. In Algorithm 3, however, the primal proximal subproblem is centered at $x^k - \tau K^* y^k$ (matching $\mathcal{C}^*(x^k, y^k) = x^k - y^k$ for $K = I$, $\tau = \theta = 1$), so `w^k = x^k + y^k` disagrees with the dual update whenever $y^0 \neq 0$.
- **Counterexample (`ChambollePock.lean`, `Witnesses.lean`)**: `Papers.arxiv_2407_05893.eckstein_yao_plus_substitution_counterexample` (summarized by `erratum_chambolle_pock_eckstein_yao_sign`) proves on every nontrivial real Hilbert space $H$ with $A_1 = A_2 = \mathrm{id}$, $K = \mathrm{Id}$, $\tau = \theta = 1$, $\sigma = 0$, $x^0 = 0$, and $y^0 = v \neq 0$ that the resulting `ChambollePockIter` sequences satisfy no `EcksteinYaoIter` instance with $w^k = x^k + y^k$ for any auxiliary sequences $(\tilde{x}_2^k, a_1^k, a_2^k)$.
- **Amended statement (`ChambollePock.lean`)**: `Papers.arxiv_2407_05893.ChambollePockIter.toEcksteinYaoIter`, which establishes the exact reduction to `EcksteinYaoIter` at $K = \mathrm{Id}$, $\tau = \theta = 1$ using the substitution $w^k = x^k - y^k$.

## Source & Attribution

- **Title**: *A general framework for inexact splitting algorithms with relative errors and applications to Chambolle-Pock and Davis-Yin methods*
- **Author(s)**: M. Marques Alves, Dirk A. Lorenz, Emanuele Naldi
- **Copyright**: Copyright © 2024–2025 M. Marques Alves, Dirk A. Lorenz, Emanuele Naldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05893v2 (`arXiv:2407.05893v2`); arXiv math.OC (2024; revised 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All mathematical definitions, propositions, lemmas, algorithms, convergence theorems, and remarks in Sections 1–4 of `arXiv:2407.05893v2` are formalized on real Hilbert spaces (`InnerProductSpace ℝ H` with `CompleteSpace H`). Proposition 2.4 and Theorem 2.6 are proved at the natural generality of arbitrary admissible preconditioners `M` (not restricted to onto factorizations `M = C C^*`).
- **Numerical benchmarks**: The empirical conjugate-gradient inner-loop counts, random orthonormal matrix generations, and objective-decay figures in Sections 4.1.5 and 4.2.4 are numerical simulations and are outside the formal theorem scope; all variational problem formulations, gradient/subdifferential/proximal formulas, cocoercivity and operator-norm bounds (`‖D‖ ≤ 2`, `‖(H, D)‖² ≤ ‖H‖² + ‖D‖²`), and convergence theorems for those models are formalized in `VariationalModels.lean`.
- **Statement repairs**: Two compiled-source statement discrepancies—missing `C^*` surjectivity in Theorem 2.7 and the `w^k = x^k + y^k` sign in Section 3.2 Remark 3.3—are repaired and accompanied by compiling counterexamples; see `## Formalization Notes`.

## Module Map

| Source section / result | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec 1.3–2: Parallel composition, Def 2.1, Minty for `C^* ▷ A`, Opial Lemma 2.5 | [Prelims.lean](Papers/arxiv_2407_05893/Prelims.lean) | `parallelComp`, `IsAdmissiblePreconditioner`, `IsSingleValuedInvOn`, `isMaximalMonotone_parallelComp_adjoint`, `opial_seminorm_liminf_sq`, `opial_seminorm_liminf_lt` |
| Sec 2: Degenerate HPE, Remark 2.2, Props 2.3–2.4, Thm 2.6, Alg 1, Thm 2.7 (repaired) | [DegenerateHPE.lean](Papers/arxiv_2407_05893/DegenerateHPE.lean) | `DegenerateHPEIter`, `remark_exact_sigma_zero`, `prop_fundamental_estimates_HPE`, `prop_HPE_bounded_and_weak_cluster`, `thm_weak_conv_HPE`, `ReducedHPEIter`, `thm_convergence_reduced_HPE` |
| Sec 3.1: Inexact Douglas–Rachford / Eckstein–Yao (Alg 2, Thm 3.1) | [DouglasRachfordEY.lean](Papers/arxiv_2407_05893/DouglasRachfordEY.lean) | `drBlockOp`, `drFactorC`, `isMaximalMonotone_drBlockOp`, `isAdmissiblePreconditioner_drBlock`, `isSingleValuedInvOn_drBlock`, `EcksteinYaoIter`, `EcksteinYaoIter.toReducedHPEIter`, `thm_eckstein_yao_weak_conv` |
| Sec 3.2: Inexact Chambolle–Pock / PDHG (Alg 3, Thm 3.2, Rem 3.3 repaired, Rem 3.4) | [ChambollePock.lean](Papers/arxiv_2407_05893/ChambollePock.lean) | `cpKKTOp`, `cpPrecond`, `isPositive_cpPrecond`, `isAdmissiblePreconditioner_cpPrecond`, `ChambollePockIter`, `ChambollePockIter.toDegenerateHPEIter`, `thm_chambolle_pock_weak_conv`, `ChambollePockIter.toEcksteinYaoIter`, `eckstein_yao_plus_substitution_counterexample`, `cpLagrangian`, `thm_chambolle_pock_convex_weak_conv` |
| Sec 3.3: Inexact Davis–Yin (Alg 4, Thm 3.5, Rem 3.6, Rem 3.7) | [DavisYin.lean](Papers/arxiv_2407_05893/DavisYin.lean) | `dyBlockOp`, `dyFactorC`, `dyPrecondM`, `isAdmissiblePreconditioner_dyPrecondM`, `isSingleValuedInvOn_dyPrecondM`, `InexactDavisYinIter`, `thm_inexact_davis_yin`, `inexactDavisYinIter_sigma_zero`, `inexactDavisYin_of_zero`, `thm_inexact_davis_yin_convex_minimization`, `exists_nontrivial_inexactDavisYinIter_witness` |
| Sec 4.1–4.2: Least-squares + TV clipping, Huber-TV, soft thresholding, FB bounds | [VariationalModels.lean](Papers/arxiv_2407_05893/VariationalModels.lean) | `cpLeastSquaresObj`, `clipVec`, `resolvent_opInv_subdifferential_l1ScaledObj`, `firstDiffOp`, `norm_firstDiffOp_le`, `cpDualizedOp`, `norm_sq_cpDualizedOp_le`, `thm_hpe_cp_variational`, `huberLossScaled`, `huberTVObj`, `softThreshVec`, `resolvent_subdifferential_l1ScaledObj`, `isCocoercive_fb_operator`, `thm_hpe_dy_huber_tv`, `exists_nontrivial_hpe_cp_variational_witness`, `exists_nontrivial_hpe_dy_huber_tv_witness` |
| Counterexamples & infinite-dimensional witnesses | [Witnesses.lean](Papers/arxiv_2407_05893/Witnesses.lean) | `thm_reduced_HPE_without_surjective_adjoint_counterexample`, `cpBoundaryK`, `thm_chambolle_pock_critical_boundary_witness`, `erratum_chambolle_pock_eckstein_yao_sign`, `thm_davis_yin_l2_witness` |
