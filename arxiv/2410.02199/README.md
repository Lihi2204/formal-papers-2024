# Deep Koopman-layered Model with Universal Property Based on Toeplitz Matrices

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of deep Koopman-layered models on $\mathbb{T}^d$
from Yuka Hashimoto and Tomoharu Iwata (`arXiv:2410.02199v3`), isolated inside
`namespace Papers.arxiv_2410_02199`.

## Source & Attribution

- **Title**: *Deep Koopman-layered Model with Universal Property Based on Toeplitz Matrices*
- **Author(s)**: Yuka Hashimoto, Tomoharu Iwata
- **Copyright**: Copyright © 2025 Yuka Hashimoto, Tomoharu Iwata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02199 (`arXiv:2410.02199v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`, https://creativecommons.org/licenses/by/4.0/; legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Formalization License**: Apache License, Version 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are a mathematical formalization adapted from `arXiv:2410.02199v3` (translated statements, definitions, proofs, counterexamples, and repaired statements). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Source sections (`main_arXiv_neurips.tex`, `v1`) | Contents (`Papers.arxiv_2410_02199`) |
| :--- | :--- | :--- |
| `Papers/arxiv-2410.02199.lean` | Umbrella module | Re-exports all six leaf modules via `public import` |
| `Papers/arxiv-2410.02199/Defs.lean` | Sec. 2 (L211–217), Sec. 3.2 (L298–351), Sec. 4 (L427–428) | Torus `Torus`, Haar probability measure `torusMeasure`, `L2Torus`, Fourier modes `fourierMode` / `fourierModeLp`, zero-mean subspace `L2ZeroTorus`, finite Fourier subspaces `VN`, `synthesisMap`, `analysisMap`, `projVN`, multi-index Toeplitz matrices `IsMultiToeplitz` / `multiToeplitz`, differentiation diagonals `diagFreqMat`, generator family `KoopmanGenSet`, and deep Koopman-layered model `deepKoopmanModel` (`eq:koopman_layered`) |
| `Papers/arxiv-2410.02199/FlowOperators.lean` | Sec. 2 (L225–247), Sec. 3.1–3.3 (L251–417), Sec. 6.2.1 (L644–645), App. A (L776–795), App. B (L865–880), App. F (L988–994), App. G (L996–1018), App. I.1 (L1063–1065) | `koopmanOp`, bounded generator semigroup `koopmanSemigroup` & differentiation `hasDerivAt_koopmanSemigroup`, `koopmanFlowModel`, coordinate embeddings `embedVectorFlow` / `embedVectorFlow_aux` / `trigReadout2D`, diffeomorphism ODE pushforward & smooth radial bump extension `bumpExtensionOnBall` / `contDiff_bumpExtensionOnBall`, factored Fourier vector field `factoredVectorField`, Proposition 3 (`prop_representation_matrix`, `prop_representation_matrix_seq`), Toeplitz truncation `truncatedGeneratorMatrix_apply`, conjugate-symmetric real reduction, measure-preserving unitarity `koopmanUnitary`, Jacobian bound `koopmanOp_norm_sq_le_of_jacobian_bound`, and Algorithm 1 recursion `algDeepKoopmanStep` |
| `Papers/arxiv-2410.02199/ToeplitzFactorization.lean` | Sec. 4 (L462–479), App. A (L827–855) | `GL(N, ℂ)` transitivity `lem_transitive`, exponential generation `lem_lie_algebra` / `lem_lie_algebra_nonempty`, unconditional finite multi-index Toeplitz factorization `exists_toeplitz_prod_eq`, generator surjectivity characterization `koopmanGenSet_eq_univ_iff`, and `3 × 3` factor-count counterexample `prop_toeplitz_counterexample` |
| `Papers/arxiv-2410.02199/Universality.lean` | Sec. 4 (L430–457), App. A (L797–825), App. D (L923–930) | Exact `V_N` realization `exact_representation_on_VN`, `L_0^2(𝕋^d)` universality `thm_universality`, simultaneous trajectory universality `cor_universality_sequence`, `cor_universality_time_series`, and `cor_universality_time_series_literal_j0_eq_one`, constant-shift `L^2(𝕋^d)` universality `rmk_constant_shift_universality`, frequency cubes `cubeFreqSet`, convergence rates `rmk_convergence_rate` / `deepKoopmanModel_convergence_rate`, and signed-exponent counterexamples |
| `Papers/arxiv-2410.02199/RKHS.lean` | Sec. 5 (L490), App. E (L932–964) | Multi-index `ℓ¹` norm `l1FreqNorm`, series constant `alphaConst` (`alphaConst_eq`), weighted Fourier kernel `weightedFourierKernel`, `posSemidef_weightedFourierKernel`, `WeightedFourierRKHS`, reproducing property `reproducing_weightedFourierRKHS`, orthonormal Hilbert basis `rkhsHilbertBasis`, and inclusions `inclusionMap` / `inclusionMapVN` with exact operator norms |
| `Papers/arxiv-2410.02199/Generalization.lean` | Sec. 5 (L485–512), App. E.2 (L965–987) | Norm-bounded class `realDeepKoopmanClass`, `lossClass`, empirical Rademacher bounds `lem_rademacher_sqrt` / `lem_rademacher`, repaired PAC bounds `prop_generalization_sharp` / `prop_generalization` / `prop_generalization_forall_mem`, regularization `rmk_regularization`, and counterexamples to literal discrepancies |

## Coverage & Key Results

Every mathematical definition, proposition, lemma, theorem, corollary, remark, and algorithmic
recursion in Sections 2–5 and Appendices A, B, D, E, F, G, and I.1 of `arXiv:2410.02199v3` is
formalized (purely empirical benchmark plots, runtime tables, and qualitative literature surveys in
Sections 6–7 and Appendices C, G.1, H, I.2–I.3, and J contain no mathematical theorems and are
omitted):

| Source item (`main_arXiv_neurips.tex`) | Lean declaration(s) (`Papers.arxiv_2410_02199`) | Notes |
| :--- | :--- | :--- |
| Sec. 2: Multi-index matrices $\mathbb{C}^{N \times N}$, $L^2(\mathbb{T}^d)$, Fourier modes $q_n$ (L211–217, L314) | `Torus`, `torusMeasure`, `L2Torus`, `fourierMode`, `fourierModeLp`, `orthonormal_fourierModeLp` | Normalized Haar probability measure on $\mathbb{T}^d$ |
| Sec. 2: Koopman operator $K^t$ & bounded generator semigroup $\mathrm{e}^{tL}$ (L225–245) | `koopmanOp`, `koopmanSemigroup`, `koopmanSemigroup_add`, `hasDerivAt_koopmanSemigroup_zero`, `hasDerivAt_koopmanSemigroup` | Proves $\partial_t (\mathrm{e}^{tL} h) = L(\mathrm{e}^{tL} h)$ and $t \to 0$ limit |
| Sec. 3.1, Eq. (1) (`eq:model_flows`, L258–261, L306): Switching flow model $G = K_1^{t_1} \cdots K_J^{t_J} v$ | `koopmanFlowModel`, `koopmanFlowModel_eq_foldl_koopmanOp` | Exact composition-to-Koopman equivalence |
| Sec. 3.1, Remark 1 (`rmk:d+1`, L266–277) & App. I.1 (L1063–1065): Vector-flow coordinate embedding | `embedVectorFlow`, `embedVectorFlow_aux`, `trigReadout2D`, `trigReadout2D_recover` | Covers discrete & continuous auxiliary coordinates |
| Sec. 3.1, Remark 2 (`rmk:equiv_transform`, L279–296) & App. B (`ap:equiv_transform`, L865–880) | `hasDerivAt_pushforward_ode`, `bumpExtensionOnBall`, `contDiff_bumpExtensionOnBall`, `bumpExtensionOnBall_eq_on_closedBall`, `bumpExtensionOnBall_eq_zero_on_cube_boundary` | Smooth radial bump extension vanishing on $[-\pi,\pi]^d$ boundary |
| Sec. 3.2, Eq. (2) (`eq:f`, L318) & Proposition 3 (`prop:representation_matrix`, L327–337, App. A L776–795) | `factoredVectorField`, `toLp_factoredVectorField_deriv_eq_factoredGeneratorMode`, `factoredGeneratorMode`, `prop_representation_matrix`, `prop_representation_matrix_chain`, `prop_representation_matrix_seq` | Full product-of-sums expansion & telescoping chain equivalence |
| Sec. 3.2, Eq. (4) (`eq:generator_ap`, L340–345): Truncation to Toeplitz matrix product $\mathbf{L} = t \sum_{k=1}^d A_1^k \cdots A_R^k D_k$ | `IsMultiToeplitz`, `multiToeplitz`, `sparseMultiToeplitz`, `diagFreqMat`, `KoopmanGenSet`, `truncatedGeneratorMatrix_apply` | Exact entrywise identity for $N$-restricted sequences |
| Sec. 3.2, Eq. (5) (`eq:koopman_layered`, L349–351): Deep Koopman-layered model $\mathbf{G} = Q_N \mathrm{e}^{\mathbf{L}_1} \cdots \mathrm{e}^{\mathbf{L}_J} Q_N^* v$ | `VN`, `synthesisMap`, `analysisMap`, `projVN`, `deepKoopmanCoeffs`, `deepKoopmanModel`, `deepKoopmanEval`, `deepKoopmanModel_eq_exp_conjugate_list`, `exp_conjugate_list_eq_deepKoopmanModel_iff` | Exact multi-layer conjugation & `v ∈ V_N` equivalence |
| Sec. 3.2, Remark 4 (L361–365): Real-valued vector fields via conjugate-symmetric coefficients | `realValued_of_conjSymm`, `factoredVectorField_realValued_of_conjSymm` | Covers single sums and $R$-factor products |
| Sec. 3.2, Remark 5 (L367–372), Sec. 6.2.1 (L644–645), & App. F (`ap:boundedness`, L988–994) | `koopmanUnitary`, `norm_eigenvalue_koopmanUnitary_eq_one`, `measurePreserving_torusAddRight`, `koopmanOp_isometry_of_measurePreserving`, `koopmanOp_norm_sq_le_of_jacobian_bound`, `koopmanOp_norm_sq_le_of_jacobian_bound_witness` | Unitary $L^2$ operator, unit-circle eigenvalues, and Jacobian bound |
| Sec. 3.3 & App. G, Algorithm 1 (`al:deep_koopman`, L400–417, L996–1018): Backward layer recursion | `algDeepKoopmanStep`, `algDeepKoopmanStep_head`, `algDeepKoopmanStep_getElem` | Proves all intermediate suffix states match `deepKoopmanCoeffs` |
| Sec. 4, Theorem 6 (`thm:universality`, L430–433): Universal approximation on $L_0^2(\mathbb{T}^d)$ | `L2ZeroTorus`, `exact_representation_on_VN`, `thm_universality` | Arbitrary dimension $d \in \mathbb{N}$ |
| Sec. 4, Corollary 7 (`cor:universality_time_series`, L442–445, App. A L797–825): Simultaneous suffix universality | `cor_universality_sequence`, `cor_universality_time_series`, `cor_universality_time_series_literal_j0_eq_one`, `deepKoopmanModel_drop_one_of_length_one`, `cor_universality_time_series_witness` | Proved under both $J_0 = 0$ and literal $J_0 = 1$ |
| Sec. 4, Remark 8 (L447–451): Full $L^2(\mathbb{T}^d)$ universality via constant shift $\mathbf{G} + c$ | `rmk_constant_shift_universality` | Approximates arbitrary $f \in L^2(\mathbb{T}^d)$ |
| Sec. 4, Remark 9 (`rmk:convergence_rate`, L453–457) & App. D (`ap:convergence_rate`, L923–930) | `cubeFreqSet`, `norm_sub_projVN_le`, `rmk_convergence_rate`, `deepKoopmanModel_convergence_rate`, `deepKoopmanModel_convergence_rate_witness`, `rmk_convergence_rate_counterexample`, `rmk_convergence_rate_l2_counterexample` | Repaired $\ell^1$ multi-index decay + counterexamples |
| Sec. 4, Proposition 10 (`prop:toeplitz`, L462–464): Multi-index Toeplitz product factorization | `exists_toeplitz_prod_eq`, `prop_toeplitz_counterexample` | Unconditional finite factorization + $3 \times 3$ counterexample |
| Sec. 4, Lemma 11 (`lem:toeplitz_diagonal`, L467–470, App. A L827–844): $\mathbb{C}^{N \times N} = T(N, \mathbb{C})$ | `lem_toeplitz_diagonal`, `koopmanGenSet_eq_univ`, `zero_mem_koopmanGenSet_ne_univ`, `koopmanGenSet_eq_univ_iff` | Upgraded to iff characterization `0 ∉ N` |
| Sec. 4, Lemma 12 (`lem:lie_algebra`, L473–475): Exponential generation of $\mathrm{GL}(N, \mathbb{C})$ | `lem_lie_algebra`, `lem_lie_algebra_nonempty` | Both unrestricted and nonempty list equivalences |
| Sec. 4, Lemma 13 (`lem:transitive`, L477–479, App. A L846–855): Transitivity on $\mathbb{C}^N \setminus \{0\}$ | `lem_transitive` | Exact statement |
| Sec. 5 & App. E.1–E.2 (L490, L933–964): Weighted Fourier RKHS $\mathcal{H}_\kappa$ & inclusion $\iota_N : V_N \to \mathcal{H}_\kappa$ | `l1FreqNorm`, `alphaConst`, `alphaConst_eq`, `weightedFourierKernel`, `posSemidef_weightedFourierKernel`, `WeightedFourierRKHS`, `reproducing_weightedFourierRKHS`, `rkhsHilbertBasis`, `inclusionMap`, `inclusionMapVN`, `norm_inclusionMap`, `norm_inclusionMapVN` | Reproducing property, orthonormal basis $\{\tilde{q}_j\}$, exact $\Vert\iota_N\Vert$ |
| App. E.2, Lemma 17 (`lem:rademacher`, L967–984): Empirical Rademacher complexity bound | `realDeepKoopmanClass`, `lem_rademacher_sqrt`, `lem_rademacher` | Both sharp $\sqrt{\alpha}/\sqrt{S}$ and $\alpha/\sqrt{S}$ bounds |
| Sec. 5, Proposition 14 (`prop:generalization`, L488–499) & Remark 15–16 (`rmk:regularization`, L506–512) | `lossClass`, `prop_generalization_sharp`, `prop_generalization`, `prop_generalization_forall_mem`, `prop_generalization_witness`, `rmk_regularization`, `rmk_regularization_mem_class`, `prop_generalization_log_neg_counterexample`, `prop_generalization_log_sign_counterexample`, `prop_generalization_unbounded_sup_counterexample`, `prop_generalization_nonlipschitz_counterexample` | Repaired PAC bounds + four counterexamples |

## Formalization Notes

`main_arXiv_neurips.tex` (L29–36) shares a single `[proposition]` counter across `proposition`,
`lemma`, `theorem`, `remark`, and `corollary` environments; that numbering is used throughout.

### 1. Torus Normalization, Ambient Exponential Conjugation, and Routine Typographic Conventions

- **Normalized Haar measure on $\mathbb{T}^d$**: Section 3.2 (L323–324, L381–382, L788–791) treats
  $\{q_n\}_{n \in \mathbb{Z}^d}$ as orthonormal in $L^2(\mathbb{T}^d)$ so that $Q_N^* Q_N = I_N$
  and $Q_N Q_N^*$ is the orthogonal projection onto $V_N$. Accordingly, `Torus d` is formalized as
  `UnitAddTorus (Fin d)` equipped with the product Haar probability measure `torusMeasure d`
  (isomorphic to $(\mathbb{R}/2\pi\mathbb{Z})^d$ with normalized measure $(2\pi)^{-d}\,\mathrm{d}x$).
- **Subspace vs. ambient operator exponential in Eq. (5) (`eq:koopman_layered`, L349–350)**: In the
  Banach algebra of bounded operators on $L^2(\mathbb{T}^d)$, the $0$-th power of $Q_N M Q_N^*$ is
  the ambient identity $I$, so
  $\mathrm{e}^{Q_N \mathbf{L}_1 Q_N^*} \cdots \mathrm{e}^{Q_N \mathbf{L}_J Q_N^*} v = (v - Q_N Q_N^* v) + Q_N \mathrm{e}^{\mathbf{L}_1} \cdots \mathrm{e}^{\mathbf{L}_J} Q_N^* v$
  (`Papers.arxiv_2410_02199.deepKoopmanModel_eq_exp_conjugate_list`), which equals
  $Q_N \mathrm{e}^{\mathbf{L}_1} \cdots \mathrm{e}^{\mathbf{L}_J} Q_N^* v$ if and only if
  $v \in V_N$ (`Papers.arxiv_2410_02199.exp_conjugate_list_eq_deepKoopmanModel_iff`).
- **Routine typographic normalizations**: `N \subset \mathbb{Z} \setminus \{0\}` in Theorem 6
  (L432) and Corollary 7 (L444, L799) is typed as `N ⊂ ℤ^d \ {0}` matching Lemma 11 (L468) and
  Appendix A (L815–816); the limit `t \to \infty` (L238) and summation start `i = 1` (L244) in
  Section 2 are formalized at `t → 0` and `i = 0` (`hasDerivAt_koopmanSemigroup_zero`); the layer
  subscript `m_{R_j}` in L336 follows Appendix A (L783); and the diffeomorphism pushforward of ODE
  trajectories in Appendix B (L871–873) is formalized via the chain rule in
  `hasDerivAt_pushforward_ode`.
- **Initial block cutoff $J_0 = 1$ vs. $J_0 = 0$ in Corollary 7 (`cor:universality_time_series`, L442–445, L797–800)**:
  Corollary 7 existentially quantifies $0 < J_1 < \cdots < J_{\tilde{J}}$ and writes
  $\mathbf{G}_j = Q_N \mathrm{e}^{\mathbf{L}_{J_{j-1}+1}} \cdots \mathrm{e}^{\mathbf{L}_{J_{\tilde{J}}}} Q_N^* v$
  with $J_0 = 1$. Because $J_1, \ldots, J_{\tilde{J}}$ are existentially quantified, the literal
  $J_0 = 1$ statement holds (`Papers.arxiv_2410_02199.cor_universality_time_series_literal_j0_eq_one`)
  by prepending $\mathbf{L}_1 = 0 \in T(N, \mathbb{C})$ and shifting cutoffs so $J_1 \ge 2$; however,
  $J_0 = 1$ leaves $\mathbf{L}_1$ unused and collapses single-layer $J_1 = 1$ models (`J = J̃ = 1`
  in Appendix G L1016) to $Q_N Q_N^* v$
  (`Papers.arxiv_2410_02199.deepKoopmanModel_drop_one_of_length_one`). Both the $J_0 = 0$ form
  (`Papers.arxiv_2410_02199.cor_universality_sequence` and
  `Papers.arxiv_2410_02199.cor_universality_time_series`, matching Algorithm 1 L409–410) and the
  literal $J_0 = 1$ form are proved.

### 2. Signed Exponent $\alpha^{n_1 + \cdots + n_d}$ vs. $\ell^1$ Multi-Index Decay $\alpha^{\Vert n\Vert_1}$ in Remark 9 / Appendix D (`rmk:convergence_rate`, `ap:convergence_rate`)

- **Source location**: Section 4, Remark 9 (`main_arXiv_neurips.tex` L453–457) and Appendix D
  (`main_arXiv_neurips.tex` L923–930).
- **Statement discrepancy**: Appendix D writes the Fourier-decay hypothesis on
  $h = \sum_{n \in \mathbb{Z}^d} c_n q_n$ ($0 < \alpha < 1$) as
  $\lvert c_n\rvert \le \alpha^{n_1 + \cdots + n_d}$ and bounds the projection error via
  $\left(\sum_{n \notin N} \alpha^{2(n_1 + \cdots + n_d)}\right)^{1/2}$. Since $n$ ranges over all
  of $\mathbb{Z}^d$ (including negative coordinates $n_k < 0$), $\alpha^{n_1 + \cdots + n_d}$ grows
  exponentially as $n_k \to -\infty$: the tail series diverges for every finite $N$, and even for
  genuine functions $h \in L_0^2(\mathbb{T}^1)$ satisfying $\lvert c_n\rvert \le \alpha^{n_0}$ for
  every $n \in \mathbb{Z}^1$, the truncation error $\Vert h - Q_{N_K} Q_{N_K}^* h\Vert$ can exceed
  any prescribed threshold $M$.
- **Lean counterexamples**: `Papers.arxiv_2410_02199.rmk_convergence_rate_counterexample` and
  `Papers.arxiv_2410_02199.rmk_convergence_rate_l2_counterexample`
  (`Papers/arxiv-2410.02199/Universality.lean`).
- **Repaired Lean theorems**: `Papers.arxiv_2410_02199.rmk_convergence_rate` and
  `Papers.arxiv_2410_02199.deepKoopmanModel_convergence_rate`
  (`Papers/arxiv-2410.02199/Universality.lean`), replacing the signed sum by the $\ell^1$
  multi-index norm $\Vert n\Vert_1 = \sum_{k=1}^d \lvert n_k\rvert$ and proving both the uniform
  bound $C \left(\frac{1 + \alpha^2}{1 - \alpha^2}\right)^{d/2}$ and the cube-truncation rate
  $C \sqrt{2d} \left(\frac{1 + \alpha^2}{1 - \alpha^2}\right)^{d/2} \alpha^{K+1}$ on
  $N_K = [-K, K]^d \cap \mathbb{Z}^d$.

### 3. Universal Factor-Count Bound $R = \lfloor \lvert N\rvert / 2\rfloor + 1$ in Proposition 10 (`prop:toeplitz`)

- **Source location**: Section 4, Proposition 10 (`main_arXiv_neurips.tex` L461–464).
- **Statement discrepancy**: Proposition 10 asserts, citing Theorem 2 of K. Ye and L.-H. Lim
  (*Foundations of Computational Mathematics* 16 (2016), 577–598), that every
  $B \in \mathbb{C}^{N \times N}$ ($N \subset \mathbb{Z}^d$ finite) is a product of
  $R = \lfloor \lvert N\rvert / 2\rfloor + 1$ Toeplitz matrices. Theorem 2 of Ye and Lim (2016)
  applies only to generic $1$D $n \times n$ matrices; for $d = 1$ and $N = \{[1], [2], [3]\}$
  ($\lvert N\rvert = 3$, $R = 2$), the singular $3 \times 3$ matrix $B = E_{1,2} + E_{2,1}$ admits
  no $2$-factor Toeplitz decomposition. Moreover, Lemma 11 (`lem:toeplitz_diagonal`, L467–470)
  requires arbitrary finite multi-index subsets $N \subset \mathbb{Z}^d \setminus \{0\}$.
- **Lean counterexample**: `Papers.arxiv_2410_02199.prop_toeplitz_counterexample`
  (`Papers/arxiv-2410.02199/ToeplitzFactorization.lean`).
- **Repaired Lean theorem**: `Papers.arxiv_2410_02199.exists_toeplitz_prod_eq`
  (`Papers/arxiv-2410.02199/ToeplitzFactorization.lean`), proving unconditionally via Lie-algebra
  generation, the inverse function theorem, and Bruhat/transvection rank reduction that for every
  $d \in \mathbb{N}$, every finite $N \subset \mathbb{Z}^d$, and every $B \in \mathbb{C}^{N \times N}$,
  $B$ is a finite product of multi-index $N$-Toeplitz matrices. Since $T(N, \mathbb{C})$ (L427)
  allows arbitrary finite product lengths $R_k \in \mathbb{N}$, Lemma 11
  (`Papers.arxiv_2410_02199.lem_toeplitz_diagonal`,
  `Papers.arxiv_2410_02199.koopmanGenSet_eq_univ_iff`) and Theorem 6
  (`Papers.arxiv_2410_02199.thm_universality`) follow unconditionally.

### 4. Omitted `+` Sign, Negative Logarithm $\log(\delta/2)$, Unconstrained Supremum, and Loss-Contraction Hypotheses in Proposition 14 (`prop:generalization`) and Lemma 17 (`lem:rademacher`)

- **Source location**: Section 5, Proposition 14 (`main_arXiv_neurips.tex` L485–499) and Appendix E,
  Lemma 17 (`main_arXiv_neurips.tex` L967–986).
- **Statement discrepancies**:
  1. *Commented `+` sign (`main_arXiv_neurips.tex` L494)*: Line 494 comments out `%&\qquad+`,
     typesetting the Rademacher complexity term as multiplying the empirical mean rather than being
     added to it.
  2. *Unconstrained supremum over $T(N, \mathbb{C})$ (`main_arXiv_neurips.tex` L495 & L970)*:
     Because $T(N, \mathbb{C})$ is closed under scalar multiplication, whenever $N$ contains a
     nonzero frequency $n_0 \neq 0$, $\sup_{\mathbf{L} \in T(N, \mathbb{C})} \Vert \mathrm{e}^{\mathbf{L}}\Vert = +\infty$.
     Restricting to the norm-bounded class $\prod_{j=1}^J \Vert \mathrm{e}^{\mathbf{L}_j}\Vert \le B$
     (`realDeepKoopmanClass N v B`, matching Remark 16 `rmk:regularization`, L509–512) makes the
     bound finite.
  3. *Negative logarithm radicand (`main_arXiv_neurips.tex` L497)*: For every $\delta \in (0, 1]$,
     $\log(\delta / 2) < 0$ (and replacing the confidence term by any nonpositive number $t \le 0$
     violates the $1 - \delta$ probability guarantee on genuine deep Koopman loss classes); the
     two-sided McDiarmid term for $[-C, C]$-valued losses uses $\log(2 / \delta) > 0$.
  4. *Real-output projection and Lipschitz loss contraction (`main_arXiv_neurips.tex` L485–486 &
     L986)*: Rademacher symmetrization and Lemma 4.2 of Mohri, Rostamizadeh, and Talwalkar (2012)
     act on real-valued functions composed with an $L_\ell$-Lipschitz loss $\ell(\cdot, y)$,
     contributing the contraction factor $2 L_\ell$; without Lipschitz continuity, the empirical
     Rademacher complexity of $\ell(\mathcal{G}_{N, B})$ need not vanish as $\Vert v\Vert \to 0$.
- **Lean counterexamples** (`Papers/arxiv-2410.02199/Generalization.lean`):
  - `Papers.arxiv_2410_02199.prop_generalization_unbounded_sup_counterexample`
  - `Papers.arxiv_2410_02199.prop_generalization_log_neg_counterexample`
  - `Papers.arxiv_2410_02199.prop_generalization_log_sign_counterexample`
  - `Papers.arxiv_2410_02199.prop_generalization_nonlipschitz_counterexample`
- **Repaired Lean theorems** (`Papers/arxiv-2410.02199/Generalization.lean`):
  `Papers.arxiv_2410_02199.lem_rademacher_sqrt`, `Papers.arxiv_2410_02199.lem_rademacher`,
  `Papers.arxiv_2410_02199.prop_generalization_sharp`,
  `Papers.arxiv_2410_02199.prop_generalization`, and
  `Papers.arxiv_2410_02199.prop_generalization_forall_mem`.
