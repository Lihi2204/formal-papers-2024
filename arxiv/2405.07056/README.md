# Graph $p$-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy Functions (`arXiv:2405.07056v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Graph $p$-Laplacian Eigenpairs as Saddle Points of a Family of Spectral Energy Functions*
- **Author(s)**: Piero Deidda, Nicola Segala, Mario Putti
- **Copyright**: Copyright © 2025 Piero Deidda, Nicola Segala, Mario Putti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.07056v2 (`arXiv:2405.07056v2`); DOI: https://doi.org/10.1137/24m1664769; SIAM Journal on Matrix Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the mathematical definitions, propositions, lemmas, theorems,
corollaries, and Figure 1 construction in `Manuscript.tex` (`arXiv:2405.07056v2`,
published in *SIAM Journal on Matrix Analysis and Applications*, 2025) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), entirely isolated inside
`namespace Papers.arxiv_2405_07056`.

- **Empirical numerical experiment (Figure 2, Section 4.4 of `Manuscript.tex`)**: The
  analytical ingredients of Section 4.4—the $\sigma$-reparametrization chain rule, $\delta > 0$
  desingularization (`degenerateKer_add_const_eq_bot`), positivity preservation under explicit Euler
  steps (`eulerEdgeStep`, `eulerNodeStep`), and residual vanishing characterization
  (`eigenpairResidual_eq_zero_iff`)—are formalized theorem-by-theorem in `FlowAndDuality.lean`.
  The empirical LAPACK/21×21 grid simulation plots in Figure 2 (whose figure PDFs are absent from
  the source bundle) are out of scope.
- **Confirmed statement discrepancies**: Three statement discrepancies in the source text are
  documented, demonstrated with compiling Lean counterexamples on genuine Dirichlet graphs, and
  proved in sharp repaired form (see [Formalization Notes](#formalization-notes)):
  1. Sign typo in the optimal node-energy value (Theorem 4.10 in Section 4.3 of `Manuscript.tex`:
     $\lambda_{[p,p],1}^{2/p}$ vs. $\lambda_{[p,p],1}^{-2/p}$).
  2. Iterated max-min vs. simultaneous global saddle point wording for $\mathcal{E}_{p,1}$
     (Theorem 4.2, `Manuscript.tex:532-541`, and its proof in Section 4.3).
  3. Omission of the minimal-index / simplicity hypothesis in the linear and nonlinear Morse-index
     formulas (Lemma 3.2, `Manuscript.tex:392-400`, and Proposition 3.4, `Manuscript.tex:440-449`).

## Conventions

- **Zero-based eigenvalue indexing**: While the paper indexes generalized and variational eigenvalues
  $1$-based as $k \in \{1, \dots, N\}$, the Lean formalization uses zero-based `k : ℕ`
  (`0 ≤ k < N`), matching Mathlib's `LinearMap.BilinForm.courantFischer` and `Fin N`. Thus
  paper $k = 1$ (first eigenpair) corresponds to `k = 0`, and paper Morse indices $(k - 1, N - k)$
  for a simple $k$-th eigenvalue correspond to `(k₀, N - (k₀ + 1))`.
- **Extended-real spectral functionals**: At degenerate edge/node measures $(\mu, \nu)$ where
  $\lambda_{(\mu,\nu),k} = 0$ or $k \ge \dim((\ker \Delta_\mu \cap \ker \mathrm{diag}(\nu))^\perp)$
  (or $\sigma_k = 1$), `weightedEigenvalueEReal`, `lyapEdgeEReal`, `energyFunctionalEReal`,
  `edgeWeightedEigenvalueEReal`, and `edgeSpectralEnergyEReal` take the extended value
  `⊤ : EReal` (`(0)⁻¹ = ∞`), matching the paper's `[0, +∞]` convention.

## Section-to-Module Mapping

| Paper Section / Topic | Source Reference (`Manuscript.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| §2 Domains, Incidence, $p$-Rayleigh, Norms & Measures | `Manuscript.tex` §2 (`201–278`), §3 (`324–375`), §4 (`518–520`) | `Defs.lean` | `InternalNode`, `extendZero`, `orientedIncidenceMatrix`, `pRayleigh`, `IsDirichletConnected`, `edgeMass`, `nodeMass` |
| §2 $p$-Laplace Operator & First-Variation Critical Points | `Manuscript.tex` §2 (`245–281`, Definition 2.2, Eq. (2.2)) | `PLaplacian.lean` | `pLaplacian`, `IsPLaplacianEigenpair`, `hasFDerivAt_pRayleigh`, `pRayleigh_critical_iff_isPLaplacianEigenpair` |
| §2 & Appendix Comparison Principle & First Eigenpair | `Manuscript.tex` §2 (`284–291`, Theorem 2.3), Appendix (Lemma A.1) | `FirstEigenpair.lean` | `pLaplacian_comparison`, `first_pLaplacianEigenpair_characterization`, `firstPLaplacianEigenvalue`, `firstPLaplacianEigenfunction` |
| §3 Constrained Weighted Laplacian Equivalence | `Manuscript.tex` §3 (`322–348`, Eqs. (3.1)–(3.2)) | `WeightedLaplacian.lean` | `weightedLaplacian`, `IsWeightedLaplacianEigenpair`, `inducedEdgeMeasure`, `inducedNodeWeight`, `isPLaplacianEigenpair_iff_constrained_weightedLaplacian` |
| §3 Degenerate Pencil Spectrum & Courant–Fischer | `Manuscript.tex` §3 (`350–389`, Definition 3.1) | `WeightedSpectrum.lean` | `degenerateKer`, `wellDefinedSubspace`, `weightedEigenvalue`, `weightedMultiplicity`, `exists_simultaneous_spectral_basis` |
| §4.1 Ground-State Positivity & Support-Graph Simplicity | `Manuscript.tex` §4.1 (Remark 4.5, Corollary 4.6) | `WeightedGroundState.lean` | `weightedEigenvalue_zero_eq_of_pos_eigenpair`, `supportGraph`, `first_weightedEigenpair_of_isDirichletConnected_supportGraph` |
| §3 & Appendix Linear & $p$-Rayleigh Morse Index | `Manuscript.tex` §3 (`392–470`, Lemma 3.2, Definition 3.3, Proposition 3.4, Eq. (3.3)), Appendix | `MorseIndex.lean` | `morseIndex_weightedRayleigh_of_minimal_index`, `morseIndex_pRayleigh_of_minimal_index`, `morseIndex_pRayleigh_of_simple`, `exists_fin_four_nonminimal_index_morseIndex_ne` |
| §4.1, §4.3 & Appendix Weighted $[p,2]$-Laplacian & $C^1$ Sensitivity | `Manuscript.tex` §4.1 (Eq. (4.4), Theorem 4.4), §4.3 (Lemma 4.9), Appendix | `P2Laplacian.lean` | `p2Rayleigh`, `IsP2LaplacianEigenpair`, `firstP2Eigenvalue`, `firstP2Eigenpair_spec`, `hasFDerivWithinAt_firstP2Eigenvalue`, `hasFDerivAt_firstP2Eigenvalue_of_pos` |
| §§4.1.1–4.2 Edge Energy $\mathcal{L}_{1,E}$ & Unique Minimizer | `Manuscript.tex` §§4.1.1–4.2 (Theorem 4.7) | `P2Energy.lean` | `inducedP2EdgeMeasure`, `lyapEdge`, `optP2EdgeMeasure`, `strictConvexOn_lyapEdge`, `thm_p2_lyap_minimizer` |
| §4 Spectral Energy & Pencil Eigenvalue Continuity | `Manuscript.tex` §4 (`499–521`, Eq. (4.1)), §4.2 (Theorem 4.8) | `SpectralContinuity.lean` | `energyFunctional`, `energyFunctionalEReal`, `p2EnergyFunctional`, `continuousAt_weightedEigenvalue` |
| §4 Kato Differentiability Equivalence & Derivative Formula | `Manuscript.tex` §4 (Lemma 4.3), Appendix | `KatoDifferentiability.lean` | `eigFormCLM`, `hasStrictFDerivAt_inv_weightedEigenvalue_of_simple`, `differentiableWithinAt_energyFunctional_iff_simple` |
| §4 & §4.2 Smooth Saddle Points & $[p,2]$ Smooth Minimizers | `Manuscript.tex` §4 (`524–526`, Theorem 4.1, Eqs. (4.2)–(4.3)), §4.2 (Theorem 4.8) | `SmoothSaddle.lean` | `smooth_saddle_point_isPLaplacianEigenpair`, `inducedMeasures_eq_smul_of_smooth_saddle`, `smooth_minimizer_p2EnergyFunctional_isP2LaplacianEigenpair` |
| §4 Figure 1 Bridge-Vanishing Non-Differentiability Example | `Manuscript.tex` §4 (Figure 1) | `FigureOne.lean` | `figOneGraph`, `figOneBoundary`, `figOne_non_simple_first_eigenvalue` |
| §4.3 Node Energy $\mathcal{L}_{1,V}$ & Unique Critical Point | `Manuscript.tex` §4.3 (Theorem 4.10) | `FirstEigenpairEnergy.lean` | `lyapNode`, `optNodeWeight`, `firstP2Eigenpair_optNodeWeight`, `lyapNode_le_and_lt_of_ne`, `lyapNode_critical_iff`, `thm_1st_pp_characterization_as_crtcl_point` |
| §4 & §4.3 First-Eigenpair Max-Min Theorem & Morse Corollary | `Manuscript.tex` §4 (`524–541`, Theorems 4.1–4.2), §4.3 | `FirstEigenpairSaddle.lean` | `optEdgeWeight`, `thm_saddle_point_1st_pp_eigenpair`, `smooth_saddle_point_morseIndex` |
| Discrepancy Counterexamples & Intended-Domain Sanity Checks | `Manuscript.tex` §3 (`392–400, 440–449`, Lemma 3.2, Proposition 3.4), §4 (`532–541`, Theorem 4.2), §4.3 (Theorem 4.10) | `SaddleErrata.lean` | `exists_fin_two_lyapNode_neg_exp_counterexample`, `exists_fin_three_thm42_not_isSaddlePointOn`, `figOne_morseIndex_nonminimal_counterexample`, `exists_fin_three_p3_first_eigenpair_saddle_witness`, `exists_fin_two_smooth_saddle_morse_witness` |
| §4.4 & §5.1–5.4 $\sigma$-Flow, Euler Positivity & Node–Edge Duality | `Manuscript.tex` §4.4, §§5.1–5.4 | `FlowAndDuality.lean` | `sigmaEdgeMap`, `sigmaNodeMap`, `eulerEdgeStep`, `eulerNodeStep`, `eigenpairResidual_eq_zero_iff`, `edgeQRayleigh`, `IsEdgeQEigenpair`, `edgeQEigenpair_of_pLaplacianEigenpair`, `isEdgeQEigenpair_iff_constrained_edgeWeightedEigenpair`, `edgeQEigenpair_of_edgeKKT` |
| §5.5 Edge Generalized Pencil, Courant–Fischer & Continuity | `Manuscript.tex` §5.5 | `EdgeSpectralEnergy.lean` | `edgeGradBilin`, `weightedArcBilin`, `edgeDegenerateKer`, `edgeWellDefinedSubspace`, `edgeWeightedEigenvalue`, `edgeWeightedEigenvalueEReal`, `edgeSpectralEnergy`, `edgeSpectralEnergyEReal`, `exists_edge_simultaneous_spectral_basis`, `continuousAt_edgeWeightedEigenvalue` |
| §5.5 Edge Kato Equivalence & Saddle-Point Correspondence | `Manuscript.tex` §5.5 | `EdgeKatoSaddle.lean` | `edgeEigFormCLM`, `hasStrictFDerivAt_inv_edgeWeightedEigenvalue_of_simple`, `differentiableWithinAt_edgeSpectralEnergy_iff_simple`, `edgeQEigenpair_of_saddle_edgeSpectralEnergy`, `pLaplacianEigenpair_of_saddle_edgeSpectralEnergy`, `exists_fin_two_edgeSpectralEnergy_saddle_witness` |

## Formalization Notes

This note documents three mathematical statement discrepancies identified during the Lean 4
formalization of Piero Deidda, Nicola Segala, and Mario Putti, *"Graph $p$-Laplacian Eigenpairs
as Saddle Points of a Family of Spectral Energy Functions"* (`arXiv:2405.07056v2`, DOI
`10.1137/24m1664769`; source file `Manuscript.tex`). Each item
includes a compiling counterexample on a finite Dirichlet graph satisfying all standing assumptions
of the paper, together with the repaired statement proved in the Lean development.

### 1. Exponent Sign in Optimal Node Energy (Theorem 4.10)

- **Location**: Theorem 4.10 in Section 4.3 of `Manuscript.tex`.
- **Discrepancy**: The statement of Theorem 4.10 prints
  $$\mathcal{L}_{1,V}(\nu^*) = \lambda_{[p,p],1}^{2/p},$$
  whereas the paper's own proof in Section 4.3 computes
  $$\max_{\nu \in \mathcal{M}^+(V \setminus B)} \mathcal{L}_{1,V}(\nu) = \lambda_{[p,p],1}^{-2/p}.$$
  Checking homogeneity in $\omega$ and $\nu$ confirms the negative exponent $-2/p$: scaling $\omega$
  by $c > 0$ multiplies $\lambda_{[p,p],1}$ by $c^p$, while $\mathcal{L}_{1,V}(\nu^*) \propto
  \lambda_{[p,2,\nu^*],1}^{-1/(p-1)} \propto c^{-2}$.
- **Lean counterexample**: `exists_fin_two_lyapNode_neg_exp_counterexample` in
  `Papers/arxiv_2405_07056/SaddleErrata.lean` constructs the two-vertex complete graph $K_2$
  (`Fin 2`) with boundary $B = \{0\}$, edge weight $\omega = 2$, and $p = 3$. Then
  $\lambda_{[3,3],1} = 2^3 = 8$, and $\mathcal{L}_{1,V}(\nu^*) = 8^{-2/3} = 1/4 \neq 4 = 8^{2/3}$.
- **Repaired theorem**: `firstP2Eigenpair_optNodeWeight` and
  `thm_1st_pp_characterization_as_crtcl_point` in
  `Papers/arxiv_2405_07056/FirstEigenpairEnergy.lean` state and prove
  `lyapNode G B ω p (optNodeWeight G B ω p) = (firstPLaplacianEigenvalue G B ω p) ^ (-2 / p)`.

### 2. Iterated Max-Min vs. Simultaneous Saddle Point for $\mathcal{E}_{p,1}$ (Theorem 4.2)

- **Location**: Theorem 4.2 (`Manuscript.tex:532-541`) and its proof in Section 4.3 of `Manuscript.tex`.
- **Discrepancy**: Theorem 4.2 describes $(\mu^*, \nu^*) = \arg\max_\nu \arg\min_\mu
  \mathcal{E}_{p,1}(\mu, \nu)$ as the unique saddle point of $\mathcal{E}_{p,1}$. However,
  an iterated max-min pair $(\mu^*, \nu^*)$ (where $\mu^* = \bar{\mu}_{\nu^*}$ minimizes
  $\mu \mapsto \mathcal{E}_{p,1}(\mu, \nu^*)$ and $\nu^*$ maximizes the reduced envelope
  $\nu \mapsto \inf_\mu \mathcal{E}_{p,1}(\mu, \nu) = \mathcal{L}_{1,V}(\nu)$) need not satisfy the
  simultaneous Nash/saddle upper inequality $\mathcal{E}_{p,1}(\mu^*, \nu) \le
  \mathcal{E}_{p,1}(\mu^*, \nu^*)$ for all $\nu \in \mathcal{M}^+(V \setminus B) \setminus \{0\}$.
  Equivalently, Sion's minimax equality $\max_\nu \min_\mu = \min_\mu \max_\nu$ fails in general
  because $\nu \mapsto \lambda_{(\mu, \nu), 0}^{-1}$ is convex rather than concave in $\nu$ on the
  Rayleigh ratio $\langle \Delta_\mu f, f \rangle / \langle \nu f, f \rangle$.
- **Lean counterexample**: `exists_fin_three_thm42_not_isSaddlePointOn` in
  `Papers/arxiv_2405_07056/SaddleErrata.lean` constructs the triangle $K_3$ (`Fin 3`) with boundary
  $B = \{0\}$, edge weight $\omega = 1$, and $p = 3$. By symmetry between the two internal nodes
  $1$ and $2$, $f_1(1) = f_1(2)$ and the optimal edge measure $\mu^*$ vanishes on edge $\{1, 2\}$.
  Perturbing $\nu^*(2)$ to $\frac{1}{2}\nu^*(2)$ while keeping $\nu'(1) = \nu^*(1)$ satisfies
  $\lambda_{(\mu^*, \nu'), 0} \le \lambda_{(\mu^*, \nu^*), 0}$ (tested on the indicator of node $1$)
  while strictly lowering $M_{V,3}(\nu') < M_{V,3}(\nu^*)$, so
  $$\mathcal{E}_{3,1}(\mu^*, \nu') > \mathcal{E}_{3,1}(\mu^*, \nu^*)$$
  and `¬ IsSaddlePointOn ... (optEdgeWeight G B ω p) (optNodeWeight G B ω p)`.
- **Repaired theorem**: `thm_saddle_point_1st_pp_eigenpair` in
  `Papers/arxiv_2405_07056/FirstEigenpairSaddle.lean` states the exact iterated max-min
  characterization actually proved in Section 4.3 of `Manuscript.tex`: for every nonzero nonnegative $\nu$,
  $\bar{\mu}_\nu$ is the unique global minimizer of $\mu \mapsto \mathcal{E}_{p,1}(\mu, \nu)$
  with minimum value $\mathcal{L}_{1,V}(\nu)$, and $\nu^*$ is the unique strict global maximizer
  of $\nu \mapsto \inf_\mu \mathcal{E}_{p,1}(\mu, \nu) = \mathcal{L}_{1,V}(\nu)$ with optimal
  value $\lambda_{[p,p],1}^{-2/p}$.

### 3. Minimal-Index / Simplicity Hypothesis in Morse-Index Formulas (Lemma 3.2 and Proposition 3.4)

- **Location**: Lemma 3.2 (`Manuscript.tex:392-400`) and Proposition 3.4
  (`Manuscript.tex:440-449`), together with the Appendix proof in `Manuscript.tex`.
- **Discrepancy**: Both results assume $(\lambda_{(\mu,\nu),k}, f_{(\mu,\nu),k})$ is a $k$-th
  eigenpair of multiplicity $m$ and conclude $\mathcal{MI}_f(\mathcal{R}_{2,\mu,\nu}) = k - 1$ and
  $\mathcal{MI}_f(-\mathcal{R}_{2,\mu,\nu}) = N - k - m + 1$ (likewise for $\pm \mathcal{R}_p$).
  In the Appendix proof, however, the eigenvalues are ordered so that
  $f_1, \dots, f_{k-1}$ have strictly smaller eigenvalues $\lambda_i < \lambda_k$ and
  $f_k, \dots, f_{k+m-1}$ have eigenvalue $\lambda_k$. This requires $k$ to be the **minimal**
  (1-based) index at which the eigenvalue $\lambda_k$ first appears (automatic when $m = 1$). When
  $m \ge 2$ and $k$ is not minimal in the eigenvalue block, $k - 1$ counts repeated copies of
  $\lambda_k$ itself as strictly negative Hessian directions.
- **Lean counterexamples**:
  - Linear case: `exists_fin_four_nonminimal_index_morseIndex_ne` in
    `Papers/arxiv_2405_07056/MorseIndex.lean` constructs $K_4$ (`Fin 4`) with $B = \{0\}$,
    $\omega = 1$, $\mu = 1$, $\nu = 1$ ($N = 3$ internal nodes, eigenvalues $1, 4, 4$ in 0-based
    indexing). At the non-minimal 0-based index $k_0 = 2$ ($\lambda_2 = 4$, $m = 2$),
    `morseIndex (weightedRayleigh) f = 1 ≠ 2` and `morseIndex (-weightedRayleigh) f = 0 ≠ 3 - 2 - 2`.
  - Nonlinear $p$-Laplacian case: `figOne_morseIndex_nonminimal_counterexample` in
    `Papers/arxiv_2405_07056/SaddleErrata.lean` uses the Figure 1 graph `figOneGraph` (`Fin 8`,
    $B = \{0, 7\}$, $\omega = 1$, $p = 3$, $N = 6$) at its first $p$-Laplacian eigenfunction $f_1$:
    vanishing of $\mu_{f_1}$ on the central bridge forces $m \ge 2$ and $\lambda_1 = \lambda_0$, so at
    0-based $k_0 = 1$, `morseIndex (pRayleigh) f₁ = 0 ≠ 1` and
    `morseIndex (-pRayleigh) f₁ = 6 - m ≠ 6 - 1 - m`.
- **Repaired theorems**: `morseIndex_weightedRayleigh_of_minimal_index` and
  `morseIndex_pRayleigh_of_minimal_index` in `Papers/arxiv_2405_07056/MorseIndex.lean` add the
  minimal-index hypothesis `∀ j < k₀, weightedEigenvalue ... j < lam`, alongside the exact-count
  versions `morseIndex_weightedRayleigh_eq_count` / `morseIndex_neg_weightedRayleigh_eq_count` and
  the simple-eigenvalue corollaries `morseIndex_weightedRayleigh_of_simple` /
  `morseIndex_pRayleigh_of_simple` (which cover the smooth-saddle application in
  `smooth_saddle_point_morseIndex`).
