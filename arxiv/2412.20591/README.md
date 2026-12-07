# Formalization of `arXiv:2412.20591v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Patrick Erik Bradley, *Local ultrametric approximation of graph distance based Laplacian diffusion* (`arXiv:2412.20591v1`, submitted 2024-12-29, `locUltraGraphs.tex`).

## Source & Attribution

- **Title**: *Local ultrametric approximation of graph distance based Laplacian diffusion*
- **Author(s)**: Patrick Erik Bradley
- **Copyright**: Copyright © 2024 Patrick Erik Bradley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20591 (`arXiv:2412.20591v1`, `arXiv:2412.20591`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 2.8 (`Papers.arxiv_2412_20591.SufficientUltrametricConditionConjecture`) and Remark 3.6 (`Papers.arxiv_2412_20591.NonSingletonOptimalClusteringConjecture`) are formalized faithfully as named `Prop` predicates rather than kernel axioms.

## Scope & Formalization Notes

- **Zero `sorry`s & unconditional proofs**: Every theorem in `Papers.arxiv_2412_20591` is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Discrepancies & repairs**: Seven local statement, sign, or proof-step discrepancies in `locUltraGraphs.tex` are accompanied by formal Lean counterexamples and repaired theorems documented in [Formalization Notes](#formalization-notes).
- **Canonical carriers**: Graph weighted shortest-path distances reuse `PaperLib.Combinatorics.WeightedGraph.Metric`, ultrametric tree-boundary equity measures and Khrennikov–Kozyrev wavelet Hilbert bases reuse `PaperLib.Topology.MichonTree.Wavelet`, Frobenius matrix norms and Hermitian eigenvalue tools reuse `TauCeti.Analysis.Matrix.Frobenius` and `TauCeti.Analysis.Matrix.Eigenvalues.Basic`, Courant–Fischer eigenvalue monotonicity reuses `TauCeti.Analysis.InnerProductSpace.CourantFischer`, and $L^2(Z, \nu)$ spaces and Gaussian hypergeometric series reuse Mathlib.

## Module Map

All declarations live inside `namespace Papers.arxiv_2412_20591` and are exported via [`Papers/arxiv_2412_20591.lean`](Papers/arxiv_2412_20591/).

| Module | Source sections & items | Key declarations |
| :--- | :--- | :--- |
| [`HypergeometricCoefficients.lean`](Papers/arxiv_2412_20591/HypergeometricCoefficients.lean) | Subsec. 2.1: Lemmas 2.3–2.5, Cor. 2.6 | `perturbationCoeff`, `schroederCoeff`, `hypergeoB_eq_choose_ordinaryHypergeometric`, `hypergeoB_eq_gamma_ordinaryHypergeometric`, `schroederCoeff_pred_eq_neg_paperLemma23Rhs`, `tendsto_abs_hypergeoB_zero`, `perturbationCoeff_le_six_pow` |
| [`SubdominantUltrametric.lean`](Papers/arxiv_2412_20591/SubdominantUltrametric.lean) | Intro & Subsec. 2.2: `δ`, shared MST, `τ`, Eq. (6) | `subdominantUltrametric`, `le_subdominantUltrametric_of_ultrametric`, `IsMinSpanningTree`, `exists_shared_mst_weightedDist`, `dominantAugmentationFactor`, `distPowerLaplacian`, `ultrametricPowerLaplacian`, `rescaledUltrametricLaplacian`, `graphDistLaplacian_ascEigenvalues_mem_Icc` |
| [`MatrixPerturbation.lean`](Papers/arxiv_2412_20591/MatrixPerturbation.lean) | Sec. 2 & Subsec. 2.1: Eqs. (1)–(2), Prop. 2.1, Cor. 2.2 | `affineLinearPencil`, `IsPositivePerturbation`, `minSpectralGap`, `bamiehV`, `bamiehLambda`, `frobenius_norm_bamiehV_le`, `frobenius_norm_bamiehLambda_succ_le`, `smallestPosEntry_counterexample_bamiehV_one` |
| [`EigenpairErrorBounds.lean`](Papers/arxiv_2412_20591/EigenpairErrorBounds.lean) | Subsec. 2.1: Thm. 2.7 | `bamieh_recurrence_eq`, `bamieh_eigenpair_explicit_error_bound`, `bamieh_eigenpair_error_bound`, `sorted_eigenvalue_error_bound`, `repeated_eigenvalue_eigenvector_counterexample` |
| [`VietorisRipsPartition.lean`](Papers/arxiv_2412_20591/VietorisRipsPartition.lean) | Intro, Subsec. 2.1, Subsec. 3.1: `Γ_ε`, `H_ε`, `Φ(ε)`, Betti genera | `vietorisRipsGraph`, `VrCluster`, `vr_reachable_iff_mst_edgeThreshold_reachable`, `quotientGraph`, `localUltrametric`, `parisiOperator`, `phiObjective`, `quotientBettiGenus`, `IsOptimalAugmentationGenus`, `IsOptimalMumfordCurveGenus` |
| [`ThresholdOptimization.lean`](Papers/arxiv_2412_20591/ThresholdOptimization.lean) | Subsec. 2.1–3.1: Conj. 2.8, Def. 2.9, Rem. 3.1, Alg. 3.4, Thm. 3.5, Rem. 3.6 | `SufficientUltrametricConditionConjecture`, `IsMinimisingVietorisRipsGraph`, `phiObjective_eq_zero_iff_of_ultrametric`, `treeThresholds`, `literalAlg34Output`, `mstMinimiserOutput`, `treeThresholds_length_le`, `phiObjective_le_of_mem_mstMinimiserOutput`, `NonSingletonOptimalClusteringConjecture` |
| [`ExampleFigureOne.lean`](Papers/arxiv_2412_20591/ExampleFigureOne.lean) | Subsec. 3.1: Example 3.2 & Fig. 1 | `figureOneGraph`, `figureOneWeight`, `figureOneTree`, `figureOne_H1_quotientWeights`, `phiObjective_figureOne_one`, `phiObjective_figureOne_three_halves`, `phiObjective_figureOne_two`, `figureOne_three_halves_optimal` |
| [`Alg34Counterexample.lean`](Papers/arxiv_2412_20591/Alg34Counterexample.lean) | Subsec. 3.1: Alg. 3.4 counterexample | `alg34CounterexampleGraph`, `alg34CounterexampleWeight`, `alg34CounterexampleTree`, `treeThresholds_alg34CounterexampleTree`, `phiObjective_alg34Counterexample_ten`, `phiObjective_alg34Counterexample_two`, `phiObjective_alg34Counterexample_one`, `literalAlg34Output_not_minimiser` |
| [`PatchWaveletBasis.lean`](Papers/arxiv_2412_20591/PatchWaveletBasis.lean) | Subsec. 3.2: disjoint-union ultrametric patches, unified operator & `HilbertBasis` gluing | `clusterExtensionMeasure`, `locallyUltrametricExtensionDist`, `locallyUltrametricOp`, `patchClusterEmbed`, `patchClusterSubspace`, `patchWaveletFun`, `patchWaveletLp`, `orthonormal_patchWaveletLp`, `hilbertBasis_of_patchCluster_orthonormal`, `locallyUltrametricOp_clusterConst_eq`, `locallyUltrametricOp_patchWavelet_eq_of_equity` |
| [`UltrametricWavelets.lean`](Papers/arxiv_2412_20591/UltrametricWavelets.lean) | Subsec. 3.2: tree wavelet dimension, Thm. 3.7 | `sum_internal_treeChildren_sub_one_eq_leaves_sub_one`, `locallyUltrametricHepsOp`, `ultrametricExtensionOp`, `ultrametricWaveletLp`, `ultrametricExtensionOp_wavelet_eigenvalue_eq`, `locallyUltrametricSpectrum_decomp`, `locallyUltrametricSpectrum_decomp_of_ballOf`, `locallyUltrametricSpectrum_nonvacuity` |
| [`HaarLikeWavelets.lean`](Papers/arxiv_2412_20591/HaarLikeWavelets.lean) | Subsec. 3.2: Cor. 3.8 finite Haar-like eigenbasis & `L_ε` `HilbertBasis` | `weightedParisiOp`, `haarLikeWavelet_eigenvalue_eq`, `haarLikeWavelet_eigenvalue_eq_of_equity`, `sum_ultraDiscChildren_sub_one_eq_card_sub_one`, `haarLikeBasisFun`, `haarLikeBasis_orthonormal`, `haarLikeBasis_expand`, `weightedParisiOp_haarLikeWavelet_of_equity`, `subdominantExtensionOp`, `corollary38_subdominant_spectrum_hilbertBasis`, `corollary38_nonvacuity` |
| [`HeatEquationError.lean`](Papers/arxiv_2412_20591/HeatEquationError.lean) | Subsec. 3.2: Eqs. (7)–(9), Thm. 3.9 | `cauchySolution`, `hasDerivAt_cauchySolution`, `psiErrorFactor`, `theorem39_exponential_decay_bound`, `tendsto_norm_cauchySolution_sub_zero`, `theorem39_quotient_exponential_decay_bound`, `theorem39_graph_exponential_decay_bound`, `theorem39_nonvacuity_witness`, `unitary_l1_norm_counterexample`, `norm_cauchySolution_sub_le_eigenpair`, `cauchySolution_sub_norm_le_psi`, `norm_cauchySolution_sub_le_duhamel` |

## Formalization Notes

All entries below refer to compiled LaTeX in `locUltraGraphs.tex` (`arXiv:2412.20591v1`, submitted 2024-12-29). Each discrepancy is accompanied by a proved counterexample and a repaired theorem inside `namespace Papers.arxiv_2412_20591` under standard Lean axioms.

### 1. Definition of `d_min` before Proposition 2.1 (`locUltraGraphs.tex:404`)

- **Compiled statement**: Line 404 describes $d_{\min}$ as "the smallest positive entry of the adjacency matrix $A_0$", whereas Definition 2.9 (`locUltraGraphs.tex:789`) and Bamieh's off-diagonal reciprocal matrix $\Pi^{\dagger 0}$ (`locUltraGraphs.tex:305–311`, Eq. (2) at line 392) require the minimal nontrivial spectral distance $d_{\min} = \min\{\lvert\lambda_{0i} - \lambda_{0j}\rvert : \lambda_{0i} \neq \lambda_{0j}\}$.
- **Counterexample**: `Papers.arxiv_2412_20591.smallestPosEntry_counterexample_bamiehV_one` (`MatrixPerturbation.lean`) constructs a $3 \times 3$ symmetric weighted triangle adjacency matrix $A_0$ whose smallest positive entry is $1$ (with simple rational spectrum) and a nonzero positive-semidefinite perturbation $A_1$ such that $c(1) \cdot 1^{-1} \cdot \lVert A_1\rVert_F < \lVert V_1\rVert_F$.
- **Repair**: `Papers.arxiv_2412_20591.frobenius_norm_bamiehV_le` and `Papers.arxiv_2412_20591.frobenius_norm_bamiehLambda_succ_le` prove Proposition 2.1 and Corollary 2.2 using `minSpectralGap lam₀` (`hermitianMinSpectralGap`).

### 2. Hypergeometric coefficient formula in Lemma 2.3 (`locUltraGraphs.tex:467–477`)

- **Compiled statement**: Lemma 2.3 writes
  $$c(m) = \frac{(-1)^m \cdot 6^m}{2} \cdot \frac{\sqrt{\pi} \cdot {}_2F_1(\frac{1-m}{2}, -\frac{m}{2}; \frac{3}{2}-m; \frac{1}{9})}{2\,\Gamma(\frac{3}{2}-m)\,\Gamma(m+1)} \qquad (m \ge 3).$$
- **Discrepancy**: Three shifts occur in the generating-function derivation:
  1. The perturbation sequence $c(k)$ in Proposition 2.1 (`1, 1, 3, 10, ...`) starts its quadratic recurrence at $k \ge 2$ (`c(1) = 1`), whereas $C(x)^2 + (x - 1) C(x) + x = 0$ holds for the generating series $C(x) = \sum_{k \ge 0} \tilde{c}(k)\,x^{k+1}$ of the large Schröder numbers $\tilde{c}(k)$ (`1, 2, 6, 22, ...`), where the recurrence already applies at $k = 1$ and $c(k) \le \tilde{c}(k)$ holds pointwise.
  2. Taking the root $C(x) = \frac{1 - x - \sqrt{x^2 - 6x + 1}}{2}$ (so $C(0) = 0$) introduces an overall minus sign on the $x^m$ term for $m \ge 2$.
  3. Because $C(x)$ has exponent $x^{k+1}$, the coefficient of $x^m$ is $\tilde{c}(m - 1)$ rather than $\tilde{c}(m)$.
- **Counterexamples**: At $m = 3$, the printed formula (`paperLemma23Rhs 3`) evaluates to $-6$, whereas $c(3) = 10$ (`perturbationCoeff_three_ne_paperLemma23Rhs`) and $\tilde{c}(3) = 22$ (`schroederCoeff_three_ne_paperLemma23Rhs`).
- **Repair**: `Papers.arxiv_2412_20591.schroederCoeff_pred_eq_neg_paperLemma23Rhs` and `Papers.arxiv_2412_20591.schroederCoeff_pred_eq_neg_paperLemma23Rhs_of_three_le` (`HypergeometricCoefficients.lean`) prove $\tilde{c}(m - 1) = -\mathrm{paperLemma23Rhs}(m)$ for all $m \ge 2$, which implies the same $6^k$ exponential growth bound used in Corollary 2.6 and Theorem 2.7 (`perturbationCoeff_le_six_pow`).

### 3. Simple-spectrum requirement in Theorem 2.7 (`locUltraGraphs.tex:715–736`)

- **Compiled statement**: Theorem 2.7 states eigenvector convergence $\lVert v(1) - v_0\rVert_2 \le C_v \lVert A_1\rVert_F (1 + \lVert A_1\rVert_F / (d_{\min}/6))^{-1}$ for an affine-linear positive perturbation $A(t) = A_0 + t A_1$ without explicitly requiring $A_0$ to have simple eigenvalues.
- **Counterexample**: `Papers.arxiv_2412_20591.repeated_eigenvalue_eigenvector_counterexample` (`EigenpairErrorBounds.lean`) constructs $A_0 = \mathrm{diag}(0, 1, 1)$ ($d_{\min} = 1$) and shows that for every orthonormal eigenbasis $V_0$ of $A_0$ and every $C_v > 0$, arbitrarily small positive-definite perturbations $A_1$ ($\lVert A_1\rVert_F < 1/6$) rotate the repeated eigenspace by $\pi/4$ so that every unit eigenvector of $A_0 + A_1$ remains at distance $> 1/2$ from a column of $V_0$, violating the linear-in-$\lVert A_1\rVert_F$ bound.
- **Repair**: `Papers.arxiv_2412_20591.bamieh_eigenpair_explicit_error_bound` and `Papers.arxiv_2412_20591.bamieh_eigenpair_error_bound` prove Theorem 2.7 under explicit simple-spectrum hypothesis `Function.Injective lam₀`, while `Papers.arxiv_2412_20591.sorted_eigenvalue_error_bound` proves the unconditional Weyl sorted-eigenvalue bound $\lvert\lambda_k(A_0 + A_1) - \lambda_k(A_0)\rvert \le \lVert A_1\rVert_F$ for arbitrary Hermitian matrices without simple spectrum.

### 4. Rescaled ultrametric Laplacian `L'` in Subsection 2.2 (`locUltraGraphs.tex:809`)

- **Compiled statement**: Line 809 prints $(L' f)(v) = \sum_{w \in V} \tau^{-\alpha} (L f)(v)$ with an extraneous outer summation over $w \in V$ on an expression independent of $w$ (which would introduce an extra factor of $\lvert V\rvert$).
- **Repair**: Using the unsummed scalar multiple $L' = \tau^{-\alpha} L$ (`Papers.arxiv_2412_20591.rescaledUltrametricLaplacian` in `SubdominantUltrametric.lean`), Courant–Fischer monotonicity yields the spectral interval Eq. (6) (`locUltraGraphs.tex:823`) formalized in `Papers.arxiv_2412_20591.distPowerLaplacian_ascEigenvalues_mem_Icc` and `Papers.arxiv_2412_20591.graphDistLaplacian_ascEigenvalues_mem_Icc`.

### 5. Objective evaluations in Example 3.2 and Figure 1 (`locUltraGraphs.tex:894–901`)

- **Compiled statement**: For the 6-vertex weighted graph in Figure 1, Example 3.2 prints $\Phi(1) = 2\frac{1}{4}$, $\Phi(1.5) = 845$, $\Phi(2) = 493.8$, and concludes that $\epsilon = 1.5$ is not a minimizer because $\Phi(1)$ and $\Phi(2)$ are smaller.
- **Discrepancy and verification**: In `ExampleFigureOne.lean`, `phiObjective_figureOne_one` confirms $\Phi(1) = 9/4$ and `figureOne_H1_quotientWeights` confirms the printed quotient graph $H_1$, whereas exact rational evaluation yields $\Phi(3/2) = 13/9$ (`phiObjective_figureOne_three_halves`, with $H_{3/2}$ a 2-cluster graph of $\tau_H = 1$ and cluster factors $\tau_{\{a,b,c\}} = 4/3$, $\tau_{\{d,e,f\}} = 2$) and $\Phi(2) = 65/16$ (`phiObjective_figureOne_two`, since the subdominant ultrametric of the connected graph has $\tau = 11/4$, not $100/4.5 = 200/9$ — the edge $c$–$f$ of weight $100$ has graph distance $11/2$ and subdominant ultrametric distance $2$). Thus `figureOne_three_halves_optimal` proves $\Phi(3/2) = 13/9 < \Phi(1) = 9/4 < \Phi(2) = 65/16$ and $\epsilon = 3/2$ is the unique global minimizer over all $\epsilon \ge 0$.

### 6. Step-comparison rule in Algorithm 3.4 and Theorem 3.5 (`locUltraGraphs.tex:927–939`)

- **Compiled statement**: Step 4 of Algorithm 3.4 (line 927) compares $\Phi(\epsilon_{k+1})$ only against the immediately preceding threshold value $\Phi(\epsilon_k)$ rather than against the running minimum across steps $0, \dots, k$ (and comments out the edge-exhaustion termination step at line 928).
- **Counterexample**: `Papers.arxiv_2412_20591.literalAlg34Output_not_minimiser` (`Alg34Counterexample.lean`) constructs a 6-vertex connected positively weighted graph `alg34CounterexampleGraph` with MST thresholds `[10, 2, 1]` and exact objective values $\Phi(10) = 2 < \Phi(1) = 3 < \Phi(2) = 13/4$. On this graph, `literalAlg34Output` outputs `{1}` because $\Phi(2) > \Phi(10)$ leaves $S = \{10\}$ intact at step 1 and then $\Phi(1) < \Phi(2)$ replaces $S$ with $\{1\}$ at step 2, missing the global minimizer $10$.
- **Repair**: Tracking the running minimum value of $\Phi$ across `treeThresholds w T` (`Papers.arxiv_2412_20591.mstMinimiserOutput` in `ThresholdOptimization.lean`) terminates in at most $\lvert V\rvert - 1$ steps (`treeThresholds_length_le`) and guarantees global optimality over all $\epsilon \ge 0$ (`phiObjective_le_of_mem_mstMinimiserOutput`).

### 7. Cauchy problems and proof-step repair for Theorem 3.9 (`locUltraGraphs.tex:953, 960, 1124–1253`)

1. **Heat-equation sign (`locUltraGraphs.tex:953, 960, 1083`)**: Displays Eq. (7) and Eq. (8) write $\partial_t u - L_0 u = 0$ and $\partial_t u - H_\epsilon u = 0$ (and Eq. (9) writes $\partial_t u = \overline{A}(\tau) u$), whereas for a positive-semidefinite graph Laplacian $L_0$ the dissipative heat flow is $\partial_t u = -M u$ with matrix-exponential solution $u(t) = e^{-t M} u_0$, matching the decaying exponentials $e^{-\lambda(1) t}$ and $e^{-\lambda_0 t}$ used throughout the proof (`locUltraGraphs.tex:1165, 1190, 1249`) and formalized by `cauchySolution` (`HeatEquationError.lean`).
2. **`ℓ¹` norm of unitary difference (`locUltraGraphs.tex:1217`)**: The proof estimates $\lVert a_A - O a_A\rVert_1 \le \lVert 1 - O\rVert\,\lVert a_A\rVert_1 \le 2\lVert a_A\rVert_1$ by combining the $\ell^1$ vector norm with the $\ell^2$-operator bound $\lVert I - O\rVert_2 \le 2$ for a unitary matrix $O$. In `HeatEquationError.lean`, `unitary_l1_norm_counterexample` exhibits the $4 \times 4$ orthogonal Walsh–Hadamard matrix $-O$ ($O^\top O = I$) and $a = (1, 0, 0, 0)^\top$ ($\lVert a\rVert_1 = 1$), giving $\lVert a - (-O) a\rVert_1 = 3 > 2$.
- **Direct proof of Theorem 3.9**: Theorem 3.9's exponential-decay estimates hold verbatim on connected graph Laplacians with the Theorem 2.7 constants $C_\gamma = 4$ and $C_w = 24 / d_{\min}$: the common zero mode cancels identically (`bamiehEigenvalue_eq_of_mulVec_zero`, `bamiehUnitEigenvector_eq_of_mulVec_zero`), while every nonzero mode satisfies $\Psi_\gamma < d_{\min}/3 < \frac{2}{3} d_{\min} < \lambda_j(1)$ and $\Psi_\gamma < d_{\min} \le \lambda_{0,j}$, giving a direct proof without the $\ell^1$ unitary-change step in `theorem39_exponential_decay_bound`, `theorem39_quotient_exponential_decay_bound`, `theorem39_graph_exponential_decay_bound`, and `tendsto_norm_cauchySolution_sub_zero` (verified non-vacuously by `theorem39_nonvacuity_witness`), alongside the sharper exponentially decaying modal bound `cauchySolution_sub_norm_le_psi` and the unconditional Duhamel bound `norm_cauchySolution_sub_le_duhamel`.
