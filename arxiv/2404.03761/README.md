# Learning Smooth Functions in High Dimensions: From Sparse Polynomials to Deep Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ben Adcock, Simone Brugiapaglia, Nick Dexter, and Sebastian Moraga,
*"Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks"*
(`arXiv:2404.03761v1`).

## Source & Attribution

- **Title**: *Learning smooth functions in high dimensions: from sparse polynomials to deep neural networks*
- **Author(s)**: Ben Adcock, Simone Brugiapaglia, Nick Dexter, Sebastian Moraga
- **Copyright**: Copyright © 2024 Ben Adcock, Simone Brugiapaglia, Nick Dexter, Sebastian Moraga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03761 (`arXiv:2404.03761v1`); arXiv math.NA (2024-04-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage & Scope

- Every formal mathematical definition, construction, lemma, theorem, corollary, and proof-bearing remark in `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`, compiled lines 1–1395) is formalized.
- Expository prose sections (Section 1 introduction/informal overview whose 5 Informal Results summarize the proved Theorems 4.1, 5.2, 6.8, 7.2, and 8.1; Section 3.2 literature review of parametric PDE holomorphy; Section 4.5 finite-dimensional vs. algebraic rate plot Figure 1; Section 6.7 open-problem discussion; and Sections 9.1–9.3, 9.5–9.6 epilogue discussions) contain no extra unformalized theorem statements.

## Formalization Notes

Seven minor local statement discrepancies in `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`) are accompanied by explicit counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired in the formalized statements (along with all downstream results):

1. **Norm subscript in Theorem 4.1 (`adcock-smooth-high-dim-arXiv.tex:581-587`, Section 4.4)**:
   - The printed left-hand side reads $\sigma_s(\bm{c})_{p;\mathcal{V}} \le \|\bm{c} - \bm{c}_S\|_{q;\mathcal{V}}$, whereas for $0 < p < 1 \le q$ the $\ell^p$-quasinorm dominates the $\ell^q$-norm on non-1-sparse tails.
   - `Papers.arxiv_2404_03761.best_s_term_p_subscript_counterexample` (`BestSTerm.lean`) witnesses this on $\mathcal{V} = \mathbb{R}$, $p = 1/2$, $q = 2$, $s = 1$, $b = (1/4, 1/4, 1/4, 0, \dots)$, $f(\bm{y}) = \frac{1}{15}(y_0 + y_1 + y_2)$, and $S = \{\bm{e}_0\}$.
   - `Papers.arxiv_2404_03761.best_s_term_algebraic_convergence` states and proves the bound with `bestSTermError s q (legendreCoeff f)` ($\sigma_s(\bm{c})_{q;\mathcal{V}}$) on the left-hand side.
2. **Factor $\sqrt{\alpha}$ vs. $1/\sqrt{\alpha}$ in Remark 6.2 / Eq. (6.10) (`adcock-smooth-high-dim-arXiv.tex:854-867`, Section 6.2)**:
   - Scaling $q = (\varepsilon / \|S(p)\|_2) p$ from $\|S(p)\|_2 \le \sqrt{\alpha}\|p\|_{L^2_\varrho}$ gives $\|q\|_{L^2_\varrho} \ge \varepsilon / \sqrt{\alpha}$, yielding $L_\varepsilon \ge (1 - \delta)/\sqrt{\alpha}$ rather than the printed $(1 - \delta)\sqrt{\alpha}$ (which exceeds $(1 - \delta)/\sqrt{\alpha}$ when $\alpha > 1$).
   - `Papers.arxiv_2404_03761.sampling_discretization_sqrt_mul_counterexample` (`OrthogonalPoly.lean`) exhibits a genuine `C(UnitCubeInf, ℝ)` witness at $m = 1$, $\alpha = 3$, $\delta = 1/4$ with $L_\varepsilon = \frac{3}{4\sqrt{3}} < \frac{3}{4}\sqrt{3}$.
   - `Papers.arxiv_2404_03761.sampling_discretization_necessity` (`WeightedCSCore.lean`) proves $(1 - \delta)/\sqrt{\alpha} \le L$.
3. **Duplicate $1/\sqrt{m}$ factor in sampling matrix Eq. (6.3) (`adcock-smooth-high-dim-arXiv.tex:773-777`, Section 6.1)**:
   - Equation (6.3) prints $\bm{A} = \frac{1}{\sqrt{m}}(\Psi_{\bm{\nu}_j}(\bm{y}_i)/\sqrt{m})_{i,j=1}^{m,N}$, giving entries $\Psi_{\bm{\nu}_j}(\bm{y}_i)/m$ under which Eq. (6.2) fails.
   - `Papers.arxiv_2404_03761.ab_cs_def_double_sqrt_m_counterexample` (`WeightedCS.lean`) refutes the $1/m$-scaled identity at $m = 2$, $\Lambda = \{0\}$, $f \equiv 1$, $e = 0$, while `Matrix.normalizedSamplingMatrix` (`PaperLib/Statistics/HighDimensional/WeightedSparsity.lean`) uses $A_{i,j} = \psi_j(y_i)/\sqrt{m}$.
4. **Unspecified regularization parameter $\lambda$ in Theorem 6.8 (`adcock-smooth-high-dim-arXiv.tex:1021-1034`, Section 6.6)**:
   - Section 6.5 allows arbitrary $\lambda > 0$, whereas at $\lambda = 2$ (independent of $m$), $\bm{z} = \bm{0}$ is an exact $0$-minimizer for $f \equiv 1 \in \mathcal{H}(\bm{0})$ with constant error $1$ on every sample.
   - `Papers.arxiv_2404_03761.thm_main_res_poly_unrestricted_lambda_counterexample` (`WeightedCS.lean`) proves this failure for unrestricted $\lambda$; `Papers.arxiv_2404_03761.near_optimal_learning_poly` fixes $\lambda = \mathrm{lamPoly}(m, \varepsilon)$ matching the proof.
5. **Literal prefix restriction $\mathcal{T}_s$ for non-monotone $\bm{b} \in \ell^p(\mathbb{N})$ in Theorem 7.2 (`adcock-smooth-high-dim-arXiv.tex:1181-1192`, Section 7.5)**:
   - When $\bm{b} \in \ell^p(\mathbb{N}) \setminus \ell^p_{\mathsf{M}}(\mathbb{N})$ has slowly decaying entries at lacunary coordinates $2^k + 1 > 2^k = s$, functions in $\mathcal{H}(\bm{b})$ depending on $y_{2^k + 1}$ cannot be approximated at rate $s^{1/2 - 1/p}$ via $\mathcal{T}_s(\bm{y}) = (y_1, \dots, y_s)$.
   - `Papers.arxiv_2404_03761.exists_inLpSeq_prefix_continuous_counterexample` and `Papers.arxiv_2404_03761.exists_inLpSeq_prefix_tanh_counterexample` (`DNNExistence.lean`) witness this obstruction over arbitrary continuous maps $\mathbb{R}^s \to \mathbb{R}$ and tanh DNNs.
   - `Papers.arxiv_2404_03761.exists_tanh_dnn_class_inHoloClass` uses an $s$-coordinate subset restriction $\mathcal{T}_\Theta$ (`Θ.card ≤ s`) for general $\bm{b} \in \ell^p(\mathbb{N})$, while `Papers.arxiv_2404_03761.exists_tanh_dnn_class_prefix_inHoloClassMonotone` proves the literal $\mathcal{T}_s$ statement under $\bm{b} \in \ell^p_{\mathsf{M}}(\mathbb{N})$.
6. **Banach vs. Hilbert space in Parseval's identity Eq. (4.11) (`adcock-smooth-high-dim-arXiv.tex:529-549`, Sections 4.2–4.3)**:
   - Sections 4.2–4.3 state Parseval's identity $\|f\|_{L^2_\varrho(\mathcal{U};\mathcal{V})}^2 = \sum_{\bm{\nu}} \|c_{\bm{\nu}}\|_{\mathcal{V}}^2$ and Eq. (4.12) in a general Banach space $\mathcal{V}$, whereas Parseval's identity requires an inner-product structure (`InnerProductSpace ℝ V`) and fails in non-Hilbert Banach spaces.
   - `Papers.arxiv_2404_03761.parseval_banach_counterexample` (`OrthogonalPolyL2.lean`) refutes Parseval's identity on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` via $f(\bm{y}) = (1, \sqrt{3}\, y_0)$, where $\sum_{\bm{\nu}} \|c_{\bm{\nu}}\|_1^2 = 2 \neq 2 + \sqrt{3} = \int_{\mathcal{U}} \|f(\bm{y})\|_1^2 \,\mathrm{d}\varrho(\bm{y})$, while `parseval_legendre`, `l2BochnerNorm_sub_legendrePartialSum_pythagoras`, `l2BochnerNorm_sub_legendrePartialSum_sq`, `bestSTermError_two_eq_inf_l2`, and `tendsto_l2BochnerNorm_sub_legendrePartialSum` prove the full $L^2_\varrho(\mathcal{U};\mathcal{V})$ identities for arbitrary `MemLp f 2 uniformCubeMeasure` into any real Hilbert space $\mathcal{V}$.
7. **Gram-matrix weighting in basis reformulation Remark 6.7 / Eq. (6.15) (`adcock-smooth-high-dim-arXiv.tex:991-1001`, Section 6.5)**:
   - Remark 6.7 states the equivalence between Eq. (6.13) and Eq. (6.15) for an arbitrary basis $\{\varphi_i\}_{i=1}^K$ of $\mathcal{V}_h$ using the unweighted mixed norm $\|\bm{Z}\|_{2,1,\bm{u}} = \sum_j u_{\bm{\nu}_j} \sqrt{\sum_k Z_{jk}^2}$, which omits the Gram matrix $\bm{G} = (\langle \varphi_a, \varphi_b \rangle)$ in the regularizer when $\varphi$ is not orthonormal.
   - `Papers.arxiv_2404_03761.literal_min_equiv_nonorthonormal_counterexample` (`WeightedCSBasis.lean`) refutes the unweighted formulation for `φ 0 = (2, 0)`, `φ 1 = (0, 1)`, while `isGammaMinimizer_expandInBasis_iff` proves the exact equivalence for any `Module.Basis (Fin K) ℝ V_h` using the $\bm{G}$-weighted norm `gramWeightedL21Norm`, and `isGammaMinimizer_expandInBasis_iff_of_orthonormal` recovers literal Eq. (6.15) when `Orthonormal ℝ`.

Non-semantic typographical notes in `adcock-smooth-high-dim-arXiv.tex`:
- Section 4.1 (`adcock-smooth-high-dim-arXiv.tex:509`, Eq. (4.5)): prints $\|\Psi_{\bm{\nu}}\|_{L^\infty_\varrho(\mathcal{U};\mathcal{V})}$ (intended: $L^\infty_\varrho(\mathcal{U})$).
- Section 6.2 (`adcock-smooth-high-dim-arXiv.tex:806, 859`): prints $\mathbb{P}_S = \mathrm{span}\{\Psi_{\bm{\nu}} : \bm{\nu} \in \mathcal{S}\}$ and $\forall p \in \mathbb{P}_s$ (intended: $S$).
- Section 6.3 (`adcock-smooth-high-dim-arXiv.tex:879-882`): prints "for every $\bm{\nu}, \bm{\mu} \in S$: $(\bm{\nu} \in S \text{ and } \bm{\mu} \le \bm{\nu}) \Rightarrow \bm{\mu} \in \Lambda$" (intended: $\bm{\nu} \in S, \bm{\mu} \in \mathcal{F}, \bm{\mu} \le \bm{\nu} \Rightarrow \bm{\mu} \in S$).
- Section 6.6 (`adcock-smooth-high-dim-arXiv.tex:1040`): prints exponent $1/2 - 1p$ (intended: $1/2 - 1/p$).
- Section 8.2 (`adcock-smooth-high-dim-arXiv.tex:1247`, Eq. (8.2)): writes $d_i$ for the $\mathcal{V}_h$-valued sample $f(\bm{y}_i) + e_i$ from Eq. (6.1).

## Module Architecture

- Paper namespace: `Papers.arxiv_2404_03761` ([`Papers/arxiv_2404_03761/`](Papers/arxiv_2404_03761/))
- Reusable `PaperLib` modules used:
  - `PaperLib.Statistics.HighDimensional.WeightedSparsity` (`weightedSupportCard`, `IsWeightedRestrictedIsometry`, `normalizedSamplingMatrix`, `IsBoundedOrthonormalSystem`, heavy-column concentration, and Walsh/orthonormality sharpness base cases — standard Lean axioms only)
  - `PaperLib.Statistics.HighDimensional.WeightedBoundedRIP` (`bounded_orthonormal_weighted_rip`, `bounded_orthonormal_weighted_rip_of_floor`, `bounded_orthonormal_wrip_and_heavy_col`, and `bounded_orthonormal_wrip_and_heavy_col_of_floor` proved from `ProbabilityTheory.bounded_riesz_system_rip` in `PaperLib.Statistics.HighDimensional.BoundedRieszRIP`, together with `prob_wrip_const_one_unique_eq_one` and `prob_wrip_twoPoint_walsh_one_sample_eq_zero`, all under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
- Paper modules under [`Papers/arxiv_2404_03761/`](Papers/arxiv_2404_03761/):
  1. `Defs.lean` — Hypercube `UnitCubeInf`, uniform product measure `uniformCubeMeasure`, sequence spaces `InLpSeq`/`InMonotoneLp`, complexification bridge, Bernstein polyellipses, `(b, ε)`-holomorphy (`IsBEpsHolomorphic`, `InHoloClass`, `InHoloClassLp`, `InHoloClassMonotoneLp`), finite-dimensional embedding (Remark 3.4).
  2. `Combinatorics.lean` — Multi-indices `ℕ →₀ ℕ`, intrinsic Legendre weights `legendreWeight`, `Matrix.weightedSupportCard` reuse, `InWeightedLp`, `bestSTermError`, `_root_.IsLowerSet`, `IsAnchoredSet`, `hyperbolicCross`, Eq. (8.5) cardinality bound, and weighted/lower/anchored Stechkin inequalities.
  3. `TanhBasics.lean` — Feedforward `ANN` width/depth invariants (`dnnWidth`, `dnnDepth`), linear readout `tanhLinearReadout`, variable restrictions (`variableRestriction`, `variableRestrictionPrefix`), Legendre basis, and tanh identity/square/multiplication networks.
  4. `TanhEmulation.lean` — Real-root factorization of Legendre polynomials (Eq. (7.3)) and Theorem 7.1 (`exists_tanh_dnn_emulate_legendre`).
  5. `OrthogonalPoly.lean` — Orthonormal tensor Legendre basis on `UnitCubeInf`, Bochner `L^2_ϱ(U; V)` Parseval identity for general `MemLp f 2 uniformCubeMeasure` without separability assumptions, Christoffel function characterization (Eq. (6.9)), Matrix Chernoff oracle sampling discretization (Eq. (6.8)), and the genuine `C(UnitCubeInf, ℝ)` Remark 6.2 / Eq. (6.10) `L_ε` counterexample (`sampling_discretization_sqrt_mul_counterexample`).
  6. `OrthogonalPolyL2.lean` — `L^2_ϱ(U; V)` convergent Legendre expansion (Eq. (4.7), `tendsto_l2BochnerNorm_sub_legendrePartialSum`) and the non-Hilbert Banach-space counterexample refuting Eq. (4.11) on `PiLp 1 (Fin 2)` (`parseval_banach_counterexample`).
  7. `LowerBounds.lean` — Adaptive sampling operators `AdaptiveSamplingOp`, adaptive `m`-widths (Definition 5.1), and Theorem 5.2 (`lower_bounds_adaptive_width`) with strict two-sided sanity bounds.
  8. `WeightedCSCore.lean` — Hilbert-space lifting (Remark 6.1), basis/Gram identities, deterministic `Matrix.IsWeightedRestrictedIsometry -> HasHilbertWeightedRNSP`, perturbation stability, weighted square-root LASSO recovery (Eq. (6.13)), sampling-discretization necessity (`sampling_discretization_necessity`), and `Fin 2` non-vacuity witness.
  9. `WeightedCSBasis.lean` — General `Module.Basis` `IsGammaMinimizer` equivalence with `Matrix.gramMatrix`-weighted regularizer (`isGammaMinimizer_expandInBasis_iff`), orthonormal specialization (`isGammaMinimizer_expandInBasis_iff_of_orthonormal`), and non-orthonormal Eq. (6.15) counterexample (`literal_min_equiv_nonorthonormal_counterexample`).
  10. `BernsteinCoeff.lean` — Univariate and infinite-dimensional Bernstein polyellipse Legendre coefficient decay (`norm_legendreCoeff_le_of_inHoloClass`).
  11. `BernsteinMajorants.lean` — Summable antitone and coordinate-monotone `ℓ^p` majorants, `ℓ^p_u` coefficient summability, and absolute/uniform Legendre series convergence.
  12. `BestSTerm.lean` — Theorems 4.1, 6.4, and 6.6, hyperbolic-cross `L^2` and `L^∞` truncation bounds, and the `\sigma_s(c)_{p;V}` subscript counterexample.
  13. `HandcraftedDNN.lean` — Coordinatewise tanh identity `vecTanhIdANN`, invertible output-weight extraction, `handcraftedDNNClass`, regularizer Frobenius norm equivalence (`exists_norm_equiv_dnnRegularizer`), weighted square-root LASSO training equivalence, and top-`n` pruning bounds.
  14. `DNNExistence.lean` — Theorem 7.2 (`exists_tanh_dnn_class_inHoloClass` for `T_Θ` and `exists_tanh_dnn_class_prefix_inHoloClassMonotone` for `T_s`), non-monotone prefix counterexamples, and sharpness of the `s^{1/2 - 1/p}` algebraic rate (Section 4.4 / Remark 4.2).
  15. `WeightedCS.lean` — Sample complexity logarithm `polyLearningL` (Eq. (6.17)), hyperbolic-cross truncation `polyTruncSize`, Theorem 6.8 (`near_optimal_learning_poly`), Remark 6.9 (`postprocess_sparse_poly_recovery`), and Section 6 counterexamples.
  16. `PracticalSchedule.lean` — Emulation tolerance `deltaDNN`, perturbed rNSP parameter `tauPert`, regularization parameter `lamDNN`, and exact `0`-minimizer existence (`exists_dnnZeroMinimizer`).
  17. `PracticalExistence.lean` — Theorem 8.1 (`near_optimal_learning_dnn`), Section 9.4 post-training pruned DNN generalization (`pruned_handcrafted_dnn_generalization`), and the joint non-vacuity witness `practical_existence_nonvacuity_witness`.

## Source-to-Lean Correspondence

| Compiled TeX section / statement | Lean declaration (`Papers.arxiv_2404_03761.*`) | Module |
| :--- | :--- | :--- |
| Sec. 2 (Eqs. (2.3), (2.4)) | `UnitCubeInf`, `uniformCubeMeasure`, `InLpSeq`, `minimalMonotoneMajorant`, `InMonotoneLp` | `Defs.lean` |
| Sec. 3.1 (Definitions 3.1–3.3, Eq. (3.1), Remark 3.4) | `IsCoordHolomorphicOn`, `bernsteinRegion`, `IsBEpsHolomorphic`, `InHoloClass`, `inHoloClass_finDim` | `Defs.lean` |
| Sec. 3.4 (Eqs. (3.7), (3.8)) | `InHoloClassLp`, `InHoloClassMonotoneLp` | `Defs.lean` |
| Sec. 4.1–4.3 (Eqs. (4.4), (4.5), (4.7), (4.11)) | `legendreMultiCube`, `legendreWeight`, `parseval_legendre`, `tendsto_l2BochnerNorm_sub_legendrePartialSum`, `bestSTermError_two_eq_inf_l2`, `parseval_banach_counterexample` | `Combinatorics.lean`, `OrthogonalPoly.lean`, `OrthogonalPolyL2.lean` |
| Sec. 4.4 (Theorem 4.1, Remark 4.2) | `best_s_term_algebraic_convergence`, `best_s_term_p_subscript_counterexample`, `exists_inHoloClass_sharp_algebraic_rate` | `BestSTerm.lean`, `DNNExistence.lean` |
| Sec. 5 (Definition 5.1, Theorem 5.2) | `AdaptiveSamplingOp`, `adaptiveWidth`, `thetaWidth`, `thetaMonotoneWidth`, `thetaKnownWidth`, `thetaKnownMonotoneWidth`, `lower_bounds_adaptive_width` | `LowerBounds.lean` |
| Sec. 6.1–6.2 (Eq. (6.3), Remark 6.1, Eqs. (6.8), (6.9), Remark 6.2 / Eq. (6.10)) | `hilbert_lift_iff_scalar`, `christoffelSup_eq_weightedCard`, `sampling_discretization_matrixChernoff`, `sampling_discretization_necessity`, `ab_cs_def_double_sqrt_m_counterexample`, `sampling_discretization_sqrt_mul_counterexample` | `OrthogonalPoly.lean`, `WeightedCSCore.lean`, `WeightedCS.lean` |
| Sec. 6.3–6.4 (Definition 6.3, Theorem 6.4, Eq. (6.12), Theorem 6.6) | `_root_.IsLowerSet`, `IsAnchoredSet`, `hyperbolicCross`, `best_s_term_lowerSet_convergence`, `best_s_term_anchoredSet_convergence`, `l2BochnerNorm_sub_hyperbolicCross_le`, `best_s_term_weighted_convergence` | `Combinatorics.lean`, `BestSTerm.lean` |
| Sec. 6.5 (Eq. (6.13), Remark 6.7 / Eq. (6.15)) | `weightedSqrtLassoObj`, `IsGammaMinimizer`, `expandInBasis`, `Matrix.gramMatrix`, `isGammaMinimizer_expandInBasis_iff`, `isGammaMinimizer_expandInBasis_iff_of_orthonormal`, `literal_min_equiv_nonorthonormal_counterexample`, `weightedSqrtLasso_l1_recovery`, `weightedSqrtLasso_l2_recovery` | `WeightedCSCore.lean`, `WeightedCSBasis.lean` |
| Sec. 6.6 (Eq. (6.17), Theorem 6.8, Remark 6.9) | `polyLearningL`, `polyTruncSize`, `near_optimal_learning_poly`, `postprocess_sparse_poly_recovery`, `thm_main_res_poly_unrestricted_lambda_counterexample` | `WeightedCS.lean` |
| Sec. 7.2–7.4 (Eqs. (7.2), (7.3), Theorem 7.1) | `dnnWidth`, `dnnDepth`, `variableRestriction`, `variableRestrictionPrefix`, `legendreMulti_eq_prod_linearFactors`, `exists_tanh_dnn_emulate_legendre` | `TanhBasics.lean`, `TanhEmulation.lean` |
| Sec. 7.5 (Theorem 7.2) | `exists_tanh_dnn_class_inHoloClass`, `exists_tanh_dnn_class_prefix_inHoloClassMonotone`, `exists_inLpSeq_prefix_tanh_counterexample` | `DNNExistence.lean` |
| Sec. 8 (Theorem 8.1, Eqs. (8.2), (8.5)) | `card_hyperbolicCross_le`, `handcraftedDNNClass`, `dnnRegularizer`, `exists_norm_equiv_dnnRegularizer`, `exists_dnnZeroMinimizer`, `near_optimal_learning_dnn` | `Combinatorics.lean`, `HandcraftedDNN.lean`, `PracticalSchedule.lean`, `PracticalExistence.lean` |
| Sec. 9.4 (pruned DNNs) | `prunedHandcraftedDNN`, `pruned_handcrafted_dnn_generalization`, `practical_existence_nonvacuity_witness` | `HandcraftedDNN.lean`, `PracticalExistence.lean` |
