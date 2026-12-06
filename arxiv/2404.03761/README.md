# Learning Smooth Functions in High Dimensions: From Sparse Polynomials to Deep Neural Networks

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
- Expository prose sections (Section 1 introduction/informal overview whose 5 Informal Results summarize the proved Theorems `t:best-s-term`, `t:lower-bounds`, `thm:main-res-poly`, `thm:existence-holo`, `thm:main-res-dnn`; Section 3.2 literature review of parametric PDE holomorphy; Section 4.5 finite-dimensional vs. algebraic rate plot `fig:rates`; Section 6.7 open-problem discussion; and Sections 9.1–9.3, 9.5–9.6 epilogue discussions) contain no extra unformalized theorem statements.

## Formalization Notes

Seven minor local statement discrepancies in `adcock-smooth-high-dim-arXiv.tex` (`arXiv:2404.03761v1`) are accompanied by explicit counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and repaired in the formalized statements (along with all downstream results):

1. **Norm subscript in Theorem `\label{t:best-s-term}` (`adcock-smooth-high-dim-arXiv.tex:581-587`, Section 4.4)**:
   - The printed left-hand side reads $\sigma_s(\bm{c})_{p;\mathcal{V}} \le \|\bm{c} - \bm{c}_S\|_{q;\mathcal{V}}$, whereas for $0 < p < 1 \le q$ the $\ell^p$-quasinorm dominates the $\ell^q$-norm on non-1-sparse tails.
   - `Papers.arxiv_2404_03761.best_s_term_p_subscript_counterexample` (`BestSTerm.lean`) witnesses this on $\mathcal{V} = \mathbb{R}$, $p = 1/2$, $q = 2$, $s = 1$, $b = (1/4, 1/4, 1/4, 0, \dots)$, $f(\bm{y}) = \frac{1}{15}(y_0 + y_1 + y_2)$, and $S = \{\bm{e}_0\}$.
   - `Papers.arxiv_2404_03761.best_s_term_algebraic_convergence` states and proves the bound with `bestSTermError s q (legendreCoeff f)` ($\sigma_s(\bm{c})_{q;\mathcal{V}}$) on the left-hand side.
2. **Factor $\sqrt{\alpha}$ vs. $1/\sqrt{\alpha}$ in Remark `\label{acc-rec-map}` (`adcock-smooth-high-dim-arXiv.tex:854-867`, Section 6.2)**:
   - Scaling $q = (\varepsilon / \|S(p)\|_2) p$ from $\|S(p)\|_2 \le \sqrt{\alpha}\|p\|_{L^2_\varrho}$ gives $\|q\|_{L^2_\varrho} \ge \varepsilon / \sqrt{\alpha}$, yielding $L_\varepsilon \ge (1 - \delta)/\sqrt{\alpha}$ rather than the printed $(1 - \delta)\sqrt{\alpha}$ (which exceeds $(1 - \delta)/\sqrt{\alpha}$ when $\alpha > 1$).
   - `Papers.arxiv_2404_03761.sampling_discretization_sqrt_mul_counterexample` (`OrthogonalPoly.lean`) exhibits a genuine `C(UnitCubeInf, ℝ)` witness at $m = 1$, $\alpha = 3$, $\delta = 1/4$ with $L_\varepsilon = \frac{3}{4\sqrt{3}} < \frac{3}{4}\sqrt{3}$.
   - `Papers.arxiv_2404_03761.sampling_discretization_necessity` (`WeightedCSCore.lean`) proves $(1 - \delta)/\sqrt{\alpha} \le L$.
3. **Duplicate $1/\sqrt{m}$ factor in sampling matrix `\label{Ab-CS-def}` (`adcock-smooth-high-dim-arXiv.tex:773-777`, Section 6.1)**:
   - Equation `\label{Ab-CS-def}` prints $\bm{A} = \frac{1}{\sqrt{m}}(\Psi_{\bm{\nu}_j}(\bm{y}_i)/\sqrt{m})_{i,j=1}^{m,N}$, giving entries $\Psi_{\bm{\nu}_j}(\bm{y}_i)/m$ under which `\label{AcLambda}` fails.
   - `Papers.arxiv_2404_03761.ab_cs_def_double_sqrt_m_counterexample` (`WeightedCS.lean`) refutes the $1/m$-scaled identity at $m = 2$, $\Lambda = \{0\}$, $f \equiv 1$, $e = 0$, while `Matrix.normalizedSamplingMatrix` (`PaperLib/Statistics/HighDimensional/WeightedSparsity.lean`) uses $A_{i,j} = \psi_j(y_i)/\sqrt{m}$.
4. **Unspecified regularization parameter $\lambda$ in Theorem `\label{thm:main-res-poly}` (`adcock-smooth-high-dim-arXiv.tex:1021-1034`, Section 6.6)**:
   - Section 6.5 allows arbitrary $\lambda > 0$, whereas at $\lambda = 2$ (independent of $m$), $\bm{z} = \bm{0}$ is an exact $0$-minimizer for $f \equiv 1 \in \mathcal{H}(\bm{0})$ with constant error $1$ on every sample.
   - `Papers.arxiv_2404_03761.thm_main_res_poly_unrestricted_lambda_counterexample` (`WeightedCS.lean`) proves this failure for unrestricted $\lambda$; `Papers.arxiv_2404_03761.near_optimal_learning_poly` fixes $\lambda = \mathrm{lamPoly}(m, \varepsilon)$ matching the proof.
5. **Literal prefix restriction $\mathcal{T}_s$ for non-monotone $\bm{b} \in \ell^p(\mathbb{N})$ in Theorem `\label{thm:existence-holo}` (`adcock-smooth-high-dim-arXiv.tex:1181-1192`, Section 7.5)**:
   - When $\bm{b} \in \ell^p(\mathbb{N}) \setminus \ell^p_{\mathsf{M}}(\mathbb{N})$ has slowly decaying entries at lacunary coordinates $2^k + 1 > 2^k = s$, functions in $\mathcal{H}(\bm{b})$ depending on $y_{2^k + 1}$ cannot be approximated at rate $s^{1/2 - 1/p}$ via $\mathcal{T}_s(\bm{y}) = (y_1, \dots, y_s)$.
   - `Papers.arxiv_2404_03761.exists_inLpSeq_prefix_continuous_counterexample` and `Papers.arxiv_2404_03761.exists_inLpSeq_prefix_tanh_counterexample` (`DNNExistence.lean`) witness this obstruction over arbitrary continuous maps $\mathbb{R}^s \to \mathbb{R}$ and tanh DNNs.
   - `Papers.arxiv_2404_03761.exists_tanh_dnn_class_inHoloClass` uses an $s$-coordinate subset restriction $\mathcal{T}_\Theta$ (`Θ.card ≤ s`) for general $\bm{b} \in \ell^p(\mathbb{N})$, while `Papers.arxiv_2404_03761.exists_tanh_dnn_class_prefix_inHoloClassMonotone` proves the literal $\mathcal{T}_s$ statement under $\bm{b} \in \ell^p_{\mathsf{M}}(\mathbb{N})$.
6. **Banach vs. Hilbert space in Parseval's identity `\label{Parseval}` (`adcock-smooth-high-dim-arXiv.tex:529-549`, Sections 4.2–4.3)**:
   - Sections 4.2–4.3 state Parseval's identity $\|f\|_{L^2_\varrho(\mathcal{U};\mathcal{V})}^2 = \sum_{\bm{\nu}} \|c_{\bm{\nu}}\|_{\mathcal{V}}^2$ and `\label{best-s-term-error}` in a general Banach space $\mathcal{V}$, whereas Parseval's identity requires an inner-product structure (`InnerProductSpace ℝ V`) and fails in non-Hilbert Banach spaces.
   - `Papers.arxiv_2404_03761.parseval_banach_counterexample` (`OrthogonalPolyL2.lean`) refutes Parseval's identity on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` via $f(\bm{y}) = (1, \sqrt{3}\, y_0)$, where $\sum_{\bm{\nu}} \|c_{\bm{\nu}}\|_1^2 = 2 \neq 2 + \sqrt{3} = \int_{\mathcal{U}} \|f(\bm{y})\|_1^2 \,\mathrm{d}\varrho(\bm{y})$, while `parseval_legendre`, `l2BochnerNorm_sub_legendrePartialSum_pythagoras`, `l2BochnerNorm_sub_legendrePartialSum_sq`, `bestSTermError_two_eq_inf_l2`, and `tendsto_l2BochnerNorm_sub_legendrePartialSum` prove the full $L^2_\varrho(\mathcal{U};\mathcal{V})$ identities for arbitrary `MemLp f 2 uniformCubeMeasure` into any real Hilbert space $\mathcal{V}$.
7. **Gram-matrix weighting in basis reformulation `\label{basis-practical-soln}` (`\label{min-equiv}`, `adcock-smooth-high-dim-arXiv.tex:991-1001`, Section 6.5)**:
   - Remark `\label{basis-practical-soln}` states the equivalence between `\label{fdef1}` and `\label{min-equiv}` for an arbitrary basis $\{\varphi_i\}_{i=1}^K$ of $\mathcal{V}_h$ using the unweighted mixed norm $\|\bm{Z}\|_{2,1,\bm{u}} = \sum_j u_{\bm{\nu}_j} \sqrt{\sum_k Z_{jk}^2}$, which omits the Gram matrix $\bm{G} = (\langle \varphi_a, \varphi_b \rangle)$ in the regularizer when $\varphi$ is not orthonormal.
   - `Papers.arxiv_2404_03761.literal_min_equiv_nonorthonormal_counterexample` (`WeightedCSBasis.lean`) refutes the unweighted formulation for `φ 0 = (2, 0)`, `φ 1 = (0, 1)`, while `isGammaMinimizer_expandInBasis_iff` proves the exact equivalence for any `Module.Basis (Fin K) ℝ V_h` using the $\bm{G}$-weighted norm `gramWeightedL21Norm`, and `isGammaMinimizer_expandInBasis_iff_of_orthonormal` recovers literal `\label{min-equiv}` when `Orthonormal ℝ`.

Non-semantic typographical notes in `adcock-smooth-high-dim-arXiv.tex`:
- Section 4.1 (`adcock-smooth-high-dim-arXiv.tex:509`, `\label{u-def}`): prints $\|\Psi_{\bm{\nu}}\|_{L^\infty_\varrho(\mathcal{U};\mathcal{V})}$ (intended: $L^\infty_\varrho(\mathcal{U})$).
- Section 6.2 (`adcock-smooth-high-dim-arXiv.tex:806, 859`): prints $\mathbb{P}_S = \mathrm{span}\{\Psi_{\bm{\nu}} : \bm{\nu} \in \mathcal{S}\}$ and $\forall p \in \mathbb{P}_s$ (intended: $S$).
- Section 6.3 (`adcock-smooth-high-dim-arXiv.tex:879-882`): prints "for every $\bm{\nu}, \bm{\mu} \in S$: $(\bm{\nu} \in S \text{ and } \bm{\mu} \le \bm{\nu}) \Rightarrow \bm{\mu} \in \Lambda$" (intended: $\bm{\nu} \in S, \bm{\mu} \in \mathcal{F}, \bm{\mu} \le \bm{\nu} \Rightarrow \bm{\mu} \in S$).
- Section 6.6 (`adcock-smooth-high-dim-arXiv.tex:1040`): prints exponent $1/2 - 1p$ (intended: $1/2 - 1/p$).
- Section 8.2 (`adcock-smooth-high-dim-arXiv.tex:1247`, `\label{trainingprob1}`): writes $d_i$ for the $\mathcal{V}_h$-valued sample $f(\bm{y}_i) + e_i$ from `\label{training-data-Vh}`.

## Module Architecture

- Paper namespace: `Papers.arxiv_2404_03761` ([`Papers/arxiv_2404_03761/`](Papers/arxiv_2404_03761/))
- Reusable `PaperLib` modules used:
  - `PaperLib.Statistics.HighDimensional.WeightedSparsity` (`weightedSupportCard`, `IsWeightedRestrictedIsometry`, `normalizedSamplingMatrix`, `IsBoundedOrthonormalSystem`, heavy-column concentration, and Walsh/orthonormality sharpness base cases — standard Lean axioms only)
  - `PaperLib.Statistics.HighDimensional.WeightedBoundedRIP` (`bounded_orthonormal_weighted_rip`, `bounded_orthonormal_weighted_rip_of_floor`, `bounded_orthonormal_wrip_and_heavy_col`, and `bounded_orthonormal_wrip_and_heavy_col_of_floor` proved from `ProbabilityTheory.bounded_riesz_system_rip` in `PaperLib.Statistics.HighDimensional.BoundedRieszRIP`, together with `prob_wrip_const_one_unique_eq_one` and `prob_wrip_twoPoint_walsh_one_sample_eq_zero`, all under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`)
- Paper modules under [`Papers/arxiv_2404_03761/`](Papers/arxiv_2404_03761/):
  1. `Defs.lean` — Hypercube `UnitCubeInf`, uniform product measure `uniformCubeMeasure`, sequence spaces `InLpSeq`/`InMonotoneLp`, complexification bridge, Bernstein polyellipses, `(b, ε)`-holomorphy (`IsBEpsHolomorphic`, `InHoloClass`, `InHoloClassLp`, `InHoloClassMonotoneLp`), finite-dimensional embedding (`rem:fin-dim`).
  2. `Combinatorics.lean` — Multi-indices `ℕ →₀ ℕ`, intrinsic Legendre weights `legendreWeight`, `Matrix.weightedSupportCard` reuse, `InWeightedLp`, `bestSTermError`, `_root_.IsLowerSet`, `IsAnchoredSet`, `hyperbolicCross`, `\label{Lambda-size}` cardinality bound, and weighted/lower/anchored Stechkin inequalities.
  3. `TanhBasics.lean` — Feedforward `ANN` width/depth invariants (`dnnWidth`, `dnnDepth`), linear readout `tanhLinearReadout`, variable restrictions (`variableRestriction`, `variableRestrictionPrefix`), Legendre basis, and tanh identity/square/multiplication networks.
  4. `TanhEmulation.lean` — Real-root factorization of Legendre polynomials (`\label{Psi-nu-product}`) and Theorem `\label{thm:dnn-emulation}` (`exists_tanh_dnn_emulate_legendre`).
  5. `OrthogonalPoly.lean` — Orthonormal tensor Legendre basis on `UnitCubeInf`, Bochner `L^2_ϱ(U; V)` Parseval identity for general `MemLp f 2 uniformCubeMeasure` without separability assumptions, Christoffel function characterization (`\label{kappaPS-char}`), Matrix Chernoff oracle sampling discretization (`\label{samp-comp-LS}`), and the genuine `C(UnitCubeInf, ℝ)` `\label{acc-rec-map}` `L_ε` counterexample (`sampling_discretization_sqrt_mul_counterexample`).
  6. `OrthogonalPolyL2.lean` — `L^2_ϱ(U; V)` convergent Legendre expansion (`\label{f_exp}`, `tendsto_l2BochnerNorm_sub_legendrePartialSum`) and the non-Hilbert Banach-space counterexample refuting `\label{Parseval}` on `PiLp 1 (Fin 2)` (`parseval_banach_counterexample`).
  7. `LowerBounds.lean` — Adaptive sampling operators `AdaptiveSamplingOp`, adaptive `m`-widths (`\label{def:m-width}`), and Theorem `\label{t:lower-bounds}` (`lower_bounds_adaptive_width`) with strict two-sided sanity bounds.
  8. `WeightedCSCore.lean` — Hilbert-space lifting (`\label{rem:lifting}`), basis/Gram identities, deterministic `Matrix.IsWeightedRestrictedIsometry -> HasHilbertWeightedRNSP`, perturbation stability, weighted square-root LASSO recovery (`\label{fdef1}`), sampling-discretization necessity (`sampling_discretization_necessity`), and `Fin 2` non-vacuity witness.
  9. `WeightedCSBasis.lean` — General `Module.Basis` `IsGammaMinimizer` equivalence with `Matrix.gramMatrix`-weighted regularizer (`isGammaMinimizer_expandInBasis_iff`), orthonormal specialization (`isGammaMinimizer_expandInBasis_iff_of_orthonormal`), and non-orthonormal `(6.21)` counterexample (`literal_min_equiv_nonorthonormal_counterexample`).
  10. `BernsteinCoeff.lean` — Univariate and infinite-dimensional Bernstein polyellipse Legendre coefficient decay (`norm_legendreCoeff_le_of_inHoloClass`).
  11. `BernsteinMajorants.lean` — Summable antitone and coordinate-monotone `ℓ^p` majorants, `ℓ^p_u` coefficient summability, and absolute/uniform Legendre series convergence.
  12. `BestSTerm.lean` — Theorems `\label{t:best-s-term}`, `\label{t:best-s-term-anchored}`, and `\label{t:best-s-term-weighted}`, hyperbolic-cross `L^2` and `L^∞` truncation bounds, and the `\sigma_s(c)_{p;V}` subscript counterexample.
  13. `HandcraftedDNN.lean` — Coordinatewise tanh identity `vecTanhIdANN`, invertible output-weight extraction, `handcraftedDNNClass`, regularizer Frobenius norm equivalence (`exists_norm_equiv_dnnRegularizer`), weighted square-root LASSO training equivalence, and top-`n` pruning bounds.
  14. `DNNExistence.lean` — Theorem `\label{thm:existence-holo}` (`exists_tanh_dnn_class_inHoloClass` for `T_Θ` and `exists_tanh_dnn_class_prefix_inHoloClassMonotone` for `T_s`), non-monotone prefix counterexamples, and sharpness of the `s^{1/2 - 1/p}` algebraic rate (Section 4.4).
  15. `WeightedCS.lean` — Sample complexity logarithm `polyLearningL` (`\label{Ldef}`), hyperbolic-cross truncation `polyTruncSize`, Theorem `\label{thm:main-res-poly}` (`near_optimal_learning_poly`), Remark `\label{rem:postprocess-sparse}` (`postprocess_sparse_poly_recovery`), and Section 6 counterexamples.
  16. `PracticalSchedule.lean` — Emulation tolerance `deltaDNN`, perturbed rNSP parameter `tauPert`, regularization parameter `lamDNN`, and exact `0`-minimizer existence (`exists_dnnZeroMinimizer`).
  17. `PracticalExistence.lean` — Theorem `\label{thm:main-res-dnn}` (`near_optimal_learning_dnn`), Section 9.4 post-training pruned DNN generalization (`pruned_handcrafted_dnn_generalization`), and the joint non-vacuity witness `practical_existence_nonvacuity_witness`.

## Source-to-Lean Correspondence

| Compiled TeX label / section | Lean declaration (`Papers.arxiv_2404_03761.*`) | Module |
| :--- | :--- | :--- |
| Sec. 2 (`\label{min-mon-maj}`, `\label{monotone-lp}`) | `UnitCubeInf`, `uniformCubeMeasure`, `InLpSeq`, `minimalMonotoneMajorant`, `InMonotoneLp` | `Defs.lean` |
| Sec. 3.1 (`\label{d:b-eps-holomorphy}`, `\label{rem:fin-dim}`) | `IsCoordHolomorphicOn`, `bernsteinRegion`, `IsBEpsHolomorphic`, `InHoloClass`, `inHoloClass_finDim` | `Defs.lean` |
| Sec. 3.4 (`\label{HpM}`) | `InHoloClassLp`, `InHoloClassMonotoneLp` | `Defs.lean` |
| Sec. 4.1–4.3 (`\label{ONB}`, `\label{u-def}`, `\label{f_exp}`, `\label{Parseval}`) | `legendreMultiCube`, `legendreWeight`, `parseval_legendre`, `tendsto_l2BochnerNorm_sub_legendrePartialSum`, `bestSTermError_two_eq_inf_l2`, `parseval_banach_counterexample` | `Combinatorics.lean`, `OrthogonalPoly.lean`, `OrthogonalPolyL2.lean` |
| Sec. 4.4 (`\label{t:best-s-term}` & sharpness remark) | `best_s_term_algebraic_convergence`, `best_s_term_p_subscript_counterexample`, `exists_inHoloClass_sharp_algebraic_rate` | `BestSTerm.lean`, `DNNExistence.lean` |
| Sec. 5 (`\label{def:m-width}`, `\label{t:lower-bounds}`) | `AdaptiveSamplingOp`, `adaptiveWidth`, `thetaWidth`, `thetaMonotoneWidth`, `thetaKnownWidth`, `thetaKnownMonotoneWidth`, `lower_bounds_adaptive_width` | `LowerBounds.lean` |
| Sec. 6.1–6.2 (`\label{rem:lifting}`, `\label{kappaPS-char}`, `\label{samp-comp-LS}`, `\label{acc-rec-map}`) | `hilbert_lift_iff_scalar`, `christoffelSup_eq_weightedCard`, `sampling_discretization_matrixChernoff`, `sampling_discretization_necessity`, `ab_cs_def_double_sqrt_m_counterexample`, `sampling_discretization_sqrt_mul_counterexample` | `OrthogonalPoly.lean`, `WeightedCSCore.lean`, `WeightedCS.lean` |
| Sec. 6.3–6.4 (`\label{HCI-def}`, `\label{t:best-s-term-anchored}`, `\label{t:best-s-term-weighted}`) | `_root_.IsLowerSet`, `IsAnchoredSet`, `hyperbolicCross`, `best_s_term_lowerSet_convergence`, `best_s_term_anchoredSet_convergence`, `l2BochnerNorm_sub_hyperbolicCross_le`, `best_s_term_weighted_convergence` | `Combinatorics.lean`, `BestSTerm.lean` |
| Sec. 6.5 (`\label{fdef1}`, `\label{basis-practical-soln}`) | `weightedSqrtLassoObj`, `IsGammaMinimizer`, `expandInBasis`, `Matrix.gramMatrix`, `isGammaMinimizer_expandInBasis_iff`, `isGammaMinimizer_expandInBasis_iff_of_orthonormal`, `literal_min_equiv_nonorthonormal_counterexample`, `weightedSqrtLasso_l1_recovery`, `weightedSqrtLasso_l2_recovery` | `WeightedCSCore.lean`, `WeightedCSBasis.lean` |
| Sec. 6.6 (`\label{Ldef}`, `\label{thm:main-res-poly}`, `\label{rem:postprocess-sparse}`) | `polyLearningL`, `polyTruncSize`, `near_optimal_learning_poly`, `postprocess_sparse_poly_recovery`, `thm_main_res_poly_unrestricted_lambda_counterexample` | `WeightedCS.lean` |
| Sec. 7.2–7.4 (`\label{T-Theta_def}`, `\label{Psi-nu-product}`, `\label{thm:dnn-emulation}`) | `dnnWidth`, `dnnDepth`, `variableRestriction`, `variableRestrictionPrefix`, `legendreMulti_eq_prod_linearFactors`, `exists_tanh_dnn_emulate_legendre` | `TanhBasics.lean`, `TanhEmulation.lean` |
| Sec. 7.5 (`\label{thm:existence-holo}`) | `exists_tanh_dnn_class_inHoloClass`, `exists_tanh_dnn_class_prefix_inHoloClassMonotone`, `exists_inLpSeq_prefix_tanh_counterexample` | `DNNExistence.lean` |
| Sec. 8 (`\label{Lambda-size}`, `\label{thm:main-res-dnn}`, `\label{trainingprob1}`) | `card_hyperbolicCross_le`, `handcraftedDNNClass`, `dnnRegularizer`, `exists_norm_equiv_dnnRegularizer`, `exists_dnnZeroMinimizer`, `near_optimal_learning_dnn` | `Combinatorics.lean`, `HandcraftedDNN.lean`, `PracticalSchedule.lean`, `PracticalExistence.lean` |
| Sec. 9.4 (pruned DNNs) | `prunedHandcraftedDNN`, `pruned_handcrafted_dnn_generalization`, `practical_existence_nonvacuity_witness` | `HandcraftedDNN.lean`, `PracticalExistence.lean` |
