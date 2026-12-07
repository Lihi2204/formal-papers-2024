# Local to Global: Learning Dynamics and Effect of Initialization for Transformers (`arXiv:2406.03072v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Local to Global: Learning Dynamics and Effect of Initialization for Transformers*
- **Author(s)**: Ashok Vardhan Makkuva, Marco Bondaschi, Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar
- **Copyright**: Copyright © 2024 Ashok Vardhan Makkuva, Marco Bondaschi, Chanakya Ekbote, Adway Girish, Alliot Nagle, Hyeji Kim, Michael Gastpar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.03072 (`arXiv:2406.03072v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical definitions, lemmas, theorems, and proofs across all 23 compiled LaTeX files of `arXiv:2406.03072v2` in Lean 4 inside `namespace Papers.arxiv_2406_03072`.

- **Informal conjecture proved**: Theorem 11 (`\label{thm:lin_attn_initialization}` in `gf_analysis_linear_attn.tex`), presented in the preprint as an informal conjecture supported by a linearized heuristic near the origin, is proved here for the full nonlinear 3D gradient flow via a five-inequality compact invariant trapping box (`LinearAttentionInit.lean`).
- **Empirical plots & hyperparameter tables**: Section 4 (`empirical.tex`), Appendix H (`additional_empirical_results.tex`), and Appendix I (`experiment_parameters.tex`) report numerical simulations and training plots without mathematical theorem statements.
- **Formalization notes & counterexamples**: Six compiled-source statement discrepancies encountered during formalization are proved in Lean under standard Lean axioms (together with sharp repaired theorems) and documented collegially under `## Formalization Notes` below. In particular, the unrestricted universal convergence claim for 3D linear-attention gradient flow does not hold for all initializations when `p + q > 1`, and is proved here under the sharp bounded-orbit hypothesis `Bornology.IsBounded (θ '' Set.Ici 0)` (which is discharged unconditionally on the near-origin cube in `LinearAttentionInit.lean`).

## Formalization Notes

1. **Unbounded separatrix trajectories in 3D linear-attention gradient flow (`p + q > 1`)** — `gf_analysis_linear_attn.tex:260–278`, `learning_dynamics.tex:162–170`, `conserved_quantities.tex:88–93`, `arXiv:2406.03072v2`:
   - *Note*: The preprint states that for every `(p, q) ∈ (0, 1)²` and every initialization `θ₀ ∈ ℝ³`, `(GF-Attention)` stays bounded and converges to a critical point `θ_lim ∈ ℝ³`, invoking Łojasiewicz's theorem without verifying orbit boundedness. Because the 3D invariant `E(e, w, a) = e² - (w² + sign(w) log |w|) - 2a²` subtracts `2a²`, on `{w = 0}` for any `p + q > 1` a topological shooting argument on `θ₀(e₀) = (e₀, 0, -2)` (`e₀ ∈ [1/4, √(3/8)]`) yields a global `[0, ∞)` solution with `1 ≤ 4 e_t² (-a_t)` and `2 e_t² (-a_t) ≤ 1`, forcing `(-a_t)³ ≥ 8 + (3 Φ'(0)/16) t → +∞` and `e_t → 0⁺`.
   - *Counterexamples*: `Papers.arxiv_2406_03072.exists_unbounded_gradientFlow3D_eaPlane` and `Papers.arxiv_2406_03072.unbounded_gradientFlow3D_counterexample` (`p = 3/4, q = 3/4, N = 1`, `GradientFlowLinearAttention.lean`).
   - *Repairs*: `Papers.arxiv_2406_03072.gradientFlow3D_convergence_of_isBounded`, `Papers.arxiv_2406_03072.flowEnergy3D_lim_and_eaPlane3D_of_isBounded`, and `Papers.arxiv_2406_03072.main_attn_of_isBounded` (`GradientFlowLinearAttention.lean`) establish Kurdyka–Łojasiewicz convergence and energy conservation for every bounded trajectory; `Papers.arxiv_2406_03072.lin_attn_initialization_highswitch` (`LinearAttentionInit.lean`) proves trapping, global existence/uniqueness, and local-minimum convergence on `initOriginCube3D` (also restoring the factor of `2` from `conserved_quantities.tex:144` in `hasDerivAt_gradient_linearAttnLoss3D_coord0_origin`).
   - *Downstream impact*: No downstream results are omitted (`thm:lin_attn_initialization` proves compact forward trapping independently on `initOriginCube3D`).

2. **Non-existence of 2D and 3D Hessians on `{w = 0, e ≠ 0, e² ≠ E_*}`** — `loss_wo_bias.tex:78–106`, `arXiv:2406.03072v2`:
   - *Note*: Since `w ↦ w|w|` has derivative `2|w|`, neither `∇L(e, w)` nor `∇L(b_*(e, w), e, w)` is differentiable at `(e, 0)` when `e ≠ 0` and `e² ≠ eStar p q` (where `Φ'(e²) ≠ 0`).
   - *Counterexamples*: `Papers.arxiv_2406_03072.not_differentiableAt_grad_canonicalLoss_w_zero`, `Papers.arxiv_2406_03072.not_differentiableAt_grad_canonicalLoss_w_zero_witness`, and `Papers.arxiv_2406_03072.not_differentiableAt_grad_canonicalLossBiasReordered_w_zero` (`CanonicalLoss.lean`).
   - *Repair*: `Papers.arxiv_2406_03072.schur_hessian_canonicalLoss` (`CanonicalLoss.lean`) proves joint differentiability and the Schur-complement identity on `{θ | θ 1 ≠ 0 ∨ θ 0 = 0}`, covering `{e = 0}` with no downstream results omitted.

3. **Sign alignment of the unit direction `α ∈ {±1}^d / √d` for `e < 0`** — `background.tex:66,85–91` and `till_canonical.tex:143,174–178`, `arXiv:2406.03072v2`:
   - *Note*: Holding `α` fixed while taking `e < 0` negates `W₁ y_n`, flipping which binary token activates the ReLU unit when `w ≠ 0`.
   - *Counterexample*: `Papers.arxiv_2406_03072.logit_canonicalParams_neg_e_ne` (`d = 1, N = 1, e = -1, w = 1, b = 0`, `LowRankForwardPass.lean`).
   - *Repairs*: `Papers.arxiv_2406_03072.logit_signMatchedCanonicalParams`, `Papers.arxiv_2406_03072.populationLoss_signMatchedCanonicalParams`, and `Papers.arxiv_2406_03072.exists_signUnit_canonicalParams_all_e` (`LowRankForwardPass.lean`, and `exists_transformerParams_linearAttnForwardLogit_all_e` in `LinearAttentionLoss.lean`) pair `α_e = sign(e) α_+` with scalar `|e| ≥ 0`.

4. **Query–key norm-squared factor in the linear-attention scalar `a`** — `gf_analysis_linear_attn.tex:42,61`, `arXiv:2406.03072v2`:
   - *Note*: Since `α ∈ {±1}^d / √d` satisfies `‖α‖₂² = 1` (not `d`), `W_Qᵀ W_K = (q² d) α αᵀ` yields `a = ⟨v, α⟩ q² √d / 4`, whereas `W_Qᵀ W_K = (q² d³) α αᵀ` (unnormalized `{±1}^d`) yields `a = ⟨v, α⟩ q² d^{5/2} / 4`.
   - *Counterexample*: `Papers.arxiv_2406_03072.linearAttnForwardLogit_attnScalar_counterexample` (`d = 2, N = 1`, `LinearAttentionLoss.lean`).
   - *Repairs*: `Papers.arxiv_2406_03072.linearAttnForwardLogit_eq_of_scaled_q` and `Papers.arxiv_2406_03072.linearAttnForwardLogit_eq_of_d_cubed` (`LinearAttentionLoss.lean`).

5. **Terminology for `Θ_min(p, q)` in Theorem 1(ii) vs. suboptimal local minima** — `background.tex:131–167`, contrasted with `till_canonical.tex:51` and `loss_with_bias.tex:51,66,73–76`, `arXiv:2406.03072v2`:
   - *Note*: `Θ_min(p, q)` characterizes strictly suboptimal ("bad") local minima; global minima in `Θ_*(p, q)` also satisfy `IsLocalMin` while lying outside `Θ_min(p, q)`.
   - *Counterexample*: `Papers.arxiv_2406_03072.not_mem_thetaLocalMinSet_of_globalMin` (`p = 1/4, q = 1/4, N = 1`, `CanonicalLandscape.lean`).
   - *Repairs*: `Papers.arxiv_2406_03072.isBadLocalMin_canonicalLoss_iff` (`Θ_min`) and `Papers.arxiv_2406_03072.isLocalMin_canonicalLoss_iff` (`Θ_* ∪ Θ_min`) (`CanonicalLandscape.lean`), valid for all `p + q ≠ 1`.

6. **4D linear-attention loss-ordering display** — `gf_analysis_linear_attn.tex:188–191`, `arXiv:2406.03072v2`:
   - *Note*: Because `∂_b² L > 0` everywhere, `L(e, w, b, a)` has no local maxima in `ℝ⁴`, while `Γ_station` has marginal entropy loss `H(X_{n+1})`.
   - *Disproof*: `Papers.arxiv_2406_03072.not_isLocalMax_linearAttnLoss4D` (`LinearAttentionLandscape4D.lean`).
   - *Repairs*: `Papers.arxiv_2406_03072.linearAttnLoss4D_eq_marginalEntropy_of_mem_attnGammaStationSet` and `Papers.arxiv_2406_03072.linearAttnLoss4D_strict_ordering` (`LinearAttentionLandscape4D.lean`).

## Module Map & Source Correspondence

| Module | Lines | Source Sections & Labels (`arXiv:2406.03072v2`) | Key Results |
| :--- | ---: | :--- | :--- |
| `MarkovTransformer.lean` | 1,456 | `background.tex`, `till_canonical.tex` | Stationary binary Markov chain `(π(p, q), P(p, q))` on `Fin 2`, weight-tied single-layer ReLU transformer forward pass & population cross-entropy loss, global minimum `exists_globalMin_weightTied`, bad local minimum `exists_localMin_weightTied` |
| `PotentialPhi.lean` | 1,041 | `loss_wo_bias.tex`, `proofs_wo_bias.tex`, `proofs_gf_analysis.tex` | Logistic loss `logisticLoss`, binary Markov entropies `entropyRate` & `marginalEntropy` on `Real.binEntropy`, strictly convex bias objective `psi`, closed-form optimal bias `optimalBias2D`, strictly convex coercive 1D potential `phi` with minimizer `eStar p q` |
| `CanonicalBiasLoss.lean` | 1,463 | `till_canonical.tex`, `loss_with_bias.tex` & `proofs_with_bias.tex` | 3D canonical `(e, w, b)` loss `canonicalLossBias`, exact gradients, `(b, e, w)` Hessian at `(log(p/q), 0, w)`, complete 3D critical-point & extremum classification |
| `LowRankForwardPass.lean` | 1,033 | `background.tex`, `till_canonical.tex` | Low-rank forward-pass equations across embedding, softmax self-attention, ReLU FFN, and linear layers; fixed-sign counterexample `logit_canonicalParams_neg_e_ne` and sign-matched realization `exists_signUnit_canonicalParams_all_e` |
| `CanonicalLoss.lean` | 1,190 | `loss_wo_bias.tex` & `proofs_wo_bias.tex` | Optimal-bias 2D loss `canonicalLoss`, real-analyticity off and on `{w = 0}`, exact 2D gradients, Schur-complement Hessian `schur_hessian_canonicalLoss`, and `{w = 0}` non-differentiability counterexamples |
| `CanonicalLandscape.lean` | 982 | `background.tex`, `loss_wo_bias.tex` | Complete 2D critical-point & extremum classification (`setOf_hasGradientAt_canonicalLoss`, `isMinOn_canonicalLoss_iff`, `isBadLocalMin_canonicalLoss_iff`, `isLocalMin_canonicalLoss_iff`, `isLocalMax_canonicalLoss_iff`, `isSaddle_canonicalLoss_iff`, `canonicalLoss_strict_ordering`) |
| `EnergyFunction.lean` | 952 | `learning_dynamics.tex`, `gf_analysis.tex` | 2D/3D energy invariants `flowEnergy2D` & `flowEnergy3D`, `w → 0±` barrier limits, four-part monotonicity & root uniqueness of `xAxisEnergy`, `saddleAsymptote`, and `ProbabilityTheory.multivariateGaussian` (`isotropicGaussian`) small-variance concentration |
| `GradientFlow2D.lean` | 1,220 | `learning_dynamics.tex`, `gf_analysis.tex`, `proofs_gf_analysis.tex` | 2D gradient flow `IsGradientFlow2D`, axis invariance & energy conservation, global `[0, ∞)` existence and uniqueness `existsUnique_gradientFlow2D`, finite-length Kurdyka–Łojasiewicz convergence `gradientFlow2D_convergence`, and limit-energy invariance `flowEnergy2D_lim_and_yAxis2D` |
| `GradientFlow2DBasins.lean` | 1,397 | `learning_dynamics.tex` (`\label{thm:gf_highswitch}`, `\calI_{\mathrm{common}}`), `gf_analysis.tex` | Exact four-basin convergence classifications `gf_highswitch` (`p + q > 1`) & `gf_lowswitch` (`p + q < 1`), Gaussian initialization high-probability limits, and data-agnostic global-minimum region `converges_globalMin_of_mem_initCommonGlobalMin` |
| `LinearAttentionLoss.lean` | 946 | `gf_analysis_linear_attn.tex`, `proofs_gf_analysis_attention.tex` | Linear-attention forward-pass bridges & scaling counterexample, 4D/3D losses `linearAttnLoss4D` & `linearAttnLoss3D`, optimal bias `linearAttnOptimalBias`, real-analyticity, and exact 3D gradients `hasGradientAt_linearAttnLoss3D` |
| `LinearAttentionLandscape4D.lean` | 1,205 | `gf_analysis_linear_attn.tex`, `optimality_conditions_linear_attn.tex` | Complete 4D linear-attention critical-point classification `setOf_hasGradientAt_linearAttnLoss4D`, `(b, e, w, a)` 4×4 Hessian `hessianMatrix_linearAttnLoss4DReordered`, and strict loss ordering `linearAttnLoss4D_strict_ordering` |
| `LinearAttentionLandscape.lean` | 589 | `gf_analysis_linear_attn.tex`, `optimality_conditions_linear_attn.tex` | Complete 3D linear-attention critical-point classification `setOf_hasGradientAt_linearAttnLoss3D`, extremum characterizations, strict loss ordering `linearAttnLoss3D_strict_ordering`, and regime non-vacuity witnesses |
| `GradientFlowLinearAttention.lean` | 1,426 | `learning_dynamics.tex`, `gf_analysis_linear_attn.tex`, `conserved_quantities.tex` | 3D gradient flow `IsGradientFlow3D`, unconditional energy conservation `flowEnergy3D_constant_and_eaPlane3D`, bounded-orbit Kurdyka–Łojasiewicz convergence `gradientFlow3D_convergence_of_isBounded` & `main_attn_of_isBounded`, and separatrix unboundedness counterexample `exists_unbounded_gradientFlow3D_eaPlane` |
| `LinearAttentionInit.lean` | 1,015 | `gf_analysis_linear_attn.tex`, `conserved_quantities.tex` | Compact trapping box `trappingBoxOrigin3D`, global `[0, ∞)` existence & uniqueness on `initOriginCube3D`, exponential decay `coord0_sq_le_exp_of_mem_initOriginCube3D`, and small-variance Gaussian local-minimum convergence `lin_attn_initialization_highswitch` |

## Shared Mathematical Prerequisite Added

- `PaperLib.Optimization.VariationalAnalysis.AnalyticGradientFlow`: combines the real-analytic Łojasiewicz inequality (`PaperLib.Optimization.VariationalAnalysis.AnalyticKL`), metric maximal-slope Kurdyka–Łojasiewicz convergence (`PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Convergence`), and compact ω-limit geometry (`PaperLib.Analysis.ODE.OmegaLimitCompact`) to establish finite-length convergence $u(t) \to x_{\lim}$ with $\nabla f(x_{\lim}) = 0$ for bounded gradient-flow trajectories of real-analytic potentials on open subsets of finite-dimensional real inner product spaces.
