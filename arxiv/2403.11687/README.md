# Nonsmooth Implicit Differentiation: Deterministic and Stochastic Convergence Rates

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2403.11687v3` by Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo.

## Formalization Notes

- **Paper**: Riccardo Grazzi, Massimiliano Pontil, and Saverio Salzo, *Nonsmooth Implicit Differentiation: Deterministic and Stochastic Convergence Rates*, `arXiv:2403.11687v3` (`main.tex`).

### 1. Theorem `th:nsidhgrates` (`main.tex`, line 1574): $L^1$ vs. $L^2$ Inner-Iterate Error Hypothesis

- **Location in `arXiv:2403.11687v3`**: Appendix E.2, Theorem `th:nsidhgrates` (`main.tex`, lines 1573–1588, specifically line 1574).
- **Compiled statement**: Theorem `th:nsidhgrates` assumes the first-moment bound
  $$\mathbb{E}\big[\lVert w_t(\lambda) - w(\lambda) \rVert\big] \le \rho_\lambda(t) \qquad (\forall t \in \mathbb{N}),$$
  and concludes that the output $\hat{\nabla} f(\lambda)^\top$ of Algorithm `alg:nsid-bilevel` satisfies
  $$\mathbb{E}\big[\operatorname{e}(\hat{\nabla} f(\lambda)^\top, D_f^{\mathrm{imp}}(\lambda))^2\big] = O\!\left(\frac{\kappa^5}{k} + \kappa^4 \left(\frac{1}{J_2} + \rho_\lambda(t)\right) + \frac{\kappa^2}{J_1}\right),$$
  and, when $\rho_\lambda(t) = O(\kappa^\alpha t^{-1})$ ($\alpha > 0$) and $k = J_1 = J_2 = t$,
  $$\mathbb{E}\big[\operatorname{e}(\hat{\nabla} f(\lambda)^\top, D_f^{\mathrm{imp}}(\lambda))^2\big] = O(\kappa^{5+\alpha} t^{-1}).$$
- **Mathematical issue**: Controlling the squared excess $\mathbb{E}[\operatorname{e}(\hat{\nabla} f(\lambda)^\top, D_f^{\mathrm{imp}}(\lambda))^2]$ requires the second-moment (MSE) bound
  $$\mathbb{E}\big[\lVert w_t(\lambda) - w(\lambda) \rVert^2\big] \le \rho_\lambda(t),$$
  matching Assumption `ass:new`(i) (`main.tex`, line 572) and the proof of Theorem `th:nsidhgrates` itself (`main.tex`, lines 1620 and 1631–1632, which bound $\mathbb{E}[\Delta_t^2]$ by $\rho_\lambda(t)$ and invoke Theorem `th:nsidrate`). Under the first-moment bound $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda) \rVert] \le \rho_\lambda(t)$ alone, rare heavy-tailed spikes can satisfy $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda) \rVert] = 2^{-t} \le 2 t^{-1}$ while keeping $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda) \rVert^2] = 1$, preventing the MSE of $\hat{\nabla} f(\lambda)^\top$ from decaying to zero.
- **Formal counterexample**: `Papers.arxiv_2403_11687.nsid_bilevel_l1_counterexample` in `Papers/arxiv_2403_11687/BilevelErrata.lean` constructs a semialgebraic instance ($d = m = 1$, $T(u, \lambda) = \frac{1}{2} u$, $G(u, \lambda) = u$, $q = 1/2$, $\kappa = 2$, smooth bilinear upper-level objective $E(w, \lambda) = w \lambda$ satisfying `AssElipGradsel` with $L_E = 1$ and `AssElip` on $\Lambda = [-1, 1]$ since $\lVert D_{E,1}(w, \lambda) \rVert_{\sup} = |\lambda| \le 1$ for all $w \in \mathbb{R}$, noiseless estimators satisfying `AssVariance` and `AssEstoch`, and independent fair-coin sample streams on `fairCoinSpace`) at $\lambda = 0 \in \Lambda$ where $w_t(0)$ takes value $2^t$ on an event of probability $4^{-t}$ and $0$ otherwise. Every standing and local hypothesis of Theorem `th:nsidhgrates` holds with $\rho_0(t) = 2/t = \kappa^1 / t$ ($\alpha = 1 > 0$) and $\mathbb{E}[\lVert w_t(0) - w(0) \rVert] = 2^{-t} \le \rho_0(t)$, yet $\mathbb{E}[\operatorname{e}(\hat{\nabla} f(0)^\top, D_f^{\mathrm{imp}}(0))^2] = 1$ for all $t, k, J_1, J_2 \ge 1$, giving a counterexample to $O(\kappa^{5+\alpha} t^{-1})$.
- **Formalization**: `Papers.arxiv_2403_11687.nsid_bilevel_rate` in `Papers/arxiv_2403_11687/BilevelStochastic.lean` replaces the $L^1$ bound by the $L^2$ MSE hypothesis $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda) \rVert^2] \le \rho_\lambda(t)$ (matching Assumption `ass:new`(i) and lines 1620–1632 of the paper's proof) and establishes all three convergence rate conclusions of Theorem `th:nsidhgrates`.

## Source & Attribution

- **Title**: *Nonsmooth Implicit Differentiation: Deterministic and Stochastic Convergence Rates*
- **Author(s)**: Riccardo Grazzi, Massimiliano Pontil, Saverio Salzo
- **Copyright**: Copyright © 2024 Riccardo Grazzi, Massimiliano Pontil, Saverio Salzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11687 (`arXiv:2403.11687v3`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Coverage**: All assumptions, definitions, intermediate lemmas, algorithms, remarks, and convergence rate theorems across Sections 2–6 and Appendices A–E of `arXiv:2403.11687v3` are formalized inside `namespace Papers.arxiv_2403_11687` on canonical `Mathlib`, `TauCeti`, and `PaperLib` o-minimal and probability-theory carriers (`Real.OMinimalStructure`, `Real.semialgebraicOMinimalStructure`, `MeasureTheory.Measure`, `ProbabilityTheory.IndepFun`).
- **Empirical Material**: Section 7 (`Experiments`) and Appendix F (`Experimental Details`) report numerical experiments and plots (`fig:aidvsitd`, `fig:hdstoch`) on synthetic elastic-net and data-poisoning benchmarks rather than theorem statements; all mathematical results referenced there are formalized in the modules below.
- **Notes on Theorem Statements**:
  - In Theorem `th:aiditdhgrates` (`main.tex`, line 1515), the statement writes the BITD rate display as $O(\kappa t e^{-\kappa/t})$, whereas line 1532 of the proof establishes the sharper convergent bound $O(\kappa t e^{-t/\kappa})$. `BilevelDeterministic.lean` proves both the sharp convergent rate (`baidfp_and_bitd_rates`) and its weaker literal consequence (`bitd_literal_rate`).
  - In Theorem `th:nsidhgrates` (`main.tex`, line 1574), the statement writes $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda) \rVert] \le \rho_\lambda(t)$ ($L^1$) instead of the $L^2$ MSE bound $\mathbb{E}[\lVert w_t(\lambda) - w(\lambda) \rVert^2] \le \rho_\lambda(t)$ used in Assumption `ass:new`(i) and lines 1620–1632 of the proof; see `## Formalization Notes` for the formal counterexample (`nsid_bilevel_l1_counterexample`) and amended theorem (`nsid_bilevel_rate`).

## Module Map & Paper Correspondence

| Module | Paper Items (`arXiv:2403.11687v3`) | Key Declarations (`namespace Papers.arxiv_2403_11687`) |
|:--- |:--- |:--- |
| `Excess.lean` | Sec. 2.1 excess def., Lemma `lm:gapprop`, affine compact contractions | `Euc`, `EucSum`, `excess`, `hausdorffDist_eq_max_excess`, `excess_triangle`, `excess_add_le`, `excess_mul_left_le`, `excess_mul_right_le`, `excess_mono_right`, `excess_inv_le`, `excess_block₁_le`, `excess_block₂_le`, `setSupNorm_affineSetMap_le`, `excess_affineSetMap_left_le`, `excess_affineSetMap_right_le`, `existsUnique_fixedPoint_affineCompactMap` |
| `ConservativeDeriv.lean` | Defs. `eq:CD` & `eq:sCD`, Thms. `thm:20240129a` & `thm:20240130a`, Lemma `lm:glolip`, Remark `rm:sumphi` | `IsConservativeDeriv`, `selectionDeriv`, `isDefinableMap_iff_isDefinable_activeIndices`, `isConservativeDeriv_selectionDeriv`, `exists_radius_excess_selectionDeriv_le`, `localJumpConstant`, `glolip_selectionDeriv`, `IsConservativeDeriv.norm_sub_le`, `isConservativeDeriv_comp_slice`, `isConservativeDeriv_sum` |
| `ParametricFixedPoint.lean` | Assump. `ass:lipsel`, `eq:Jimp` & `eq:Jfix`, Lemma `lm:glolipphi`, Remark `rm:sumphi`, Lemma `lm:Jimpfixbound` | `AssLipsel`, `AssLipsel.fixedPointSol`, `AssLipsel.existsUnique_fixedPointSol`, `AssLipsel.impConservativeDeriv`, `AssLipsel.fixConservativeDeriv`, `AssLipsel.isConservativeDeriv_fixConservativeDeriv`, `AssLipsel.isConservativeDeriv_impConservativeDeriv`, `AssLipsel.glolip_fixedPoint`, `setSupNorm_inv_one_sub_le`, `AssLipsel.setSupNorm_fixConservativeDeriv_le`, `sumSelection_isConservativeDeriv_and_glolip` |
| `DeterministicRates.lean` | `eq:ITD`, `eq:aidfp`, Theorem `th:itdaidrates` | `AssLipsel.itdIterate`, `AssLipsel.itdDeriv`, `AssLipsel.aidfpDeriv`, `AssLipsel.itd_rate_of_glolip`, `AssLipsel.aidfp_rate_of_glolip`, `AssLipsel.itd_and_aidfp_rates` |
| `CompositeChain.lean` | `eq:dphi`, Assump. `ass:contlip`, `eq:20240202a`–`b`, Lemma `lm:lipgt` | `compChainLiftSet`, `isConservativeDeriv_compChainLift`, `AssContlip`, `AssContlip.fixedPointSol`, `AssContlip.impConservativeDeriv`, `AssContlip.fixConservativeDeriv`, `AssContlip.dPhi₂Sel_adjoint_apply_mem_impConservativeDeriv_adjoint`, `AssContlip.lipgt_bound` |
| `StochasticLinearSolver.lean` | Assump. `ass:variance`, Lemma `lm:20240310`, Alg. `alg:lssolver`, Lemma `lm:linsysrate` | `vecVar`, `AssVariance`, `stochFixedPointIterate`, `stochFixedPoint_rate`, `lsSolverIterate`, `linearSystemSol`, `linearSystem_rate` |
| `BilevelDeterministic.lean` | Assump. `ass:elipgradsel`, Lemma `lm:lipE`, `eq:aiditdhg`, Theorem `th:aiditdhgrates` | `AssElipGradsel`, `lipE_bound`, `bilevelObj`, `bilevelFixDeriv`, `bilevelImpDeriv`, `bitdDeriv`, `baidfpDeriv`, `baidfp_and_bitd_rates`, `bitd_literal_rate` |
| `StochasticBatch.lean` | Sec. 5 & App. D mini-batch estimators (`eq:partialphibar`, `eq:derphibar`) and variance bounds | `tBar`, `tDerivBar`, `phiBar`, `dPhi₂Bar`, `DTBar`, `DPhiBar`, `dPhi₂Bar_mem_DPhiBar₂`, `hilbert_minibatch_var_le`, `clm_minibatch_var_le`, `tBar_var_le`, `block₂_tDerivBar_var_le` |
| `StochasticRates.lean` | Assump. `ass:new`, Theorem `th:nsidrate` | `AssNew`, `nsidEst`, `nsid_mse_bound`, `nsid_rate_uniform`, `nsid_rate` |
| `StochasticAlgorithm.lean` | Alg. `alg:nsid`, Theorem `cor:nsidrate` | `nsidOutput`, `nsidOutput_mse_uniform`, `nsid_alg_rate` |
| `BilevelStochastic.lean` | Assumps. `ass:elip` & `ass:Estoch`, Alg. `alg:nsid-bilevel`, Theorem `th:nsidhgrates` | `vecToRow`, `rowToVec`, `compBilevelObj`, `compBilevelFixDeriv`, `compBilevelImpDeriv`, `AssElip`, `AssEstoch`, `eBarDeriv`, `nsidBilevelOutput`, `nsid_bilevel_rate` |
| `NonVacuity.lean` | Semialgebraic ReLU & infinite-product probability witnesses (`d = m = 2`) | `fairCoinMeasure`, `fairCoinSpace`, `sampleAssLipsel`, `sampleAssContlip`, `sampleAssElipGradsel`, `sampleAssVariance`, `nonvacuity_itd_and_aidfp_rates`, `nonvacuity_baidfp_and_bitd_rates`, `nonvacuity_nsid_alg_rate` |
| `BilevelErrata.lean` | Stochastic bilevel non-vacuity & `th:nsidhgrates` $L^1$ counterexample | `sampleBilevelElipGradsel`, `sampleAssElip`, `sampleAssEstoch`, `nonvacuity_nsid_bilevel_rate`, `nsid_bilevel_l1_counterexample` |
