# Formalization of `arXiv:2402.06412` (`MARINA-P` & `M3`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:
Kaja Gruntkowska, Alexander Tyurin, and Peter Richtárik,
*Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex Distributed
Optimization under Function Similarity*, `arXiv:2402.06412v2` (published 2024-02-09).

## Source & Attribution

- **Title**: *Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex Distributed Optimization under Function Similarity*
- **Author(s)**: Kaja Gruntkowska, Alexander Tyurin, Peter Richtárik
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2402.06412 (`arXiv:2402.06412v2`); arXiv math.OC
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`; https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, algorithms, lemmas, propositions, theorems, corollaries, and
counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s, across `Papers.arxiv_2402_06412`,
[`PaperLib/Optimization/FirstOrder/ZeroChain.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/ZeroChain.lean),
and the newly added cyclic worker decomposition leaf
[`PaperLib/Optimization/FirstOrder/DistributedZeroChain.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/DistributedZeroChain.lean).

* **Mathematical scope covered**: All mathematical definitions, assumptions, algorithms (`MARINA-P`,
  `M3`, and lower-bound communication protocols), lemmas, theorems, corollaries, theoretical
  remarks, and separation examples in Sections 1–5 and Appendices A–E, G, and H of
  `neurips_2024.tex`.
* **Repaired source statements**: Three compiled statements (the zero-respecting algorithm class
  $\mathcal{A}_{\mathrm{zr}}$ definition item 4 in Appendix G, Example A.4 in Appendix A, and
  Lemma C.1 / $L_A^2 + L_B^2 \le L_{\max}^2$ simplifications in `M3` complexity bounds) require
  clarifications documented with formal standard-Lean-axioms counterexamples and repaired
  statements in [Formalization Notes](#formalization-notes). (We also silently follow two clear
  typesetting intentions: `M3` rather than `MARINA-P` in the prose of Theorem 5.1 per the Remark in
  Appendix E.1, and $\nabla f_i(z_i^{t+1})$ in line 11 of Algorithm 3 matching Equation (14).)
* **Non-mathematical empirical sections**: Section 6 (Experimental Highlights) and Appendix F
  (additional numerical experiments on `M3`, autoencoders, and quadratic $(L_A, L_B)$ benchmarks,
  including Figures 1–6 and the Python benchmark matrix-generation procedure Algorithm 4), together
  with the NeurIPS Paper Checklist, present numerical Python experiments rather than mathematical
  claims and are outside formal theorem scope.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2402_06412.lean`](Papers/arxiv_2402_06412/) | Root export importing all 13 `Papers.arxiv_2402_06412` modules |
| [`Defs.lean`](Papers/arxiv_2402_06412/Defs.lean) | Distributed objective, global/local smoothness, lower-boundedness, Functional `(L_A, L_B)` inequality, PŁ condition (bridged to `TauCeti.IsPolyakLojasiewicz`), communication costs, `vecSupportCard`, Young/PAGE/step-size lemmas |
| [`CompressorCalculus.lean`](Papers/arxiv_2402_06412/CompressorCalculus.lean) | Compression classes (`𝕌(ω)`, `𝕌(A, B)`, `ℙ(θ)`, `𝔹(α)`), `IsSparseCompressor`, variance decomposition, sub-σ-algebra independence, and one-step `w`-update expectation bounds |
| [`StochasticExecution.lean`](Papers/arxiv_2402_06412/StochasticExecution.lean) | `MARINA-P` and `M3` state spaces, steps, trajectories, `IsM3Filtration`, adapted measurability, `L^2` regularity, and transmitted coordinate bounds (`marinaPS2WTotalCoords`, `m3TotalCommCoords`) |
| [`StochasticSpaces.lean`](Papers/arxiv_2402_06412/StochasticSpaces.lean) | `Measure.infinitePi` probability space constructions (`exists_marinaP_probSpace_full`, `exists_marinaP_probSpace`, `exists_m3_probSpace`) preserving sparsity, worker equality, and exact averaging |
| [`FunctionalInequality.lean`](Papers/arxiv_2402_06412/FunctionalInequality.lean) | Characterization and sufficient conditions (`L_{\max}`, homogeneous/general quadratics, Hessian similarity `D_i`), plus unit-quadratic counterexamples for unconstrained `L_B` |
| [`Compressors.lean`](Papers/arxiv_2402_06412/Compressors.lean) | `PermK` (`d = q n` and `1 ≤ d ≤ n`), `RandK`, subtype `randKSub`, `sameRandKSub`, `indepRandKSub`, `TopK`, homogeneous-quadratic GD equivalence, Cauchy non-integrability, heavy-tailed `ℙ(0) \ ⋃ U(A, B)` separation, and `(ω, θ)` lemmas |
| [`PaperLib/Optimization/FirstOrder/ZeroChain.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/ZeroChain.lean) | Reusable Carmon–Duchi–Hinder–Sidford / Arjevani et al. zero-chain objective `Optimization.arjevaniHardChain` (`Δ^0 = 12`, `l_1 = 152`, `γ_∞ = 23`) and `Optimization.progressIndex` |
| [`PaperLib/Optimization/FirstOrder/DistributedZeroChain.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/DistributedZeroChain.lean) | Strict pre-discovery unit gradient lower bound and cyclic `n`-worker block decomposition `Optimization.arjevaniHardChainWorker` with `152`-smoothness, `ℓ_∞` bound `23`, and selective unlocking |
| [`LowerBoundProtocol.lean`](Papers/arxiv_2402_06412/LowerBoundProtocol.lean) | Zero-chain scaling, `InFuncClass`, Protocols 1–2, repaired existential zero-respecting class `IsZeroRespecting`, and literal-universal counterexample (`literalUniversal_zeroRespecting_forces_zero`) |
| [`LowerBound.lean`](Papers/arxiv_2402_06412/LowerBound.lean) | Chernoff coordinate-progress bound, i.i.d. Bernoulli coordinate sparsifiers (`bernoulliCoordCompressor_properties` with `IdentDistrib`), and Theorems 3.1, G.2, and G.3 (+ biased `𝔹(α)` remark) |
| [`MarinaP.lean`](Papers/arxiv_2402_06412/MarinaP.lean) | Nonconvex Lyapunov analysis and `s2w` communication complexity for `MARINA-P` (Theorems 4.6, D.1, D.2, D.8; Corollaries 4.7, D.4; quadratic specializations) |
| [`MarinaPPL.lean`](Papers/arxiv_2402_06412/MarinaPPL.lean) | Polyak–Łojasiewicz linear convergence and `s2w` communication complexity for `MARINA-P` (Theorem D.10, Corollaries D.11–D.12) |
| [`M3Lemmas.lean`](Papers/arxiv_2402_06412/M3Lemmas.lean) | `M3` canonical initialization, variance factor `m3StepVarTerm`, Lyapunov potentials, conditional and unconditional one-step recurrences (Lemmas E.4–E.6), and general convergence (Theorem E.1) |
| [`M3.lean`](Papers/arxiv_2402_06412/M3.lean) | `FunctionalInequality.tighten_with_isLocalSmooth`, `m3Beta`, `PermK` + subtype `RandK` probability space, Corollaries E.2–E.3, and Theorem 5.1 |
| [`M3PL.lean`](Papers/arxiv_2402_06412/M3PL.lean) | PŁ linear convergence and bidirectional communication complexity of `M3` (Theorem E.7, Corollaries E.8–E.9), plus joint non-vacuity witness `m3_main_theorems_nonvacuous` |

## Source-to-Lean Correspondence

### Sections 1–2 & Appendix H: Problem Setup, Compression Classes, and Inequalities

| Source item (`neurips_2024.tex`) | Lean declaration(s) |
| :--- | :--- |
| Equation (1) (L160–163), `avgVec` | `avgObj`, `avgVec` (`Defs.lean`) |
| Assumption 1.1 ($L$-smoothness, L165–168) | `IsSmooth` (`Defs.lean`) |
| Assumption 1.2 (lower boundedness, L170–173) | `IsBoundedBelowBy`, `HasLowerBound`, `initGap` (`Defs.lean`) |
| $\varepsilon$-stationary point & w2s/s2w/total comm. cost (Definition 1.3, L175, L184–186) | `IsEpsStationary`, `vecSupportCard`, `commCost`, `totalCommCost`, `bernoulliSparsifierCoords` (`Defs.lean`); `marinaPS2WTotalCoords`, `m3TotalCommCoords` (`StochasticExecution.lean`) |
| Definition 1.4 (unbiased compressors $\mathbb{U}(\omega)$, L189–197) | `Compressor`, `IsUnbiasedCompressor`, `IsSparseCompressor` (`CompressorCalculus.lean`) |
| Assumption 1.5 (local $L_i$-smoothness, L205–208) | `IsLocalSmooth`, `avgSmoothSq`, `maxSmooth` (`Defs.lean`) |
| Assumption 1.6 (independent compressors, L209–212) | `AreIndependentCompressors`, `IsMarinaPRandomness`, `IsM3Filtration`, `IsM3Randomness` (`CompressorCalculus.lean`, `StochasticExecution.lean`) |
| Definition A.2 ($AB$-inequality $\mathbb{U}(A, B)$, L659–667) | `IsABCompressorFamily` (`CompressorCalculus.lean`) |
| Definition A.3 (correlated compressors $\mathbb{P}(\theta)$, L671–678) | `IsCorrelatedCompressorFamily` (`CompressorCalculus.lean`) |
| Definition B.1 (biased compressors $\mathbb{B}(\alpha)$, L766–774) | `IsBiasedCompressor` (`CompressorCalculus.lean`) |
| Young's and elementary inequalities (Appendix H, L2684–2694) | `norm_add_sq_le_one_add_mul`, `norm_sum_sq_le_card_mul_sum_norm_sq`, `one_sub_mul_one_add_half_le`, `one_sub_sq_mul_one_add_half_le`, `one_sub_mul_one_add_two_div_le` (`Defs.lean`) |
| Variance decomposition, tower property, and Jensen's inequality (Appendix H, L2696–2712) | `variance_decomp`, `convex_comb_norm_sq_eq`, conditional independence calculus (`CompressorCalculus.lean`) |
| Lemma H.1 (PAGE descent lemma, L2714–2719), Lemma H.2 (step-size lemma, L2721–2724) | `lemma_page`, `lemma_step_size` (`Defs.lean`) |

### Section 3 & Appendix G: Nonconvex Lower Bounds

| Source item (`neurips_2024.tex`) | Lean declaration(s) |
| :--- | :--- |
| Worst-case zero-chain function & Lemma G.1 (L2452–2480) | `Optimization.arjevaniHardChain` (`ZeroChain.lean`), `Optimization.arjevaniHardChainWorker` (`DistributedZeroChain.lean`); `lemma_worst_function`, `scaledZeroChain`, `scaledZeroChainWorker` (`LowerBoundProtocol.lean`) |
| Protocol 1 (L2488–2507), Protocol 2 (L2635–2649) | `ProtocolAlg`, `protocolRun`, `protocolComprRun` (`LowerBoundProtocol.lean`) |
| Function class $\mathcal{F}_{\delta^0, L}$ (Appendix G, L2511–2515) | `InFuncClass` (`LowerBoundProtocol.lean`) |
| Zero-respecting algorithm class $\mathcal{A}_{\mathrm{zr}}$ (Appendix G, L2517–2544) | `IsZeroRespecting`, `distGDProtocolAlg`, `diffStateProtocolAlg`, `IsZeroRespectingLiteralUniversal`, `literalUniversal_zeroRespecting_forces_zero` (`LowerBoundProtocol.lean`; see [Formalization Notes](#formalization-notes)) |
| Theorem G.2 (generic lower bound, L2548–2552) | `theorem_lower_bound_generic_embed`, `theorem_lower_bound_generic` (`LowerBound.lean`) |
| Theorem G.3 (compressor lower bound, L2651–2656) | `bernoulliCoordCompressor_properties`, `theorem_lower_bound_embed`, `theorem_lower_bound` (`LowerBound.lean`) |
| Theorem 3.1 (main lower bound, L254–257) | `theorem_simple_lower_bound` (`LowerBound.lean`) |
| Remark 3.2 (biased compressor extension, L259–262) | `unbiased_smul_isBiasedCompressor`, `remark_lower_bound_biased` (`LowerBound.lean`) |

### Section 4 & Appendices A–D: Compressors, Functional $(L_A, L_B)$ Inequality, and `MARINA-P`

| Source item (`neurips_2024.tex`) | Lean declaration(s) |
| :--- | :--- |
| Equation (6) (L289–303), Algorithm 1 (`MARINA-P`, L782–812) | `MarinaPState`, `marinaPStep`, `marinaPRun`, `integral_marinaPS2WTotalCoords_le` (`StochasticExecution.lean`); `exists_marinaP_probSpace`, `exists_marinaP_probSpace_full` (`StochasticSpaces.lean`) |
| Definition 4.1 (`PermK`, L329–335), Equation (7) (L339–342), `RandK`, `SameRandK`, `TopK` | `permK`, `permK_avgVec`, `permKSmall`, `permKSmall_avgVec`, `randK`, `randKSub`, `sameRandK`, `sameRandKSub`, `indepRandK`, `indepRandKSub`, `topK`, `topK_isBiasedCompressor`, `permK_isSparseCompressor`, `randKSub_isSparseCompressor` (`Compressors.lean`) |
| Section 4.3 (homogeneous quadratics), Equation (8) (L345–366) | `HasExactAvg`, `marinaPRun_homog_quad_eq_gd`, `marinaPRun_homog_quad_rate`, `marinaPRun_homog_quad_permK_commCost` (`Compressors.lean`) |
| Example A.4 ($\mathbb{P}(0) \not\subseteq \bigcup \mathbb{U}(A,B)$, L683–696) | `TauCeti.Probability.not_integrable_id_cauchyMeasure`, `not_isCorrelatedCompressorFamily_cauchyExample`, `heavyTailCompressor`, `exists_correlated_zero_not_ab` (`Compressors.lean`; see [Formalization Notes](#formalization-notes)) |
| Lemma A.5 (L702–708) | `lemma_theta_same`, `lemma_theta_indep` (`Compressors.lean`) |
| Lemma A.6 (L732–739), biased rescaling (Appendix B, L776) | `sameRandK_mem_U_and_P`, `sameRandKSub_mem_U_and_P`, `indepRandK_mem_U_and_P`, `indepRandKSub_mem_U_and_P`, `permK_mem_U_and_P`, `permKSmall_mem_U_and_P`, `IsUnbiasedCompressor.smul_inv_add_one_isBiasedCompressor` (`Compressors.lean`) |
| Assumption 4.2 (Functional $(L_A, L_B)$ Inequality, L418–425), $n = 1$ case (L431–435), Remark C.2 (L857–865) | `FunctionalInequality`, `FunctionalInequality.to_zero_right`, `FunctionalInequality.isSmooth_avgObj`, `functionalInequality_one_iff` (`Defs.lean`, `FunctionalInequality.lean`) |
| Theorem 4.4 (L436–439), Lemma C.1 (L841–843) | `theorem_a_b_max`, `lemma_lalblmax`, `unitQuad_functionalInequality_counterexample`, `exists_functionalInequality_add_sq_gt_maxSmooth_sq`, `unitQuad_hessianPair_gt_maxSmooth_sq` (`FunctionalInequality.lean`; see [Formalization Notes](#formalization-notes)) |
| Theorem 4.5 (L442–445) | `theorem_a_b_quad_shift`, `theorem_a_b_quad` (`FunctionalInequality.lean`) |
| Theorem 4.8 (L482–491), Remark C.3 (L921–930) | `hessianSimConst`, `hessianSimConst_le_add_avg`, `maxSmooth_le_two_mul_of_le_add_avg`, `theorem_a_b_hess`, `theorem_a_b_hess_tight` (`FunctionalInequality.lean`) |
| Theorem 4.9 (L495–501) | `theorem_gen_quad`, `theorem_gen_quad_smul_one`, `scalar_identity_quad_norms_and_trace` (`FunctionalInequality.lean`) |
| Lemmas D.6–D.7 (L1027–1072) | `lemma_marinap_sum_w_x`, `lemma_w_sum_x`, `lemma_w_sum_x_eq_of_zero` (`MarinaP.lean`) |
| Theorem D.1 (L943–957) | `marinaPLyapunov`, `thm_marinap_gen_a_mul`, `thm_marinap_gen_a` (`MarinaP.lean`) |
| Theorem D.8 (L1131–1141) | `thm_marinap_gen_indep_compressors` (`MarinaP.lean`) |
| Theorem D.2 (L960–981), Remark D.3 | `remark_marinap_gen_unbiased`, `remark_marinap_gen_correlated_zero`, `thm_marinap_gen_3comp` (`MarinaP.lean`) |
| Theorem 4.6 (L453–459) | `thm_marinap_gen` (`MarinaP.lean`) |
| Corollaries D.4 (L993–1003), 4.7 (L460–467), Remark D.5, Equation (12) | `cor_main_corollary_3comp`, `cor_main_corollary`, `remark_comm_complexity_la_zero`, `eq_non_homog_quad`, `eq_non_homog_quad_smul_one` (`MarinaP.lean`) |
| Assumption D.9 (Polyak–Łojasiewicz condition, L1228–1233), Theorem D.10, Corollaries D.11–D.12 | `SatisfiesPLMin`, `satisfiesPLMin_iff_exists_isPolyakLojasiewicz` (`Defs.lean`); `marinaPPLLyapunov` (`MarinaP.lean`); `thm_marinap_pl_gen`, `cor_marinap_pl_perm`, `cor_main_pl_corollary` (`MarinaPPL.lean`) |

### Section 5 & Appendix E: Bidirectional `M3` Theory

| Source item (`neurips_2024.tex`) | Lean declaration(s) |
| :--- | :--- |
| Equation (14) (L529–548), Algorithm 3 (`M3`, L1404–1430) | `M3State`, `m3Step`, `m3Run`, `integral_m3TotalCommCoords_le` (`StochasticExecution.lean`); `exists_m3_probSpace` (`StochasticSpaces.lean`); `m3InitState` (`M3Lemmas.lean`) |
| Lemmas E.4, E.5, E.6 (L1432–1583) | `lemma_pDguBXTkQyk`, `lemma_pDguBXTkQyk_expectation`, `lemma_m3_g_t`, `lemma_m3_z_t`, `m3_delta_one_step` (`M3Lemmas.lean`) |
| Theorem E.1 (L1348–1367) | `m3StepVarTerm`, `m3Lyapunov`, `theorem_mthree_of_mul_le`, `theorem_mthree` (`M3Lemmas.lean`) |
| Corollary E.2 (L1371–1381) | `m3Beta`, `m3StepVarTerm_zero_le`, `cor_mthree_cor_of_sq_le`, `cor_mthree_cor` (`M3.lean`; see [Formalization Notes](#formalization-notes)) |
| Corollary E.3 (L1385–1394) | `permK_randK_m3_probSpace_exists`, `cor_m3_total_comm` (`M3.lean`) |
| Theorem 5.1 (L559–568) | `thm_marinap_gen_m_exact`, `thm_marinap_gen_m` (`M3.lean`) |
| Theorem E.7 (L1832–1851) | `m3PLLyapunov` (`M3Lemmas.lean`), `thm_m3_pl_of_mul_le`, `thm_m3_pl` (`M3PL.lean`) |
| Corollaries E.8 (L1853–1864), E.9 (L1866–1871) | `cor_m3_pl_perm_of_sq_le`, `cor_m3_pl_perm`, `cor_m3_totalcomm_perm` (`M3PL.lean`) |
| Joint non-vacuity sanity check ($n = 2$, $d = 2$ heterogeneous quadratics) | `m3_main_theorems_nonvacuous` (`M3PL.lean`) |

## Formalization Notes

This document records mathematical statement discrepancies identified between the compiled
source preprint (`neurips_2024.tex`,
`arXiv:2402.06412v2`) and the Lean 4 formalization in `Papers.arxiv_2402_06412`, together with
formal counterexamples and repaired formulations proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Quantifier in the Zero-Respecting Algorithm Class ($\mathcal{A}_{\mathrm{zr}}$ in Appendix G)

* **Compiled source location**: `neurips_2024.tex:2525–2541` (definition of $\mathcal{A}_{\mathrm{zr}}$
  in Appendix G, item 4).
* **Discrepancy**: Item 4 quantifies universally over internal oracle-query sequences
  ("For all $\hat{g}^{k+1}_{i,1}, \hat{g}^{k+1}_{i,2}, \ldots$" satisfying the iterative support
  containment condition), requiring
  $\mathrm{supp}(g_i^{k+1}) \subseteq \bigcup_{j=1}^\infty \mathrm{supp}(\hat{g}^{k+1}_{i,j})$.
  Taking $\hat{g}^{k+1}_{i,j} = 0$ for all $j$ trivially satisfies the iterative support containment
  condition and forces $g_i^{k+1} = 0$ and $x^k = 0$ for all $k$ and $i$, excluding distributed
  gradient descent whenever $\nabla f_i(0) \neq 0$.
* **Formal counterexample**: Under the literal universal predicate
  `Papers.arxiv_2402_06412.IsZeroRespectingLiteralUniversal`
  (`Papers/arxiv_2402_06412/LowerBoundProtocol.lean`), the theorem
  `Papers.arxiv_2402_06412.literalUniversal_zeroRespecting_forces_zero`
  (`Papers/arxiv_2402_06412/LowerBoundProtocol.lean`) proves that every worker map satisfies
  `A.L k i G sBar = 0`, every protocol iterate satisfies `protocolRun f A η k ω = 0`, and
  distributed gradient descent `Papers.arxiv_2402_06412.distGDProtocolAlg` is excluded
  whenever `0 < n` and `0 < d`.
* **Resolution**: `Papers.arxiv_2402_06412.IsZeroRespecting`
  (`Papers/arxiv_2402_06412/LowerBoundProtocol.lean`) replaces universal quantification over $\hat{g}$
  with existential quantification (`∃ gHat : ℕ → EuclideanSpace ℝ (Fin d)`), matching standard
  first-order zero-respecting oracle semantics (`isZeroRespecting_distGDProtocolAlg`,
  `isZeroRespecting_diffStateProtocolAlg`) and validating all downstream lower bounds
  (`theorem_lower_bound_generic`, `theorem_lower_bound`, `theorem_simple_lower_bound`,
  `remark_lower_bound_biased`).

### 2. Cauchy Noise in the $\mathbb{P}(0)$ vs. $\mathbb{U}(A, B)$ Separation Example (Example A.4, Appendix A)

* **Compiled source location**: `neurips_2024.tex:683–696` (Example A.4 in Appendix A).
* **Discrepancy**: To separate the correlated compressor class $\mathbb{P}(0)$
  (Definition A.3) from $\bigcup_{A, B \ge 0} \mathbb{U}(A, B)$
  (Definition A.2), Example A.4 sets $n = 2$, $d = 1$, takes independent standard
  Cauchy random variables $\{\zeta_x : x \in \mathbb{R}\}$, and defines
  $C_1(u) = u + \zeta_u$, $C_2(u) = u - \zeta_u$. Because a standard Cauchy variable has no finite
  first moment, $\mathbb{E}[C_i(u)] = u$ is not defined in the Lebesgue sense, so the pair fails
  unbiasedness in Definition A.3.
* **Formal counterexample**: `TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero`
  proves that the canonical standard Cauchy law (`ProbabilityTheory.cauchyMeasure 0 1`) is not
  Lebesgue integrable, and `Papers.arxiv_2402_06412.not_isCorrelatedCompressorFamily_cauchyExample`
  (`Papers/arxiv_2402_06412/Compressors.lean:881`) proves that `cauchyExampleCompressor` does
  not satisfy `IsCorrelatedCompressorFamily cauchyProdMeasure θ` for any `θ : ℝ`.
* **Resolution**: Replacing Cauchy noise with i.i.d. symmetric heavy-tailed ($L^1 \setminus L^2$)
  noise $(\pm 2^k) e_0$ weighted by $(3 / 4) (1 / 4)^k$ (`heavyTailLaw`, `heavyTailCompressor`,
  `Papers/arxiv_2402_06412/Compressors.lean:922–984`) preserves deterministic restoration
  $(C_0(u) + C_1(u)) / 2 = u$ and finite unbiasedness $\mathbb{E}[C_i(u)] = u$
  (`heavyTailCompressor_isCorrelatedCompressorFamily_zero`) while failing finite second-moment
  $AB$-boundedness for all $A, B \in \mathbb{R}$ (`not_isABCompressorFamily_heavyTailCompressor`),
  proving the intended separation $\mathbb{P}(0) \not\subseteq \bigcup_{A, B} \mathbb{U}(A, B)$ in
  `Papers.arxiv_2402_06412.exists_correlated_zero_not_ab`
  (`Papers/arxiv_2402_06412/Compressors.lean:1095`).

### 3. Arbitrary $(L_A, L_B)$ Pairs vs. $L_A^2 + L_B^2 \le L_{\max}^2$ in `M3` Bounds (Lemma C.1)

* **Compiled source location**: `neurips_2024.tex:841–843` (Lemma C.1), Theorem 5.1
  (`neurips_2024.tex:559–568`), Corollary E.2 (`neurips_2024.tex:1371–1381`),
  Corollary E.3 (`neurips_2024.tex:1385–1394`),
  Corollary E.8 (`neurips_2024.tex:1853–1864`), and Corollary E.9
  (`neurips_2024.tex:1866–1871`).
* **Discrepancy**: Lemma C.1 proves that local $L_i$-smoothness implies the
  *existence* of some pair $(L_A, L_B)$ satisfying Assumption 4.2 and
  $L_A^2 + L_B^2 \le L_{\max}^2$ (specifically $(L_{\max}, 0)$), not that an arbitrary valid pair
  $(L_A, L_B)$ obeys $L_A^2 + L_B^2 \le L_{\max}^2$ or $L_B \le \sqrt{2} L_{\max}$. In the `M3`
  rate simplifications (Theorem 5.1, Corollaries E.2–E.3, and Corollaries E.8–E.9), replacing $L$
  and $L_B$ by $L_{\max}$ requires bounds on $L$ and $L_B$ relative to $L_{\max}$: while
  $L \le L_{\max}$ holds automatically from local $L_i$-smoothness, $L_A^2 + L_B^2 \le L_{\max}^2$
  (and even $L_B \le \sqrt{2} L_{\max}$) need not hold for arbitrary valid pairs $(L_A, L_B)$—nor
  does $L_A^2 + L_B^2 \le L_{\max}^2$ always hold for the canonical Hessian/quadratic pair produced
  by Theorem 4.8 and Theorem 4.9.
* **Formal counterexamples**: On the two-worker unit quadratic family
  $f_i(x) = \frac{1}{2} \|x\|^2$ ($n = 2$, $d = 1$, $L_i = 1$, $L_{\max} = 1$, $L = 1$,
  $\mu = 1$):
  * `Papers.arxiv_2402_06412.unitQuad_functionalInequality_counterexample` and
    `Papers.arxiv_2402_06412.exists_functionalInequality_add_sq_gt_maxSmooth_sq`
    (`Papers/arxiv_2402_06412/FunctionalInequality.lean:743,796`) prove that all standing
    smoothness, lower-bound, and Polyak–Łojasiewicz assumptions hold, while
    `FunctionalInequality 0 LB f` holds for every `LB ≥ 1` (violating $0^2 + L_B^2 \le L_{\max}^2$
    for all $L_B > 1$).
  * `Papers.arxiv_2402_06412.unitQuad_hessianPair_gt_maxSmooth_sq`
    (`Papers/arxiv_2402_06412/FunctionalInequality.lean:811`) proves that the canonical
    Hessian/quadratic pair $(L_A, L_B) = (0, \sqrt{2})$ from Theorem 4.8 and
    Theorem 4.9 satisfies $L_B \le \sqrt{2} L_{\max}$ while having
    $L_A^2 + L_B^2 = 2 > 1 = L_{\max}^2$.
* **Resolution**: Both literal constrained versions (`cor_mthree_cor_of_sq_le`,
  `cor_m3_pl_perm_of_sq_le`, and `thm_marinap_gen_m` assuming $L \le L_{\max}$ and
  $L_B \le \sqrt{2} L_{\max}$) and unconditional tightened versions via
  `Papers.arxiv_2402_06412.FunctionalInequality.tighten_with_isLocalSmooth` (which refines any
  valid pair $(L_A, L_B)$ into $(\sqrt{2} \min(L_A, L_{\max}), \sqrt{2} L_{\max})$ under local
  $L_i$-smoothness) are proved in `Papers/arxiv_2402_06412/M3.lean` and
  `Papers/arxiv_2402_06412/M3PL.lean` (`cor_mthree_cor`, `cor_m3_total_comm`,
  `thm_marinap_gen_m_exact`, `cor_m3_pl_perm`, `cor_m3_totalcomm_perm`), alongside the joint
  non-vacuity witness `Papers.arxiv_2402_06412.m3_main_theorems_nonvacuous`
  (`Papers/arxiv_2402_06412/M3PL.lean:717`).
