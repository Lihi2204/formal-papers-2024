# ScaleBiO: Scalable Bilevel Optimization for LLM Data Reweighting (`arXiv:2406.19976v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, lemmas, and convergence theory of
**ScaleBiO** (*Scalable Bilevel Optimization for LLM Data Reweighting*) from
`acl_latex.tex` (`arXiv:2406.19976v2`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Mathematical discrepancies verified in `acl_latex.tex`
(`arXiv:2406.19976v2`), together with explicit genuine-carrier counterexamples and repaired
theorems in `Papers.arxiv_2406_19976` (`Papers/arxiv_2406_19976/WitnessesAndErrata.lean` and
`Papers/arxiv_2406_19976/Theorem1Schedules.lean`).

### 1. Missing global lower-boundedness of `ℒ` (`acl_latex.tex:380-390, 937-938`)

- **Issue**: Theorem 1 (`acl_latex.tex:380-390`) assumes only
  Assumption 1 (`acl_latex.tex:343-349`), yet Appendix D
  (`acl_latex.tex:937-938`) introduces `Γ_min^α = min_λ Γ^α(λ)` and relies on `ℒ(λ) - L_min` being
  bounded below. Without an explicit lower-boundedness hypothesis on `ℒ`, `Γ^α` can be unbounded
  below and stationary points need not exist.
- **Counterexample (`Papers.arxiv_2406_19976.erratum_unbounded_bilevelObj_counterexample`)**:
  For `L₁(λ, w) = -λ₀` (`erratumUnboundedL₁`) and `L₂(λ, w) = (1 / 2) ‖w‖²` (`erratumUnboundedL₂`)
  on `EuclideanSpace ℝ (Fin 1)`, all regularity conditions of `ScaleBiOAssumptions` hold with
  `(ℓ₁₀, ℓ₁₁, ℓ₂₁, ℓ₂₂, μ₂) = (0, 0, 1, 0, 1)`, yet `¬ BilevelBoundedBelow erratumUnboundedL₁ erratumUnboundedL₂`
  and `‖∇ℒ(λ)‖² = 1` identically for all `λ` and all `K ≥ 1`.
- **Formalization**: Global lower-boundedness is isolated in `BilevelBoundedBelow L₁ L₂` (implying
  `bddBelow_minimaxReducedObj_of_bilevelBoundedBelow` and `minimaxReducedObj_sub_ciInf_le`), and a
  lower bound `{L_min : ℝ} (hL_min : ∀ l, L_min ≤ bilevelObj L₁ L₂ l)` is carried explicitly in the
  convergence theorems (`Convergence.lean`, `Theorem1Schedules.lean`).

### 2. Shared-minibatch outer gradient variance factor (`acl_latex.tex:825-828`)

- **Issue**: Line 826 of Appendix D expands
  `𝔼[‖∇_λ L_{D_k}^α(λ_k, w_k, u_k) - ∇_λ ℒ^α(λ_k, w_k, u_k)‖² | ℱ_k]` without a cross term between
  the two inner-gradient errors, obtaining `(σ₁² + 2 α² σ₂²) / B`. However, Algorithm 1
  (`acl_latex.tex:301, 308`) draws a single shared training minibatch `D_tr^k` for both `w_k` and
  `u_k`, so the cross term `-2 α² ⟪e₂w, e₂u⟫` need not vanish in conditional expectation.
- **Counterexample (`Papers.arxiv_2406_19976.erratum_sharedBatch_variance_counterexample`)**:
  Taking `L₁(λ, w) = (1 / 2) ‖λ‖²` (`erratumSharedPopL₁`), `L₂(λ, w) = (1 / 2) ‖w‖²`
  (`erratumUnboundedL₂`), and the unbiased shared-batch training perturbation
  `erratumSharedSampleL₂ ξ λ w = (1 / 2) ‖w‖² + r(ξ) λ₀ sin(w₀)` (`B = 1`, symmetric Rademacher
  `r(ξ) = ±1`) at `w₀ = π / 2`, `u₀ = -π / 2`, all standing assumptions, unbiasedness, variances
  (`σ₁ = 0`, `σ₂ = 1`), and validation-training uncorrelatedness hold, while the outer variance
  satisfies `∫ ‖e₁ + α • (e₂w - e₂u)‖² = 4 α² > (σ₁² + 2 α² σ₂²) / B = 2 α²` for every `α > 0`.
- **Formalization**: `condExp_minimax_noise_sq_le_sharedBatch`, `condExp_minimax_lamGrad_var_le_sharedBatch`,
  and `ScaleBiOIterate.condExp_norm_lamGrad_sq_ae_le` prove the valid shared-minibatch bound
  `(σ₁² + 4 α² σ₂²) / B` via `‖e₂w - e₂u‖² ≤ 2 ‖e₂w‖² + 2 ‖e₂u‖²`; when independent training
  minibatches are drawn, `condExp_minimax_noise_sq_le` and `condExp_minimax_lamGrad_var_le` recover
  `(σ₁² + 2 α² σ₂²) / B`. The asymptotic convergence rates are unaffected.

### 3. Printed Theorem 1 exponents `(a, b, c) = (4/7, 5/7, 1/7)` (`acl_latex.tex:380-390, 1012, 1020-1025`)

- **Issue**: Theorem 1 (`acl_latex.tex:380-390`) selects
  `α = Θ(K^{1/7})`, `η_u = η_w = Θ(K^{-4/7})`, `η_λ = Θ(K^{-5/7})` (`a = 4/7, b = 5/7, c = 1/7`)
  and claims an `O(K^{-2/7})` convergence rate. However, in the final display of Appendix D
  (`acl_latex.tex:1020`), the inner-variance term
  `8 K^b · (80 ℓ² η₀ K^{2c} K^{-2a} σ₂² / (7 μ₂ B K^{b - a - c}))` scales as
  `K^{3c - a} = K^{3/7 - 4/7} = K^{-1/7}`, giving `O(1 / K^{2/7} + σ₁² / (B K^{3/7}) + σ₂² / (B K^{1/7}))`
  rather than `O(K^{-2/7})` whenever `σ₂ > 0` and `B = O(1)`.
- **Counterexample (`Papers.arxiv_2406_19976.erratum_appendixD_exponent_evaluation`)**:
  Verifies the exact identity
  `appendixDInnerVarTerm ℓ η₀ μ₂ σ₂ B K (4/7) (5/7) (1/7) = (640 ℓ² η₀ σ₂² / (7 μ₂ B)) / K^{1/7}`
  and proves that at `B = 1`, for arbitrary `ℓ, η₀, μ₂, σ₂ > 0` and any `M : ℝ`, there exists `K ≥ 1`
  for which `M / K^{2/7} < appendixDInnerVarTerm ℓ η₀ μ₂ σ₂ 1 K (4/7) (5/7) (1/7)`, whereas
  `(a, b, c) = (5/7, 5/7, 1/7)` gives exact `K^{-2/7}` scaling.
- **Formalized schedule theorems and repairs (`Theorem1Schedules.lean`)**:
  - Printed schedule rate `O(1 / K^{2/7} + σ₁² / (B K^{3/7}) + σ₂² / (B K^{1/7}))`:
    `bilevel_complexity_theorem1_schedule`, `bilevel_complexity_theorem1_baseSchedule`, and
    `bilevel_complexity_theorem1_random_iterate`.
  - Recovery under large training batch `K^{1/7} ≤ B` or `σ₂ = 0` (`(4/7, 5/7, 1/7)`):
    `bilevel_complexity_two_sevenths_of_batch` and
    `bilevel_complexity_two_sevenths_of_batch_random_iterate`.
  - Recovery under `(a, b, c) = (5/7, 5/7, 1/7)` with `O(K^{-1/7})` warm start (all `B ≥ 1`):
    `bilevel_complexity_two_sevenths_warmStart`, `bilevel_complexity_two_sevenths_warmStart_L2`, and
    `bilevel_complexity_two_sevenths_warmStart_random_iterate`.
  - Unconditional cold-start `O(K^{-1/4})` convergence under `(a, b, c) = (5/8, 3/4, 1/8)` for
    arbitrary `L²` initialization and all `B ≥ 1`: `bilevel_complexity_one_fourth_coldStart`,
    `bilevel_complexity_one_fourth_coldStart_base`, and
    `bilevel_complexity_one_fourth_coldStart_random_iterate`.

### 4. Minor constant, hypothesis, and index discrepancies (`acl_latex.tex`)

- **Theorem 1 (`acl_latex.tex:380-390`) and Appendix D (`acl_latex.tex:856, 958, 1011, 1030, 1042`)**:
  - Line 385 writes `α ≥ ℓ₁₁ / μ₂`, whereas strong convexity of `L₁(λ, ·) + α L₂(λ, ·)` and
    hypergradient bounds require `2 ℓ₁₁ / μ₂ < α` (`ScaleBiOAssumptions` + `hα_gt`).
  - Line 385 writes `η₀ ≤ 8 J / μ₂` and `η₀ / η_λ^0 ≥ 6√2 κ² J`; primal-gap smoothness and the
    Lyapunov descent inequality require `η₀ ≤ 1 / (primalGapSmoothConst ... α₀ + 1)` and
    `ηLam₀ ≤ η₀ / (32 J ((1 / 2 + ℓ₂₁ / μ₂)² + 1) + 4)`.
  - Theorem 1 / Appendix D index iterates `1..K` (`acl_latex.tex:389`) while Algorithm 1 updates
    `0..K-1` (`acl_latex.tex:299`); the formalization uses 0-based `Finset.range K` consistently.
  - Appendix D contains minor algebraic/typographical slips: lines 856–857 and 863–864 write
    `ℓ₁₁²` in place of `ℓ₂₁²` in the `δ_k` term while keeping `ℓ₁₁² + α² ℓ₂₁²` on `r_k`; lines
    958 and 961 (after setting `ℓ = max{ℓ₁₁, ℓ₂₁}` at line 956) replace `ℓ₁₁² + α² ℓ₂₁²` by
    `K^{2c} ℓ²`, dropping a factor of `2` and the `ℓ₁₁²` term; line 1011 (and line 1019, carried
    from lines 864, 943, 994, 1004, 1010) omits `1/B` on the entire outer-variance term
    `(σ₁² + K^{2c} σ₂²)` (and drops the factor `2` on `K^{2c} σ₂²`); line 1030 writes `κ` in place
    of `ℓ² / μ₂` (dropping a factor of `ℓ`) and omits `K^{-(b-a-c)}`; and line 1042 bounds
    `1 / α ≤ μ₂ / ℓ₁₁` from `α ≥ ℓ₁₁ / μ₂` (which fails when `ℓ₁₁ = 0`). All constants and
    denominators are tracked explicitly without these slips in `Convergence.lean` and
    `Theorem1Schedules.lean`.
- **Lemma 4 (`acl_latex.tex:744-750`)**: omits positivity (`α > 0`) and
  existence/strong-convexity assumptions on `α`; formalized cleanly both for any `α > 0` admitting a
  minimizer (`norm_sub_lowerOpt_le_of_isMinOn`) and unconditionally for `2 ℓ₁₁ / μ₂ < α`
  (`norm_penalizedOpt_sub_lowerOpt_le`).
- **Lemma 5 (`acl_latex.tex:752-759`)**: part (ii) writes Lipschitz
  constant `3 κ`, which uses `1 ≤ κ` (proved for nontrivial `H₂` in `one_le_condNum`; trivial when
  `H₂` is subsingleton in `lipschitz_penalizedOpt`, with exact constant `1 + 2 (ℓ₂₁ / μ₂)` in
  `norm_penalizedOpt_sub_le`).
- **Lemma 6 (`acl_latex.tex:771-779`)**: states an unused
  hypothesis `α > 2 ℓ_{f,1} / μ_g` (though `w_*(λ)` does not depend on `α`) and writes Lipschitz
  constant `O((κ² / μ₂)(ℓ₂₁ + 1))`; implicit differentiation gives exact
  `(ℓ₂₂ / μ₂)(1 + ℓ₂₁ / μ₂)² ≤ κ (1 + κ)²` (`norm_fderiv_lowerOpt_sub_le`,
  `lipschitz_fderiv_lowerOpt_condNum`).

## Source & Attribution

- **Title**: *ScaleBiO: Scalable Bilevel Optimization for LLM Data Reweighting*
- **Author(s)**: Rui Pan, Dylan Zhang, Hanning Zhang, Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang
- **Copyright**: Copyright © 2025 Rui Pan, Dylan Zhang, Hanning Zhang, Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19976 (`arXiv:2406.19976v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Problem formulation (1) and hypergradient
  identity (2) (Section 1, `acl_latex.tex:187-205`), softmax data reweighting
  (Section 3.1, `acl_latex.tex:272-292`), minimax penalty reformulation, Assumption 1, and Lemma 1
  equivalence bounds (Section 3.2, `acl_latex.tex:316-360`), Algorithm 1 stochastic
  block-coordinate minimax updates (Section 3.3, `acl_latex.tex:363-366`, algorithm float at
  `acl_latex.tex:294-313`), block partitions and Theorem 1 convergence and schedule analyses
  (Section 3.4, `acl_latex.tex:373-392`, with amended Theorem 1 schedules documented in
  `## Formalization Notes`), Lemmas 2–6 (Appendix C, `acl_latex.tex:726-780`), and the
  minibatch noise bounds and complete Lyapunov descent proof (Appendix D, `acl_latex.tex:783-1045`).
- **Non-theorem empirical content**: The literature comparison table in Section 2 (Table 1,
  `acl_latex.tex:235`), Sections 4–6 (`acl_latex.tex:397-622`, empirical LLM data-reweighting
  experiments, discussion, conclusion, figures `Image/{denoise,multilingual,ift}.pdf`, Tables 2–6),
  unnumbered `Limitations` and `Ethical Considerations` (`acl_latex.tex:624-636`), and
  Appendices A–B (`acl_latex.tex:651-724`, dataset and hyperparameter details, Tables 7–11) are
  experimental evaluations rather than mathematical definitions or theorems and are excluded.
- **Repaired formalization notes**: Three minor mathematical discrepancies found in `arXiv:2406.19976v2`
  — missing global lower-boundedness of `ℒ`, a shared-minibatch variance factor (`4 α²` vs `2 α²`),
  and the `O(σ₂² / (B K^{1/7}))` scaling of the printed `(4/7, 5/7, 1/7)` exponents — are witnessed
  by explicit counterexamples and proved with adjusted formulations; see `## Formalization Notes`.

## Module Map

All declarations live strictly in `namespace Papers.arxiv_2406_19976` and are re-exported by
`Papers/arxiv_2406_19976.lean`.

| Module | Contents | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2406_19976.lean` | Public umbrella export | Re-exports all 10 leaves |
| `Defs.lean` | Bilevel problem, minimax penalty, softmax data reweighting, Assumption 1 | `ScaleBiOAssumptions`, `BilevelBoundedBelow`, `lowerOpt`, `bilevelObj`, `minimaxPenalty`, `upperEnvelope`, `penalizedOpt`, `minimaxReducedObj`, `dataReweightInnerObj` (with canonical `InformationTheory.softmax`, `Optimization.gradFst`, `Optimization.gradSnd`) |
| `MinimaxProperties.lean` | Slice smoothness, Lemma 2, saddle characterization, Lemma 4, Lemma 5 | `strongConcaveOn_minimaxPenalty_u`, `strongConvexOn_minimaxPenalty_w`, `existsUnique_isMaxOn_minimaxPenalty`, `existsUnique_isMinOn_penalized`, `norm_penalizedOpt_sub_lowerOpt_le`, `abs_bilevelObj_sub_minimaxReducedObj_le`, `lipschitz_lowerOpt`, `lipschitz_penalizedOpt` |
| `BlockCoordinate.lean` | Orthogonal block partitions and conditional variance bounds | `OrthogonalBlockPartition`, `blockPartitionOfMap`, `condExp_embed_proj_ae_eq`, `condExp_norm_embed_proj_sq_ae_eq`, `condExp_minimax_noise_sq_le`, `condExp_minimax_noise_sq_le_sharedBatch` |
| `Algorithm.lean` | Algorithm 1 stochastic minimax trajectory and one-step moment bounds | `ScaleBiOIterate`, `condExp_minimax_lamGrad_var_le`, `condExp_lamGrad_ae_eq`, `condExp_norm_lamGrad_sq_ae_le`, `condExp_uUpdate_ae_eq`, `condExp_norm_uUpdate_sq_ae_le`, `condExp_wUpdate_inner_ae_eq`, `condExp_norm_wUpdate_sq_ae_le` |
| `ImplicitArgmin.lean` | Block Hessian bridges (`Optimization.hess*`), implicit differentiation of argmins, eq. (2), Lemma 6 | `hasFDerivAt_lowerOpt`, `hasGradientAt_bilevelObj`, `gradient_bilevelObj_eq`, `norm_fderiv_lowerOpt_sub_le`, `lipschitz_fderiv_lowerOpt_condNum`, `hasFDerivAt_penalizedOpt`, `norm_mul_fderiv_penalizedOpt_sub_lowerOpt_le` |
| `HypergradRegularity.lean` | Envelope gradient of `Γ^α`, Lemma 3 smoothness, Lemma 1 equivalence | `gradient_minimaxReducedObj_eq`, `norm_gradient_bilevelObj_sub_minimaxReducedObj_le`, `smoothnessConstantGamma`, `norm_hessianOperator_minimaxReducedObj_le`, `hasLipschitzGrad_minimaxReducedObj`, `bilevel_minimax_equivalence`, `bilevel_minimax_equivalence_condNum` |
| `InnerGap.lean` | Danskin smoothness, PL bounds, and one-step auxiliary gap descent | `minL₂Obj`, `hasLipschitzGrad_minL₂Obj`, `auxGap`, `two_mul_auxGap_le_norm_gradSnd_sq`, `ScaleBiOIterate.condExp_auxGap_step_ae_le`, `primalGap`, `mul_primalGap_le_norm_wGrad_sq`, `norm_outerGrad_mismatch_sq_le`, `minimaxReducedObj_sub_ciInf_le` |
| `Convergence.lean` | Joint smoothness of `F`, Lyapunov potential telescoping, parametric rate | `primalGapSmoothConst`, `hasLipschitzGrad_prodEval_primalGap`, `ScaleBiOIterate.condExp_primalGap_step_ae_le`, `ScaleBiOIterate.condExp_minimaxReducedObj_step_ae_le`, `ScaleBiOIterate.integral_lyapunovPotential_succ_le`, `bilevel_complexity_parametric`, `bilevel_complexity_power_schedule` |
| `Theorem1Schedules.lean` | Initial gap elimination, Theorem 1 schedules, repairs, and random-iterate bounds | `bilevel_complexity_power_schedule_initBound`, `bilevel_complexity_theorem1_schedule`, `bilevel_complexity_theorem1_baseSchedule`, `bilevel_complexity_two_sevenths_of_batch`, `bilevel_complexity_two_sevenths_warmStart`, `bilevel_complexity_two_sevenths_warmStart_L2`, `bilevel_complexity_one_fourth_coldStart`, `bilevel_complexity_random_iterate_eq`, `bilevel_complexity_theorem1_random_iterate`, `bilevel_complexity_two_sevenths_of_batch_random_iterate`, `bilevel_complexity_two_sevenths_warmStart_random_iterate`, `bilevel_complexity_one_fourth_coldStart_random_iterate` |
| `WitnessesAndErrata.lean` | Non-degenerate Euclidean/stochastic witnesses and formalization notes counterexamples | `witness_softmax_dataReweighting_fin2`, `witnessL₁_L₂_assumptions`, `witnessL₁_L₂_boundedBelow`, `witnessScaleBiOIterate`, `witness_joint_nonvacuity`, `erratum_unbounded_bilevelObj_counterexample`, `erratum_sharedBatch_variance_counterexample`, `erratum_appendixD_exponent_evaluation` |

## Source Correspondence

From `acl_latex.tex` (`arXiv:2406.19976v2`):

- **Bilevel Problem (1) and Hypergradient (2) (Section 1, `acl_latex.tex:187-205`)**:
  `lowerOpt`, `bilevelObj`, `hasFDerivAt_lowerOpt`, `hasGradientAt_bilevelObj`, `gradient_bilevelObj_eq`.
- **Data Reweighting Formulation (Section 3.1, `acl_latex.tex:272-292`)**:
  `InformationTheory.softmax`, `dataReweightInnerObj`, `strongConvexOn_dataReweightInnerObj`,
  `hasLipschitzGrad_dataReweightInnerObj`.
- **Minimax Reformulation (4)–(8) and Assumption 1 (Section 3.2, `acl_latex.tex:316-349`)**:
  `minimaxPenalty`, `upperEnvelope`, `penalizedOpt`, `minimaxReducedObj`, `ScaleBiOAssumptions`,
  `isMaxOn_minimaxPenalty_lowerOpt`, `existsUnique_isMaxOn_minimaxPenalty`,
  `upperEnvelope_eq_sSup_minimaxPenalty`, `existsUnique_isMinOn_penalized`,
  `minimaxReducedObj_eq_sInf_upperEnvelope`.
- **Lemma 1 (Section 3.2, `acl_latex.tex:351-359`)**:
  `abs_bilevelObj_sub_minimaxReducedObj_le`, `norm_gradient_bilevelObj_sub_minimaxReducedObj_le`,
  `norm_hessianOperator_minimaxReducedObj_le`, `bilevel_minimax_equivalence`,
  `bilevel_minimax_equivalence_condNum`.
- **Algorithm 1 (Section 3.3, `acl_latex.tex:294-313, 363-366`) and Block Partition (Section 3.4, `acl_latex.tex:373-377`)**:
  `OrthogonalBlockPartition`, `blockPartitionOfMap`, `ScaleBiOIterate`.
- **Theorem 1 (`acl_latex.tex:380-390`)**:
  `bilevel_complexity_theorem1_schedule` and `bilevel_complexity_theorem1_random_iterate` formalize
  the exact complexity rate of the printed `(K^{1/7}, K^{-4/7}, K^{-5/7})` schedule (`O(1 / K^{2/7} + σ₁² / (B K^{3/7}) + σ₂² / (B K^{1/7}))`);
  `bilevel_complexity_two_sevenths_of_batch*`, `bilevel_complexity_two_sevenths_warmStart*`, and
  `bilevel_complexity_one_fourth_coldStart*` formalize the repaired `O(K^{-2/7})` and
  unconditional `O(K^{-1/4})` convergence bounds.
- **Appendix C (`acl_latex.tex:726-780`)**:
  - Lemma 2: `strongConcaveOn_minimaxPenalty_u`, `strongConvexOn_minimaxPenalty_w`.
  - Lemma 3: `smoothnessConstantGamma`, `hasLipschitzGrad_minimaxReducedObj`.
  - Lemma 4: `norm_penalizedOpt_sub_lowerOpt_le`, `norm_sub_lowerOpt_le_of_isMinOn`.
  - Lemma 5: `lipschitz_lowerOpt`, `lipschitz_penalizedOpt`.
  - Lemma 6: `norm_fderiv_lowerOpt_sub_le`, `lipschitz_fderiv_lowerOpt_condNum`.
- **Appendix D (`acl_latex.tex:783-1045`)**:
  Formalized across `BlockCoordinate.lean`, `Algorithm.lean`, `InnerGap.lean`, `Convergence.lean`,
  and `Theorem1Schedules.lean`.
