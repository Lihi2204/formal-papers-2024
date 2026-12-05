# Learning with Linear Function Approximations in Mean-Field Control (`arXiv:2408.00991`)

Lean 4 formalization of Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function
Approximations in Mean-Field Control*, JMLR 26 (2025), 1–38 (`arXiv:2408.00991`).

## Formalization Notes

All line numbers and labels below refer to the compiled source
`decentralized_mean_field_JMLR_final.tex` of Erhan Bayraktar and
Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field Control*, JMLR 26 (2025),
1–38 (`arXiv:2408.00991`). Each discrepancy recorded here has a compiling Lean 4 counterexample
under the paper's standing assumptions alongside the sharpened repair proved under standard Lean
axioms.

### 1. Dobrushin Coefficient Minorization Direction (Section 1.3, lines 408–412)

- **Compiled statement**: Section 1.3 claims that if there exists `x^* ∈ X` such that
  `T(x^* | x, u, μ) < 1 - α` for all `x, u, μ`, then `δ_T ≤ 1 - α < 1`.
- **Counterexample**: An upper bound `< 1 - α` allows `T(x^* | ·) = 0` everywhere, which does not
  prevent transitions from concentrating on disjoint states. In
  `BasicStabilityAndExamples.lean` (`counterexample_dobrushin_lt_one_sub`), on `X = Fin 3`,
  `U = Fin 1` with `T(· | 0, 0, μ) = δ_1` and `T(· | 1, 0, μ) = T(· | 2, 0, μ) = δ_2`, we have
  `T(0 | x, u, μ) = 0 < 1 - 1/2` for all `x, u, μ`, while `δ_T = 1`.
- **Formalization**: Replacing the upper bound by the uniform lower minorization hypothesis
  `α ≤ T(x^* | x, u, μ)` for all `x, u, μ` yields `mfcDobrushinCoeff T ≤ 1 - α`
  (`mfcDobrushinCoeff_le_one_sub_of_minorized`).

### 2. Local vs. Coordinated Optimal Policies in Theorem 1(ii) (Section 1.4, lines 496–501)

- **Compiled statement**: Theorem 1(ii) (lines 496–501) asserts that from an optimal stationary
  policy `g^*` of the empirical measure-valued MDP, every agent `i` can construct a local policy
  `γ^i : X × P_N(X) → U` such that the resulting team policy
  `γ = {γ^1, ..., γ^N}` attains the optimal team cost `J_β^N(x_0, γ) = J_β^{N,*}(x_0)`.
- **Counterexample**: When multiple agents share the same local state `x^i ∈ X` while
  the optimal joint action empirical distribution `g^*(μ_x)` splits those agents across different
  actions, local policies depending only on `(i, x^i, μ_x)` cannot coordinate ties across agents
  occupying that state (even allowing agent-specific randomization). In
  `FinitePopulationLimit.lean` (`counterexample_thm1_1_local_policy`), for `N = 3`, `X = Fin 3`,
  `U = Fin 2`, `x_0 ≡ 2`, Lipschitz kernel `K_f = 0` (absorbing at `0`, moving to `u` from `1`,
  uniform on `{0, 1}` from `2`), and Lipschitz stage cost `c(x, u, μ) = |μ(0) - 2/3|` (`K_c = 1`,
  `|c| ≤ 2/3`), every randomized local policy family
  `γLoc : Fin 3 → Fin 3 → PMF (Fin 3) → PMF (Fin 2)` satisfies
  `vecTeamOptCost 3 T c β x_0 < vecTeamCost 3 T c β x_0 ...` for all `0 < β < 1`: after step 1,
  all three permutations of `(1, 1, 0)` share `μ = (1/3) δ_0 + (2/3) δ_1`, and no assignment of
  probabilities `(p_0, p_1, p_2) ∈ [0, 1]^3` makes all three agent pairs choose distinct actions
  simultaneously (`∑_{i < j} (p_i p_j + (1 - p_i)(1 - p_j)) ≥ 3/4 > 0`).
- **Formalization**: Extracting coordinated vector-state policies `γCoord : Fin N → (Fin N → X) → U`
  satisfying `mkEmpState (fun i ↦ (xVec i, γCoord i xVec)) = gStar (mkEmpState xVec)` recovers
  exact team optimality `vecTeamCost ... = vecTeamOptCost ...` (`thm1_1_optimal_stationary_policy`
  in `FinitePopulationMDP.lean`).

### 3. Geometric Series Formula in Example 2 (Section 1.6, line 645)

- **Compiled statement**: Line 645 evaluates `K_β(μ_0, \hat{g}) = ∑_{t=1}^∞ β^t (1/4)` as
  `β / (1 - 4β) > 0`.
- **Note**: For `0 < β < 1`, the geometric series sums to `β / (4(1 - β))`. At `β = 1/2`,
  `β / (1 - 4β) = -1/2 < 0`, whereas the actual series equals `1/4 > 0` (`ex2_typo_witness` in
  `BasicStabilityAndExamples.lean`).
- **Formalization**: Proved the exact cost identity `infPolicyCost ex2T ex2Cost β ex2Mu0 ex2GHat = β / (4 * (1 - β))`
  and positivity for `0 < β < 1` (`infPolicyCost_ex2GHat_eq`, `infPolicyCost_ex2GHat_pos`).

### 4. Feature Matrix Orientation in Coordinated Least Squares (Section 2.1, lines 763–771; Section 3.1, line 1029)

- **Compiled statement**: Lines 763–771 define `A_{(x,u)} ∈ ℝ^{d × M_x}` with columns
  `Φ_{(x,u)}(μ_1), ..., Φ_{(x,u)}(μ_{M_x})`, assume `A_{(x,u)}` has linearly independent columns
  (repeated at line 1029), and write `θ_{(x,u)} = (A_{(x,u)}ᵀ A_{(x,u)})⁻¹ A_{(x,u)}ᵀ b_{(x,u)}`
  for `b_{(x,u)} ∈ ℝ^{M_x}` and `θ_{(x,u)} ∈ ℝ^d`.
- **Counterexample**: When `d < M_x`, any `d × M_x` real matrix has column rank at most `d < M_x`,
  so its columns cannot be linearly independent and `A_{(x,u)}ᵀ A_{(x,u)} ∈ ℝ^{M_x × M_x}` is
  singular (`not_linearIndependent_cols_of_lt`, `not_isUnit_transpose_mul_self_of_lt` in
  `LinearApproximation.lean`, and concrete `d = 2, M_x = 3` witness `least_squares_witness` in
  `LinearApproxWitnesses.lean`). Furthermore, matching `b_{(x,u)} ∈ ℝ^{M_x}` and `θ_{(x,u)} ∈ ℝ^d`
  requires `A_{(x,u)}` to have `M_x` rows and `d` columns.
- **Formalization**: Transposing `A_{(x,u)}` to `ℝ^{M_x × d}` (with rows `Φ_{(x,u)}(μ_j)ᵀ`,
  `designMatrix`) makes `A_{(x,u)}ᵀ A_{(x,u)} ∈ ℝ^{d × d}` positive definite and invertible
  whenever the feature columns are linearly independent, giving exact recovery when `d ≤ M_x`
  (`lsCoeff_mulVec_eq`, `coord_exact_linear_model_recovery`).

### 5. Markovian Ergodicity, Step-Size Assumptions, and Decoupling in Proposition 2.1, Corollary 6, and Corollary 9 (Section 2.2, lines 796–806, 870–899; Section 2.3; Appendix A, line 1679)

- **Compiled statement**: Assumption 2.3 (lines 796–806) and Proposition 2.1 (lines 870–885) state only marginal total-variation convergence `‖Pr(S_t ∈ ·) - π(·)‖_{TV} ≤ K ρ^t` rather than uniform geometric ergodicity, allow `∑ α_t = ∞` and `∑ α_t² < ∞` a.s. without constraining predictability/total variation of `(α_t)`, and Corollary 6 (lines 891–899) inherits this marginal hypothesis when invoking Proposition 2.1. Similarly, Corollary 9 (Section 2.3) invokes Proposition 2.1 under Assumption 2.4 (`finAgentExploreKernel` irreducible and aperiodic) with general visit-time step sizes. In Appendix A, line 1679 bounds `E[‖k(s_t) - k(\hat{s}_t)‖ · ‖v_t‖²]` by `E[‖k(s_t) - k(\hat{s}_t)‖] E[‖v_t‖²]` as if `v_t` and `s_t` were independent, and line 1682 assumes `‖v_t‖ ≥ 1` w.l.o.g.
- **Counterexamples**:
  - **Marginal TV convergence in Proposition 2.1**: Under the literal marginal TV hypothesis, the stationary identity chain on `Bool` (`S_t ≡ S_0` with `S_0 ~ (1/2) δ_false + (1/2) δ_true`) satisfies `‖Pr(S_t ∈ ·) - π‖_{TV} = 0 ≤ 1 · (1/2)^t`, `‖k‖ ≤ 1`, `|h| ≤ 1`, and `α_t = 1 / (4(t + 1))` (with `∑ α_t = ∞`, `∑ α_t² < ∞`), yet `min_v G(v) = 1/4` while `G(v_t) → 1/2` and `G_t(v_t) → 1/2` on every outcome (`prop_sgd_literal_counterexample` in `ErgodicSGDPoisson.lean`).
  - **Predictable random step sizes in Proposition 2.1**: Even on the uniformly Doeblin-ergodic 2-state Markov chain `(Bool, uniformBoolMeasure, κ_bias)` (`κ_bias b {b} = 3/4`, `κ_bias b {!b} = 1/4`, `IsDoeblinMinorized κ_bias (1/2) uniformBoolMeasure`, `tvDist ((κ_bias ^ t) s) uniformBoolMeasure ≤ 2 · (1/2)^t`) with bounded `‖ceK‖ ≤ 1` and `|h_rad| ≤ 1`, `ℱ_{t-1}`-predictable random step sizes `α_rand` (`0 ≤ α_rand t ω`, `∑ α_rand t ω ^ 2 < ∞` everywhere, and `∑ α_rand t ω = ∞` a.s., constructed by state-gated Rademacher steps) steer `v_t → (1/2) !₂[1]` a.s., so `G(v_t) → 5/4` and `G_t(v_t) → 5/4` a.s. while `min_v G(v) = G(0) = 1` (`prop_sgd_random_alpha_counterexample` in `ErgodicSGDPoisson.lean`).
  - **Marginal TV convergence in Corollary 6**: On `W = Fin 1`, `X = Fin 3`, `U = Fin 1`, `d = 1` with invariant exploration measure `P = (1/2) δ_{μ₀} + (1/2) δ_{μ₁}` (`P_0 = trainedMeasureInf P 0 = P`, `0 < minGramEigenvalue = 1`), the full coupled exploration chain `infExploreCoupledKernel` and its `(0, 0)`-watched `returnKernel` are both strictly stationary (zero marginal TV distance at every step, `L = 2, δ_hit = 1/2`), and the visit-time Robbins–Monro step sizes `α_t` satisfy `∑ α_t = ∞, ∑ α_t² < ∞` a.s. with bounded variation (`β k = 1 / (2(k+1))`), yet uniform Doeblin minorization fails (`¬ IsDoeblinMinorized` and `tvDist ((κ^t) μ₀) P = 1`), the unique `L²(P_0)` minimizer is `θStar = 0` with optimal loss `1`, and a.s. `sgdPopLoss` along `indLearnThetaIter` converges to `2 ≠ 1` while the iterates split `1/2` each to `+1` and `-1` (`corollary_sgd_inf_literal_counterexample` in `IndependentLearningCounterexample.lean`).
- **Formalization**: Replacing marginal convergence by uniform geometric ergodicity `sup_s ‖(κ^t)(s, ·) - π‖_{TV} ≤ K ρ^t` and adding deterministic bounded step-size total variation `∑_t |α_{t+1} - α_t| < ∞` (automatically satisfied by any nonnegative antitone sequence), `prop_sgd_convergence` and `prop_sgd_convergence_of_antitone` (`ErgodicSGD.lean`) prove `G(v_t) → inf_v G(v)` and `G_t(v_t) → inf_v G(v)` almost surely via the discrete Poisson equation and the Robbins–Siegmund theorem, without any independence factorization between `v_t` and `s_t`. Building on this:
  - `corollary_sgd_inf` and `corollary_sgd_inf_of_bottleneck` (`IndependentLearningInf.lean`) establish convergence of `indLearnThetaIter` and `indLearnQIter` under `returnKernel` uniform geometric ergodicity derived from bottleneck reachability (`infExploreCoupledReturnKernel_ergodic`) and `visitStepSize`.
  - For **Corollary 9** (`IndependentLearning.lean`), `corollary_sgd_fin` and `corollary_sgd_fin_of_bottleneck` strengthen literal Assumption 2.4 (`finAgentExploreKernel` irreducible and aperiodic) to `returnKernel` uniform geometric ergodicity (or Remark 8's uniform empirical minorization `ε ≤ (T a b μ x').toReal` in `*_of_bottleneck`) together with `visitStepSize` for a.s. `L²` loss convergence, and `corollary_sgd_fin_posDef` / `corollary_sgd_fin_posDef_of_bottleneck` add `0 < minGramEigenvalue` for unique minimizers and a.s. iterate convergence.

### 6. Common-Noise Interval Reachability Condition (Section 2.2, lines 818–828)

- **Compiled statement**: Remark 5 (lines 818–828) claims that if for each `x₁ ∈ X` the intersection `⋂_{x, μ} [L_{x₁}(x, μ), U_{x₁}(x, μ)]` of transition probability intervals `L_{x₁}(x, μ) = min_u T(x₁ | x, u, μ)` and `U_{x₁}(x, μ) = max_u T(x₁ | x, u, μ)` is nonempty, then selecting `μ^*(x₁)` in that intersection for each `x₁` yields a distribution `μ^* ∈ P(X)` reachable from every `μ ∈ P(X)` via the reachability condition (`meanFieldStep T μ γ = μ^*`).
- **Counterexample**: When `|X| ≤ 2`, choosing `μ^*(0)` in the intersection determines `μ^*(1) = 1 - μ^*(0)` and `meanFieldStep` achieves `μ^*` (`exists_policy_meanFieldStep_bernoulliPMF`). For `|X| ≥ 3`, however, picking values in each coordinate intersection independently need not sum to `1`, and even when the uniform distribution `uniformFinPMF 3` lies in every interval, a single state-dependent policy `γ(·|x)` cannot vary with `μ` to reconcile incompatible `μ`-dependencies across all `μ ∈ P(X)`. In `IndependentLearningExplore.lean` (`counterexample_common_prob_fin_three`), on `X = Fin 3, U = Fin 2`, the intersection `⋂_{x, μ} I_{x₁}(x, μ) = [1/4, 1/2]` contains `1/3 = uniformFinPMF 3 x₁` for every `x₁ ∈ Fin 3`, yet no `μ^* ∈ P(Fin 3)` satisfies `∀ μ, ∃ γ, meanFieldStep T μ γ = μ^*` (nor `∀ μ, 0 < P_w {w | meanFieldStep T μ (γ w) = μ^*}`).
- **Formalization**: Proved verified sufficient reachability criteria for one-step reachability and `IsDoeblinMinorized`: `reach_joint_of_reach_and_explore`, `reach_joint_of_reach_and_uniform_T`, `reach_joint_of_reset`, and `isDoeblinMinorized_commonNoise_of_reset` (`IndependentLearningExplore.lean`).

### 7. Positive-Definiteness of the Feature Gram Matrix (Section 2.2 Corollary 6, lines 891–899; Section 2.3 Corollary 9; Section 3.2 Proposition 3.1, lines 1074–1081)

- **Compiled statement**: Corollary 6 (lines 893–898) and Corollary 9 write `θ^*(x, u) = argmin ...` and state iterate convergence without requiring strict positive-definiteness (`0 < λ_min`) of the feature Gram matrix under `P_x` (respectively `P_x^i`). Similarly, in Section 3.2 (lines 1074–1081), the nearly linear uniform error bound `ε(1 + 2√d / √λ_min)` of Proposition 3.1 invokes Assumption 3.1 while dividing by `√λ_min` (an intended training-set informativity assumption at line 1061 was commented out in the source).
- **Counterexamples**:
  - `counterexample_sgd_singular_gram` (`IndependentLearningWitnesses.lean`): On the ergodic 2-point coupled system (`W = Fin 2, X = Fin 2, U = Fin 2, d = 2`) satisfying every hypothesis of `corollary_sgd_inf_of_bottleneck` (`0 < ε₀`, bottleneck `(μ₀, 0)`), taking `c ≡ 0` and `Φ _ _ μ = ![1, if (μ 0).toReal ∈ {5/8, 3/8} then 0 else 1]` gives `minGramEigenvalue P_0 = 0`, non-unique `L²(P_0)` minimizers, and starting from `θ₀ _ _ = ![0, |M| + 1]` leaves `indLearnThetaIter` identically equal to `θ₀ 0 0` a.s., incurring out-of-sample error `|M| + 1 > M` at `PMF.pure 0`.
  - `counterexample_nearly_linear_singular_gram` (`LinearApproxWitnesses.lean`): On `PMF (Fin 2)` with `P = δ_{PMF.pure 1}` and `φ μ = ![1, (μ 0).toReal]`, `c ≡ 0` and `T = PMF.pure 1` are exact linear, yet `minGramEigenvalue P = 0`, `L²(P)` cost minimizers incur arbitrarily large error `> M` at `PMF.pure 0`, and an `L²(P)` kernel minimizer incurs `pmfTvDist` error `1 > 1/8`.
- **Formalization**: Loss convergence holds unconditionally without Gram coercivity (`corollary_sgd_inf`, `corollary_sgd_fin`), while uniqueness of `θ^*(x, u)`, `Q^*(x, u)` and parameter/uniform error bounds explicitly require `0 < minGramEigenvalue`: `corollary_sgd_inf_posDef`, `corollary_sgd_inf_posDef_of_bottleneck` (`IndependentLearningInf.lean`), `corollary_sgd_fin_posDef`, `corollary_sgd_fin_posDef_of_bottleneck` (`IndependentLearning.lean`), and `uniform_error_nearly_linear` (`LinearApproximation.lean`).

### 8. Orthogonality vs. Orthonormality of Discretization Indicators (Section 3.3, lines 1172–1175)

- **Compiled statement**: Lines 1172–1175 state that for a partition `{B_i}_{i=1}^d` of `P(X)`
  with `P(B_i) > 0`, the indicator basis `Φ^i_{x,u} = 1_{B_i}` forms an orthonormal basis in
  `L²(P)`: `∫ ⟨Φ^i_{x,u}(μ), Φ^j_{x,u}(μ)⟩ P(dμ) = 1_{i = j}`.
- **Counterexample**: Since `(1_{B_i})² = 1_{B_i}`, the integral equals `1_{i = j} P(B_i)`. For
  any probability measure `P` and `d ≥ 2`, `P(B_i) = 1` for all `i` contradicts `∑_i P(B_i) = 1`
  (`not_orthonormal_discBasis_of_two_le` in `LinearApproximation.lean`, instantiated on `PMF (Fin 2)`
  in `uniform_error_discretization_witness_fin_two` in `LinearApproxWitnesses.lean`).
- **Formalization**: Proved exact weighted orthogonality `∫ discBasis B s i * discBasis B s j ∂P = if i = j then P.real (B i) else 0`
  (`integral_discBasis_mul`, `gramMatrix_discBasis`), which suffices for the bin-averaged `L²(P)`
  minimizers and uniform discretization error bounds (`uniform_error_discretization`).

### 9. Total-Variation Constant for Signed Stage Costs (Section 4, lines 1277–1551 and Appendices B–D)

- **Compiled statement**: Section 4 defines `C := ‖c‖_∞ + K_c` without restricting `c ≥ 0` in the
  value-function Lipschitz bound `‖K_β^*‖_{Lip} ≤ C / (1 - β K)` (line 1796), Lemma 12
  (line 1404), Theorem 10 (line 1280), Theorem 11 (line 1338), Lemma 16 (line 1490), and
  Theorems 14 and 17 (lines 1441, 1511).
- **Counterexamples**: Under the normalized total-variation convention `‖μ - ν‖_{TV} = (1/2) ‖μ - ν‖_1`
  of Section 1.3 (line 399), a signed bounded function `|g| ≤ M_c` satisfies
  `|E_μ[g] - E_ν[g]| ≤ 2 M_c ‖μ - ν‖_{TV}` rather than `M_c ‖μ - ν‖_{TV}`. Specifically:
  - `counterexample_signed_expectation_tvDist` (`BasicStabilityAndExamples.lean`): on `Fin 2` with
    `g(0) = 1, g(1) = -1`, `|E_{δ_0}[g] - E_{δ_1}[g]| = 2 > 1 = 1 · ‖δ_0 - δ_1‖_{TV}`.
  - `counterexample_signed_infOptCost_lipschitz` (`InfinitePopulationBellman.lean`): on `Fin 2`
    with `c(x, u, μ) = if x = 0 then 1 else -1` (`|c| ≤ 1`, `K_c = 0`) and `T(· | x, u, μ) = δ_0`
    (`K_f = δ_T = 0`), `|K_β^*(δ_0) - K_β^*(δ_1)| = 2 > 1` for all `0 ≤ β < 1`.
  - `counterexample_signed_lemma_mod_dis` (`InfinitePopulationError.lean`): with the same `c, T`,
    `cHat = c - 1/2`, and `THat = Bernoulli(1/2)` (`λ = 1/2`, `β = 1/2`),
    `|K̂_β^*(δ_0) - K_β^*(δ_0)| = 2 > 3/2`, giving a counterexample to Lemma 12 with `C = ‖c‖_∞ + K_c`.
- **Formalization**: Every bound in Section 4 is formalized in both forms:
  1. Exactly as written with `C = M_c + K_c` under nonnegativity `0 ≤ c ≤ M_c` (`*_of_nonneg` theorems
     in `InfinitePopulationBellman.lean`, `InfinitePopulationError.lean`, and
     `FinitePopulationError.lean`).
  2. With `C = 2 * M_c + K_c` for general signed bounded costs `|c| ≤ M_c` via the nonnegative shift
     `c + M_c` (in `abs_infOptCost_sub_le`, `abs_infOptCost_sub_le_of_mismatch`,
     `closed_loop_inf_error_bound`, `open_loop_inf_error_bound`, `abs_measMdpOptCost_sub_infOptCost_le`,
     `open_loop_fin_error_bound`, and `closed_loop_fin_error_bound`).

## Source & Attribution

- **Title**: *Learning with Linear Function Approximations in Mean-Field Control*
- **Author(s)**: Erhan Bayraktar, Ali D. Kara (listed as Ali Devran Kara in the compiled source)
- **Copyright**: Copyright © 2025 Erhan Bayraktar, Ali D. Kara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00991 (`arXiv:2408.00991`); arXiv math.OC (2025);
  compiled source `decentralized_mean_field_JMLR_final.tex`
  (JMLR 26 (2025), 1–38).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & carriers**: All declarations reside strictly inside `namespace Papers.arxiv_2408_00991`
  and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types (`PMF`, `Measure`,
  `Kernel`, `EuclideanSpace`, `Matrix`, `Filtration.piLE`, `IsDoeblinMinorized`,
  `robbins_siegmund_ae_converges`).
- **Paper coverage & scope boundaries**:
  - Formalizes Sections 1–4 and Appendices A–D of `decentralized_mean_field_JMLR_final.tex` (all
    definitions, assumptions, structural remarks, counterexamples, least-squares and discretization
    bounds, ergodic Markovian SGD convergence, independent learning corollaries, Bellman and
    Lipschitz regularity, optimal stationary policy existence, infinite-population and
    finite-population open-loop/closed-loop mismatch bounds, and mean-field `N → ∞` convergence
    without requiring `β * K < 1`).
  - Formalizes the analytical model, regularity parameters (`R = 1`, `S = 7`, `β = 0.7`,
    `β * (K_f + δ_T) = 91/100 < 1`), exact quadratic feature recovery, 6-bin discretization error
    and non-exactness, and independent vs. common-noise exploration contrast of Section 5's binary
    taxi service model in [`NumericalStudy.lean`](Papers/arxiv_2408_00991/NumericalStudy.lean). The two figure blocks
    (`Figure_1.png`, `Figure_2.png`, `Figure_3.png`) in Section 5 are unbundled simulation plots
    and are outside the theorem scope.
  - Several compiled statements with minor mathematical discrepancies (sign/direction errors,
    local vs. coordinated policies in finite-population team MDPs, matrix transposition, marginal
    vs. uniform ergodicity, predictable random step sizes, interval reachability for `|X| ≥ 3`,
    positive-definiteness of feature Gram matrices, orthonormality vs. orthogonality, and
    signed-cost factors) are accompanied by compiling counterexamples and amended theorems
    documented in `## Formalization Notes`.
  - Additionally, Section 4.1 (Theorem 11 at L1335) and Section 4.2 prove the geometric double-sum
    open-loop bound uniformly for all `K ≥ 0` (including `K = 1`) via Cauchy product summation
    (`tsum_pow_mul_sum_range_pow`), avoiding division by `1 - K`. Section 4.2's finite-population
    statements inherit `β * (K_f + δ_T) < 1` from the Section 4 opening convention (L1226).

## Module Map

Exported by [`Papers/arxiv-2408.00991.lean`](Papers/arxiv_2408_00991/):

- [`Defs.lean`](Papers/arxiv_2408_00991/Defs.lean) — Finite-space `pmfTvDist`, `uniformFinPMF`, `bernoulliPMF`,
  `empiricalPMF`, mean-field operators (`policyStepKernel`, `meanFieldStep`, `meanFieldCost`,
  `mfcDobrushinCoeff`), Lipschitz/boundedness assumptions (Assumption 1.1), open/closed-loop
  mean-field trajectories and costs (`mfTraj`, `mfTrajOpen`, `infPolicyCost`, `infOpenCost`,
  `infOptCost`), and finite-history MDP primitives (`FinHist`, `finHistLaw`, `finHistCost`).
- [`BasicStabilityAndExamples.lean`](Papers/arxiv_2408_00991/BasicStabilityAndExamples.lean) — Sharp signed TV expectation
  counterexample, Dobrushin contraction and minorization (counterexample to `< 1 - α`),
  one-step Lipschitz stability, two-agent asymmetric coordination example (Example 1),
  decentralization mixture example (Example 2 + series witness), and quadratic
  non-Lipschitz value counterexample (`ex3_not_lipschitz_infPolicyCost`).
- [`EmpiricalConcentration.lean`](Papers/arxiv_2408_00991/EmpiricalConcentration.lean) — Empirical probability predicates
  (`isEmpiricalPMF`, `admissibleJointEmpirical`, `empiricalTransitionKernel`), empirical concentration
  constants `M_N` (`empConcConst`, `empConcConst_le_sqrt_div`), and Hoeffding's discrete convex
  comparison for non-identical independent products (`empDistError_prodPMF_le_empConcConst`).
- [`LinearApproxDefs.lean`](Papers/arxiv_2408_00991/LinearApproxDefs.lean) — Design matrices, least-squares operators
  (`lsCoeff`, `lsKernelMatrix`, `coordLsCoeff`, `coordLsKernel`), simplex projection (`simplexProj`),
  Gram matrix (`gramMatrix`), `IsL2Minimizer`, and discretization bases (`discBasis`,
  `discCostAvg`, `discKernelAvg`, `discKernelPMF`).
- [`LinearApproximation.lean`](Papers/arxiv_2408_00991/LinearApproximation.lean) — Section 2.1 coordinated least squares and
  exact model recovery (`coord_exact_linear_model_recovery`, `d < M_x` rank counterexamples),
  Section 3.2 nearly linear uniform error bounds (`uniform_error_nearly_linear`), and Section 3.3
  discretization orthogonality and uniform error (`integral_discBasis_mul`,
  `not_orthonormal_discBasis_of_two_le`, `uniform_error_discretization`).
- [`LinearApproxWitnesses.lean`](Papers/arxiv_2408_00991/LinearApproxWitnesses.lean) — Non-vacuity witnesses on `Fin 2` and
  `Fin 3` instantiating coordinated least squares, exact recovery on `posTrainingSeq`, nearly
  linear bounds, `counterexample_nearly_linear_singular_gram`, and discretization error bounds.
- [`StochasticGradientDefs.lean`](Papers/arxiv_2408_00991/StochasticGradientDefs.lean) — Quadratic SGD loss, gradient,
  iterates (`sgdIter`, `sgdPopLoss`, `sgdStepLoss`), and finite-dimensional `L²` minimizer existence.
- [`ErgodicSGDPoisson.lean`](Papers/arxiv_2408_00991/ErgodicSGDPoisson.lean) — Counterexamples to literal Proposition 2.1 on
  `Bool` under marginal TV convergence (`prop_sgd_literal_counterexample`) and under
  `ℱ_{t-1}`-predictable random step sizes (`prop_sgd_random_alpha_counterexample`), Poisson equation
  bounds, step-size total variation, and canonical Markov chain regularity helpers.
- [`ErgodicSGD.lean`](Papers/arxiv_2408_00991/ErgodicSGD.lean) — Amended Proposition 2.1 (Section 2.2, Appendix A) under
  uniform geometric ergodicity, Robbins–Monro step sizes, and bounded step-size variation via the
  discrete Poisson equation and Robbins–Siegmund theorem (`prop_sgd_convergence`,
  `prop_sgd_convergence_of_posDef`, `prop_sgd_convergence_of_antitone`,
  `prop_sgd_convergence_of_posDef_antitone`).
- [`IndependentLearningExplore.lean`](Papers/arxiv_2408_00991/IndependentLearningExplore.lean) — Independent vs. common-noise
  exploration dynamics (`meanFieldStep_independent_randomization`, `commonNoiseMfKernel`),
  stochastic reachability and reset minorization remarks (Remark 5,
  `counterexample_common_prob_fin_three`, `reach_joint_of_reach_and_explore`,
  `reach_joint_of_reset`), trained measure `trainedMeasureInf`, and
  indicator-to-kernel `L²` decomposition.
- [`IndependentLearningReturn.lean`](Papers/arxiv_2408_00991/IndependentLearningReturn.lean) — First-return watched kernel
  (`returnKernel`), Kac's invariance theorem, $L$-step recurrence, Strong Markov subsampling along
  `visitTimeSet` (`returnKernel_hasLaw_subsampled`), Doeblin minorization transfer, and uniform
  geometric ergodicity of the `(x, u)`-watched chain.
- [`IndependentLearningCoupled.lean`](Papers/arxiv_2408_00991/IndependentLearningCoupled.lean) — Coupled infinite-population
  exploration trajectory `(μ_t, X_t, U_t, X_{t+1}, μ_{t+1})` (`infCoupledStepKernel`,
  `infExploreCoupledKernel`), exact invariant law `infCoupledStationaryMeasure`, Bayes conditioning
  to `trainedMeasureInf P x ⊗ₘ pmfTargetKernel (T x u)`, and watched-chain geometric ergodicity
  (`infExploreCoupledReturnKernel_ergodic`).
- [`IndependentLearningInf.lean`](Papers/arxiv_2408_00991/IndependentLearningInf.lean) — Online independent learning updates
  (`indLearnThetaIter`, `indLearnQIter`), visit-time
  subsampling identities, and Corollary 6 (`corollary_sgd_inf`,
  `corollary_sgd_inf_posDef`, `corollary_sgd_inf_of_bottleneck`,
  `corollary_sgd_inf_posDef_of_bottleneck`).
- [`IndependentLearningWitnesses.lean`](Papers/arxiv_2408_00991/IndependentLearningWitnesses.lean) — Concrete
  `W = Fin 2, X = Fin 2, U = Fin 2, d = 2` non-vacuity witness for Corollary 6 on
  `infExploreCoupledKernel` (`witness_corollary_sgd_inf_fin_two`) and singular-Gram counterexample
  (`counterexample_sgd_singular_gram`).
- [`IndependentLearningCounterexample.lean`](Papers/arxiv_2408_00991/IndependentLearningCounterexample.lean) — Stationary
  `W = Fin 1, X = Fin 3, U = Fin 1, d = 1` counterexample to literal Corollary 6 without uniform
  exploration ergodicity (`corollary_sgd_inf_literal_counterexample`).
- [`IndependentLearningFinExplore.lean`](Papers/arxiv_2408_00991/IndependentLearningFinExplore.lean) — Finite-population
  exploration chain (`finAgentExploreKernel`, Assumption 2.4), `ε^N` Doeblin minorization,
  agent-indexed trained distribution `trainedMeasureFin`, full
  `(xVec_t, uVec_t, xVec_{t+1})` exploration Markov chain (`finStateActionFullKernel`,
  `jointFinFullMeasure`), and watched-chain ergodicity (`finStateActionFullReturnKernel_ergodic`).
- [`IndependentLearning.lean`](Papers/arxiv_2408_00991/IndependentLearning.lean) — Finite-population online updates
  (`finIndLearnThetaIter`, `finIndLearnQIter`),
  Corollary 9 (`corollary_sgd_fin`, `corollary_sgd_fin_posDef`, `corollary_sgd_fin_of_bottleneck`,
  `corollary_sgd_fin_posDef_of_bottleneck`), and `N = 2` agent-dependence and joint exploration
  witnesses (`trainedMeasureFin_agent_dep_witness`, `witness_corollary_sgd_fin_fin_two`).
- [`InfinitePopulationBellman.lean`](Papers/arxiv_2408_00991/InfinitePopulationBellman.lean) — Model mismatch predicates
  (`IsModelMismatch`), Bellman equations, value Lipschitz regularity (`abs_infOptCost_sub_le_of_nonneg`,
  `counterexample_signed_infOptCost_lipschitz`), uniform continuity without `β * K < 1`, and
  existence of optimal stationary policies (`exists_optimal_stationary_policy`).
- [`InfinitePopulationError.lean`](Papers/arxiv_2408_00991/InfinitePopulationError.lean) — Infinite-population Lemma 12
  (signed counterexample), Theorem 10 (`closed_loop_inf_error_bound*`),
  Theorem 11 (`open_loop_inf_error_bound*`, uniform at `K = 1`), and `witness_joint_nonvacuity`.
- [`FinitePopulationMDP.lean`](Papers/arxiv_2408_00991/FinitePopulationMDP.lean) — Constrained MDP contraction
  (`conOptVal`, `conGreedy`), vector team and empirical measure-valued MDPs (`vecTeamOptCost`,
  `measMdpOptCost`), symmetric open/closed-loop execution (`symOpenLoopCost`, `symClosedLoopCost`),
  and Section 1.4 Theorem 1 (`thm1_1_value_eq`, `thm1_1_optimal_stationary_policy`).
- [`FinitePopulationLimit.lean`](Papers/arxiv_2408_00991/FinitePopulationLimit.lean) — Empirical disintegration bridges
  (`empDisintegration`), one-step TV concentration for `empMdpStep` and `symStepLaw`, the `N = 3`
  local-policy counterexample (`counterexample_thm1_1_local_policy`), and Section 1.5
  Theorem 2 (`thm1_2_opt_val_tendsto`, `thm1_2_inf_policy_tendsto`,
  `thm1_2_inf_policy_sub_opt_tendsto`, `thm1_2_nonvacuity`) without `β * K < 1`.
- [`FinitePopulationError.lean`](Papers/arxiv_2408_00991/FinitePopulationError.lean) — Section 4.2 and Appendices C–D:
  Lemma 15 (`expected_pmfTvDist_symOpenStateLaw_le*`), Lemma 16 (`abs_measMdpOptCost_sub_infOptCost_le*`),
  Theorem 14 (`open_loop_fin_error_bound*`), Theorem 17 (`closed_loop_fin_error_bound*`), and
  `witness_fin_joint_nonvacuity`.
- [`NumericalStudy.lean`](Papers/arxiv_2408_00991/NumericalStudy.lean) — Section 5 binary taxi service model (`taxiKernel`,
  `taxiCost`), regularity (`β * K = 91/100 < 1`, value Lipschitz `2360/9`), exact `[1, μ(0), μ(0)^2]`
  representation, 6-feature linear independence, 6-bin discretization error and non-exactness, and
  independent vs. common-noise exploration contrast.
