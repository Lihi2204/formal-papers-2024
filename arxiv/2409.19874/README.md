# Quantitative Convergence Rates for Stochastically Monotone Markov Chains (`arXiv:2409.19874`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takashi Kamihigashi and John Stachurski, *"Quantitative Convergence Rates
for Stochastically Monotone Markov Chains"* (`arXiv:2409.19874`, *Journal of Applied Probability*,
DOI `10.1017/jpr.2025.10055`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record six mathematical discrepancies identified in the compiled LaTeX source
(`ocb2.tex`, `arXiv:2409.19874`, DOI `10.1017/jpr.2025.10055`),
each paired with a machine-checked counterexample on canonical carriers in
`Papers/arxiv_2409_19874/Errata.lean` satisfying all standing and local assumptions of the paper,
together with the corresponding sharp statement proved in the main formalization.

---

### 1. Section 3, Equation (13) (`ocb2.tex`, lines 619, 631–637)

- **Compiled source statement**: In the proof of Theorem 3.1, after splitting
  `ℙ{τ > t}` at line 594 into `ℙ{τ > t, N_t < j} + ℙ{τ > t, N_t ≥ j}`, Equation (13)
  (line 619) claims that for `j ≤ t`,
  `ℙ{τ > t, N_t ≥ j} ≤ (1 - ε)^j`,
  arguing at lines 631–637 via `{N_t > j} ⊂ {J_j ≤ t - 1}`.
- **Note**: Because `N_t = ∑_{m=0}^t 1{(X_m, X'_m) ∈ C × C}` includes time `m = t`, the
  event `{N_t ≥ j}` contains sample paths whose `j`-th visit to `C × C` occurs at time `J_j = t`
  itself (`N_{t-1} = j - 1` and `(X_t, X'_t) ∈ C × C`). On such paths, the `j`-th coupling step
  from `C × C` takes place at transition `t → t + 1` rather than before time `t`, so `{τ > t}` has
  not yet been tested against that `j`-th transition.
- **Machine-checked counterexample** (`Papers.arxiv_2409_19874.erratum1_counterexample`): On `ℝ`
  with deterministic monotone kernel `Q(x, ·) = δ_1` (`x < 1`) and `Q(x, ·) = δ_2` (`x ≥ 1`),
  Lyapunov function `V(x) = 1 + |x - 3/2|` (`λ = 0`, `β = 3/2`, `d = 3/2`), small set
  `C = {V ≤ 3/2} = [1, 2]`, unique (hence `≤`-maximal) Markov coupling `hatQ = Q × Q`, initial
  laws `μ' = δ_3`, `μ = δ_0`, and `t = j = 1`:
  - `ε = inf_{(x, x') ∈ [1, 2]^2} α(δ_2, δ_2) = 1`, so `(1 - ε)^1 = 0`;
  - `(X'_0, X_0) = (3, 0) ∉ [1, 2]^2` (`3 ≰ 0`) and `(X'_1, X_1) = (2, 1) ∈ [1, 2]^2` (`2 ≰ 1`),
    so `τ > 1` and `N_1 = 1` almost surely, giving `ℙ{τ > 1, N_1 ≥ 1} = 1 > 0 = (1 - ε)^1`.
- **Formalized statement**: Splitting `{τ > t}` on the pre-time-`t` visit counter `N_{t-1}`
  (`prevVisitCount`, with `N_{-1} = 0`) yields both `ℙ{N_{t-1} < j} ≤ γ^t d^{j-1} H(μ, μ')`
  (`Papers.arxiv_2409_19874.prob_prevVisitCount_lt_le`, already established in Appendix A at
  lines 1028–1043) and `ℙ{τ > t, N_{t-1} ≥ j} ≤ (1 - ε)^j`
  (`Papers.arxiv_2409_19874.prob_orderCouplingTime_gt_and_le_prevVisitCount_le`), leaving the
  conclusion of Theorem 3.1 (`Papers.arxiv_2409_19874.kolmogorovMetric_iterLeftMarkovOp_le`)
  unchanged and valid for all `j, t ∈ ℕ`.

---

### 2. Appendix A, Proof of Lemma 2.2 (`ocb2.tex`, lines 959–968)

- **Compiled source statement**: Appendix A defines
  `M_t := γ^{-t} d^{-N_{t-1}} W(X_t, X'_t)` for `t ≥ 0` with **`N_{-1} := 1`** (line 961), and
  states that `(M_t)_{t ≥ 0}` is an `(ℱ_t)`-supermartingale with `𝔼 M_0 = H(μ, μ')` (lines
  964–968), using `N_t = N_{t-1} + 1` on `F_t` (line 988) and `N_t = N_{t-1}` on `F_t^c` (line
  1011).
- **Note**: Because `N_0 = 1{(X_0, X'_0) ∈ C × C} = F_0`, the recursion
  `N_0 = N_{-1} + F_0` requires `N_{-1} = 0`, not `N_{-1} = 1`. Setting `N_{-1} := 1` multiplies
  `M_0` by `d^{-1}`, so `𝔼 M_0 = d^{-1} H(μ, μ') ≠ H(μ, μ')` whenever `d > 1`, and on `F_0^c` one
  has `N_0 = 0 ≠ 1 = N_{-1}`, violating the supermartingale inequality between `t = 0` and `t = 1`.
- **Machine-checked counterexample** (`Papers.arxiv_2409_19874.erratum2_counterexample`): On `ℝ`
  with `Q = Kernel.id`, `V(x) = 1 + |x|`, `λ = 1`, `β = 0`, `d = 2` (`γ = 1`, `C = [-1, 1]`), and
  `μ = μ' = δ_3`:
  - `M_0 = 2^{-1} W(3, 3) = 2 < 4 = H(μ, μ')`, and since `(3, 3) ∉ [-1, 1]^2` gives `N_0 = 0`,
    `𝔼 M_1 = 2^0 W(3, 3) = 4 > 2 = 𝔼 M_0`, so `(M_t)` is not a supermartingale.
- **Formalized statement**: Defining `N_{t-1}` via `prevVisitCount C Z t ω = ∑_{i < t} 1_{C × C}(Z_i)`
  sets `N_{-1} = 0`, giving `𝔼 M_0 = H(μ, μ')` and the `(ℱ_t)`-supermartingale property for all
  `t ≥ 0` (`Papers.arxiv_2409_19874.supermartingale_driftMartingale`).

---

### 3. Section 3, Threshold `d ∈ ℝ_+` vs. `d ≥ 1` (`ocb2.tex`, line 518)

- **Compiled source statement**: While Section 2.3 (line 472) and Appendix A (line 1024) require
  `d ≥ 1`, Section 3 (line 518) relaxes the preamble of Theorem 3.1 to *"Fix `d ∈ ℝ_+`"*.
- **Note**: Since `V : X → [1, ∞)`, choosing `0 < d < 1` forces `C = {V ≤ d} = ∅` so
  `N_t = 0` identically, while `d^{j-1} < 1` for `j ≥ 2`, violating both Lemma 2.2 and Theorem 3.1.
- **Machine-checked counterexample** (`Papers.arxiv_2409_19874.erratum3_counterexample`): On `ℝ`
  with `Q = Kernel.id`, `V ≡ 1`, `λ = 1`, `β = 0`, `d = 1/2 > 0` (`γ = 1`, `C = ∅`, `[0, 1]`-infimum
  `ε = 1`), `μ = δ_0`, `μ' = δ_1`, and `t = j = 2`:
  - `ℙ{N_2 < 2} = 1 > 1/2 = γ^2 d^{2-1} H(μ, μ')`;
  - `κ(μ Q^2, μ' Q^2) = κ(δ_0, δ_1) = 1 > 1/2 = (1 - ε)^2 + γ^2 d^{2-1} H(μ, μ')`.
- **Formalized statement**: Both Lemma 2.2 (`Papers.arxiv_2409_19874.prob_visitCount_lt_le`) and
  Theorem 3.1 (`Papers.arxiv_2409_19874.kolmogorovMetric_iterLeftMarkovOp_le`) carry the Section
  2.3 hypothesis `1 ≤ d`.

---

### 4. Section 4.3, TCP Window Size Tail Inequality (`ocb2.tex`, lines 837–842)

- **Compiled source statement**: After correctly deriving `ε ≥ ℙ{√(c^2 + 2 E') ≤ √(2 E)}` at lines
  830–832 for independent `E, E' ~ Exp(1)`, lines 838–841 write
  `1 - ε ≤ ℙ{c^2 + 2 E' > 2 E} = ℙ{E' - E > c^2 / 2} = (1 / 2) exp(-c^2 / 2)`.
- **Note**: Rearranging `c^2 + 2 E' > 2 E` gives `E - E' < c^2 / 2` (equivalently
  `E' - E > -c^2 / 2`), whose probability for `c ≥ 0` under `Laplace(0, 1)` is
  `1 - (1 / 2) exp(-c^2 / 2)`, not `(1 / 2) exp(-c^2 / 2)` (the latter is the probability of the
  complementary event `c^2 + 2 E' ≤ 2 E`, i.e., the lower bound on `ε` itself rather than the upper
  bound on `1 - ε`).
- **Machine-checked counterexample** (`Papers.arxiv_2409_19874.erratum4_expDiff_inequality`,
  `Papers.arxiv_2409_19874.erratum4_one_sub_eps_gt`): For `a = 1/2` and `c = 2`:
  - `ℙ{E' - E > 2} = (1 / 2) exp(-2) < 1 - (1 / 2) exp(-2) = ℙ{4 + 2 E' > 2 E}`;
  - testing the upper set `(1, ∞)` at `x = 2, x' = 0 ∈ [0, 2]` gives
    `1 - ε ≥ 1 - α(Q_2, Q_0) ≥ Q_2((1, ∞)) - Q_0((1, ∞)) = 1 - exp(-2) ≥ 2/3 > 1/6 ≥ (1/2) exp(-2)`.
- **Formalized statement**: `Papers.arxiv_2409_19874.expDiffTailProb_eq`,
  `Papers.arxiv_2409_19874.tcp_smallSetOrderMixEps_ge`, and
  `Papers.arxiv_2409_19874.tcp_one_sub_smallSetOrderMixEps_le` prove
  `ε ≥ (1 / 2) exp(-c^2 / 2)` and `1 - ε ≤ 1 - (1 / 2) exp(-c^2 / 2)`, yielding the quantitative
  TCP convergence bound `Papers.arxiv_2409_19874.tcp_kolmogorovMetric_le`.

---

### 5. Section 4.4, State Space and Drift Parameters (`ocb2.tex`, lines 850, 867–871)

- **Compiled source statement**: Section 4.4 sets `X = ℝ` (line 850) and at lines 867–870 writes
  *"letting `V(x) = x + 1` and `d = 1`, so that `C = {V ≤ 2} = [0, 1]`, the value `e` from
  Equation (18) obeys `e = ℙ{1/2 + W ≤ W'} = 1/4`"*.
- **Note**: On `X = ℝ`, `V(x) = x + 1` takes values `< 1` for `x < 0`, `d = 1` defines
  `{V ≤ 1}` rather than `{V ≤ 2}`, `{x ∈ ℝ : x + 1 ≤ 2} = (-∞, 1] ≠ [0, 1]`, and on `(-∞, 1]` one
  has `e = 0` (witnessed by `x = -4, x' = 1 ∈ (-∞, 1]`).
- **Machine-checked counterexample** (`Papers.arxiv_2409_19874.erratum5_counterexample`): Proves
  all four discrepancies directly on `ℝ`.
- **Amended statements**: `Papers/arxiv_2409_19874/MinorizationFailure.lean` proves both natural
  repairs giving `e = 1/4` and contraction rate `(3/4)^j`:
  1. Restricting the chain to `[0, ∞)` with `V(x) = x + 1` and `d = 2`, so `C = {V ≤ 2} = [0, 1]`
     and `e = 1/4` (`Papers.arxiv_2409_19874.wmfNonneg_srsOrderMixLower_eq`,
     `Papers.arxiv_2409_19874.wmfNonneg_kolmogorovMetric_le`);
  2. Keeping `X = ℝ` with `V(x) = 1 + |x|` and `d = 2`, so `C = {V ≤ 2} = [-1, 1]` and `e = 1/4`
     (`Papers.arxiv_2409_19874.wmf_srsOrderMixLower_Icc_eq`,
     `Papers.arxiv_2409_19874.wmf_kolmogorovMetric_le`), on which Doeblin minorization still fails
     (`Papers.arxiv_2409_19874.wmf_not_isSmallSetDoeblinMinorized`).

---

### 6. Section 4.5, Wealth Small Set and Convergence Formula (`ocb2.tex`, lines 904, 920–928)

- **Compiled source statement**: With `V(x) = x + 1` on `ℝ_+ = [0, ∞)` and `β = E ξ + 1`, line 904
  writes `C = {V ≤ d} = [0, d]` (hence `e = ℙ{η' G(d) + ξ' ≤ η G(0) + ξ}` at line 910), and lines
  920–928 state
  `κ(μ Q^t, μ' Q^t) ≤ (1 - e)^j + (1 / 2) (λ + 2 (E ξ + 1) / d)^t d^{j-1} H(μ, μ')`
  with `H(μ, μ') := (∫ x dμ + ∫ x dμ') / 2`.
- **Note**:
  1. For `V(x) = x + 1` on `[0, ∞)` and `d ≥ 1`, `{x ≥ 0 : x + 1 ≤ d} = [0, d - 1]` (not `[0, d]`),
     so the exact `srsOrderMixLower` formula on `C` evaluates `G(d - 1)` rather than `G(d)`.
  2. Substituting `V(x) = x + 1` into Equation (7) gives
     `H_V(μ, μ') = (∫ (x + 1) dμ + ∫ (x + 1) dμ') / 2 = (∫ x dμ + ∫ x dμ') / 2 + 1`, and Theorem 3.1
     has no leading factor `1/2` in front of `γ^t d^{j-1} H_V(μ, μ')`.
- **Machine-checked counterexample** (`Papers.arxiv_2409_19874.erratum6_smallSet_ne`,
  `Papers.arxiv_2409_19874.erratum6_counterexample`): On `[0, ∞)` with `G(x) = max(0, x - 99)`,
  `λ = 1/10000`, `φ = δ_{1/10000}`, `ψ = δ_0` (`E ξ = 0`), `d = 100`, `μ = δ_0`, `μ' = δ_{199/2}`,
  and `t = j = 1`, all standing assumptions hold, `e = 1`, and `κ(μ Q, μ' Q) = 1`, whereas:
  - the literal displayed bound equals `39999 / 80000 < 1`;
  - keeping the leading `1/2` while restoring `+ 1` in `H` gives `40803 / 80000 < 1`;
  - removing the leading `1/2` while omitting `+ 1` in `H` gives `39999 / 40000 < 1`.
- **Formalized statement**: `Papers.arxiv_2409_19874.driftSmallSet_wealthV_eq`,
  `Papers.arxiv_2409_19874.wealthMixLower_eq_srsOrderMixLower`, and
  `Papers.arxiv_2409_19874.wealth_kolmogorovMetric_le` establish `C = [0, d - 1]`,
  `e = ℙ{η' G(d - 1) + ξ' ≤ η G(0) + ξ}`, and
  `κ(μ Q^t, μ' Q^t) ≤ (1 - e)^j + (λ + 2 (E ξ + 1) / d)^t d^{j-1} ((∫ x dμ + ∫ x dμ') / 2 + 1)`.

## Source & Attribution

- **Title**: *Quantitative convergence rates for stochastically monotone Markov chains*
- **Author(s)**: Takashi Kamihigashi, John Stachurski
- **Copyright**: Copyright © 2024–2025 Takashi Kamihigashi, John Stachurski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19874 (`arXiv:2409.19874v1`); DOI: https://doi.org/10.1017/jpr.2025.10055; Journal of Applied Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, theorems, applications, examples, and appendix proofs of the compiled paper
(`ocb2.tex`) are formalized under standard Lean axioms without
additional axioms or conditional hypotheses:

1. **Environment, Kolmogorov metric, Strassen's theorem, and `≤`-maximal Markov couplings**
   (Sections 2.1–2.2, Lemma 2.1): closed order graph `𝔾`, increasing bounded Borel observables,
   first-order stochastic dominance, Kolmogorov distance `κ(μ, ν)`, partial stochastic dominance
   `α(μ, ν)`, Strassen's theorem on Polish preordered spaces with closed order, measurable
   Kuratowski–Ryll-Nardzewski selection of an everywhere `≤`-maximal Markov coupling kernel `hatQ`
   (`exists_isMaximalOrderMarkovCoupling`), and Ionescu–Tulcea realization of coupled Markov chains
   (`exists_coupled_markov_trajectory`).
2. **Geometric drift, visit-count supermartingale, and Lemma 2.2** (Section 2.3 & Appendix A):
   geometric drift `Q V ≤ λ V + β`, small sets `C = {V ≤ d}`, pair potential `W(x, x')`, initial
   drift energy `H(μ, μ')` (in both Bochner real and extended-nonnegative `ℝ≥0∞` forms),
   supermartingale `M_t = γ^{-t} d^{-N_{t-1}} W(X_t, X'_t)` (`N_{-1} = 0`), and visit-count tail
   bounds (`prob_visitCount_lt_le`, `measure_visitCount_lt_le_ennreal`).
3. **Quantitative Kolmogorov convergence rate** (Section 3, Theorem 3.1): absorbing property of the
   order graph `𝔾` under `hatQ`, stopping time `τ = inf{t : X'_t ≤ X_t}`, successive visit times to
   `C × C`, inductive `(1 - ε)^j` coupling-failure estimate, and the quantitative rate
   `κ(μ Q^t, μ' Q^t) ≤ (1 - ε)^j + γ^t d^{j-1} H(μ, μ')`
   (`kolmogorovMetric_iterLeftMarkovOp_le`, `kolmogorovMetric_iterLeftMarkovOp_le_ennreal`).
4. **Applications and examples** (Sections 4.1–4.5):
   - *Section 4.1*: discrete-order reduction `κ = d_TV / 2` and split-coupling comparison `hatEps ≤ ε`
     under small-set Doeblin minorization (`tvDist_div_two_iterLeftMarkovOp_le_of_doeblin`).
   - *Section 4.2*: monotone stochastic recursive sequences `X_{t+1} = F(X_t, W_{t+1})`, computable
     shock-pair lower bound `e ≤ α(Q_x, Q_{x'}) ≤ ε`, and Theorem 3.1 specialization
     (`kolmogorovMetric_srs_iterLeftMarkovOp_le`).
   - *Section 4.3*: embedded TCP window size process `X_{t+1} = a √(X_t^2 + 2 E_{t+1})` with unit
     exponential shocks, quadratic drift, exact Laplace difference tail `(1/2) exp(-c^2/2)`, and
     convergence bound (`tcp_kolmogorovMetric_le`).
   - *Section 4.4*: autoregression `X_{t+1} = X_t / 2 + W_{t+1}` with Bernoulli`(1/2)` noise, proving
     Doeblin minorization fails on any set containing both a rational and an irrational point
     (`wmf_not_isSmallSetDoeblinMinorized`) while Theorem 3.1 yields explicit `(3/4)^j` bounds on
     both `[0, ∞)` and `ℝ` (`wmfNonneg_kolmogorovMetric_le`, `wmf_kolmogorovMetric_le`).
   - *Section 4.5*: wealth dynamics `X_{t+1} = η_{t+1} G(X_t) + ξ_{t+1}` under credit-market
     imperfections (`wealth_isGeometricDrift`, `wealthMixLower_eq_srsOrderMixLower`,
     `wealth_kolmogorovMetric_le`).

Six statement discrepancies in the compiled preprint (`ocb2.tex`) are documented in `## Formalization Notes` and
accompanied by machine-checked counterexamples in `Papers/arxiv_2409_19874/Errata.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1–2.2 (`Environment`, `Couplings`) | `Papers/arxiv_2409_19874/Setup.lean` | `orderGraph`, `IsIncreasingBoundedBorel`, `stochDom`, `kolmogorovMetric`, `IsMarkovProcess`, `partialStochDom`, `partialStochDom_eq_one_of_stochDom`, `IsMaximalOrderMarkovCoupling` |
| Sec. 2.2 (Lemma 2.1) | `Papers/arxiv_2409_19874/MaximalCouplingKernel.lean` | `exists_isMaximalOrderMarkovCoupling`, `exists_coupled_markov_trajectory` |
| Sec. 2.3 & App. A (Lemma 2.2) | `Papers/arxiv_2409_19874/Drift.lean` | `IsGeometricDrift`, `driftGamma`, `driftSmallSet`, `driftH`, `ennrealDriftH`, `supermartingale_driftMartingale`, `prob_visitCount_lt_le`, `measure_visitCount_lt_le_ennreal` |
| Sec. 3 (Theorem 3.1) | `Papers/arxiv_2409_19874/ConvergenceTheorem.lean` | `smallSetOrderMixEps`, `orderCouplingTime`, `ae_le_of_orderCouplingTime_le`, `prob_orderCouplingTime_gt_and_le_prevVisitCount_le`, `kolmogorovMetric_iterLeftMarkovOp_le`, `kolmogorovMetric_iterLeftMarkovOp_le_ennreal` |
| Sec. 4.1 (Connection to Total Variation Results) | `Papers/arxiv_2409_19874/TotalVariation.lean` | `kolmogorovMetric_eq_tvDist_div_two`, `doeblinMinorization_le_smallSetOrderMixEps`, `tvDist_div_two_iterLeftMarkovOp_le_of_doeblin` |
| Sec. 4.2 (Stochastic Recursive Sequences) | `Papers/arxiv_2409_19874/StochasticRecursion.lean` | `srsKernel`, `isStochasticallyMonotoneKernel_srsKernel`, `isMarkovProcess_srs`, `srsOrderMixLower`, `srsOrderMixLower_le_smallSetOrderMixEps`, `kolmogorovMetric_srs_iterLeftMarkovOp_le` |
| Sec. 4.3 (Example: TCP Window Size Process) | `Papers/arxiv_2409_19874/TcpExample.lean` | `tcpKernel`, `tcp_isGeometricDrift`, `expDiffTailProb_eq`, `tcp_smallSetOrderMixEps_ge`, `tcp_one_sub_smallSetOrderMixEps_le`, `tcp_kolmogorovMetric_le` |
| Sec. 4.4 (Example: When Minorization Fails) | `Papers/arxiv_2409_19874/MinorizationFailure.lean` | `wmfKernel`, `wmf_minorization_measure_eq_zero`, `wmf_not_isSmallSetDoeblinMinorized`, `wmfNonneg_srsOrderMixLower_eq`, `wmf_srsOrderMixLower_Icc_eq`, `wmfNonneg_kolmogorovMetric_le`, `wmf_kolmogorovMetric_le` |
| Sec. 4.5 (Example: Wealth Dynamics) | `Papers/arxiv_2409_19874/WealthDynamics.lean` | `wealthKernel`, `wealth_isGeometricDrift`, `driftSmallSet_wealthV_eq`, `wealthMixLower_eq_srsOrderMixLower`, `wealth_kolmogorovMetric_le` |
| Formalization notes (`## Formalization Notes`) | `Papers/arxiv_2409_19874/Errata.lean` | `erratum1_counterexample`, `erratum2_counterexample`, `erratum3_counterexample`, `erratum4_expDiff_inequality`, `erratum4_one_sub_eps_gt`, `erratum5_counterexample`, `erratum6_smallSet_ne`, `erratum6_counterexample` |
