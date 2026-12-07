# On Linear Threshold Policies for Continuous-Time Dynamic Yield Management (`arXiv:2403.11443v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dipayan Banerjee, Alan Erera, and Alejandro Toriello, *"On Linear Threshold Policies for Continuous-Time Dynamic Yield Management"* ([arXiv:2403.11443v2](https://arxiv.org/abs/2403.11443), `_main.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *On Linear Threshold Policies for Continuous-Time Dynamic Yield Management*
- **Author(s)**: Dipayan Banerjee, Alan Erera, Alejandro Toriello
- **Copyright**: Copyright © 2024 Dipayan Banerjee, Alan Erera, Alejandro Toriello (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11443 (`arXiv:2403.11443`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version pinned**: `arXiv:2403.11443v2` (matching `_main.tex`).
- **Formalized mathematical content**: All mathematical theorems, lemmas, propositions, corollaries, and unnumbered analytical claims in Sections 1–3 and Appendix A of `_main.tex` (including Hodge's excursion formulas in Section 2.5, unknown-rate robustness, and online acceptance proportions). Where six compiled-text statements contain mathematical errors under the paper's standing assumptions, the main results use the sharp repaired formulations and both counterexamples and sharp repairs are formalized in `Errata.lean` and `QueueErrata.lean` (see [Formalization Notes](#formalization-notes)).
- **Explicit scope boundaries**:
  - **Section 4 ("Numerical Results", `_main.tex` lines 480–585)**: Simulation experiments, logarithmic regret plots (`fig:mid_regrets`, `fig:hilo_regrets`), and numerically computed DP threshold plots (`fig:ex1`, `fig:comp_thresholds`) are empirical numerical studies rather than mathematical theorems and are not formalized.
  - **Open DP threshold conjectures (`_main.tex` lines 141 and 583)**: Hodge's conjecture that the optimal dynamic-programming threshold function $\theta(t)$ behaves linearly as $t \to \infty$ (`_main.tex:141`) and the authors' stronger conjecture that its limiting slope is independent of $p_1, p_2$ (`_main.tex:583`) are open conjectures and are neither assumed nor proved.

## Module Architecture

Root umbrella: [`Papers/arxiv-2403.11443.lean`](Papers/arxiv_2403_11443/) imports all 21 leaf modules in `namespace Papers.arxiv_2403_11443`:

| Module | Topic & Paper Correspondence |
| :--- | :--- |
| [`Model.lean`](Papers/arxiv_2403_11443/Model.lean) | Independent Poisson arrival processes (`canonicalTwoClassMeasure`), deterministic LP Eq. (1) optimality (`dlp_optimal_*`), chronological `arrivalEvents`, shifting, rescaling (`§§1–2.1`) |
| [`SamplePath.lean`](Papers/arxiv_2403_11443/SamplePath.lean) | `β`-LT policy (`ltStep`, `ltEvalList`, `samplePath`, `finalExtInv`), regret bound `ρ_β ≤ p₁ Δ_β`, rescaling invariance, Lemmas 2 & 3 (`§§1.2, 2.1`) |
| [`MarkovChain.lean`](Papers/arxiv_2403_11443/MarkovChain.lean) | Relative inventory DTMC `(X^T_t)` on `ℤ` (`extRelChain`, `relChainKernel`), trajectory agreement with `samplePath`, Markov law & expectation identity (`§2.2.1`) |
| [`MarkovChainTransition.lean`](Papers/arxiv_2403_11443/MarkovChainTransition.lean) | Exact one-step transition probabilities `q_{i,j}` and Eq. (2), irreducibility, aperiodicity (`§2.2.1, App. A.1`) |
| [`ExcursionDLP.lean`](Papers/arxiv_2403_11443/ExcursionDLP.lean) | Hodge's excursion root `ν ∈ (0, 1)` & rate `κ`, first crossing/recovery times `excursionAboveTime` & `excursionBelowTime`, pathwise measurability (`§§2.2, 2.5`) |
| [`QueueComparison.lean`](Papers/arxiv_2403_11443/QueueComparison.lean) | Upper restricted chain `(Y^T_σ)` identified with `D/M/1` (`dm1StationaryDist`, finite 1st moment), `M/D/1` departure chains `𝒬` and `𝒬'`, `n`-step stochastic domination (`§2.2.2, App. A.2`) |
| [`QueueStationary.lean`](Papers/arxiv_2403_11443/QueueStationary.lean) | Stationary distributions `ψ` and `ω` of `𝒬` and `𝒬'`, stationary tail/first-moment domination, excursion overshoot density `g` (`§2.2.2, App. A.2`) |
| [`QueueErrata.lean`](Papers/arxiv_2403_11443/QueueErrata.lean) | Closed-form low-state formulas `\omega_0, \omega_1`, concrete counterexample `ψ₁ < ω₁` for `_main.tex:312`, and sharp tail/first-moment repair (`§2.2.2`) |
| [`StationaryBound.lean`](Papers/arxiv_2403_11443/StationaryBound.lean) | Positive recurrence & TV ergodicity of `(X^T_t)`, identification of `(Z^T_τ)` with `𝒬'`, Proposition 4, Corollary 5, Lemma 6 (`§§2.2–2.3, App. A.2–A.3`) |
| [`Errata.lean`](Papers/arxiv_2403_11443/Errata.lean) | Genuine-carrier counterexamples and sharp repairs for `_main.tex` lines `272`, `299`, `309`, `471`, and `845` (`§§2.2.1–2.2.2, 3, App. A.5`) |
| [`CrossingTail.lean`](Papers/arxiv_2403_11443/CrossingTail.lean) | Fractional-horizon expansions, floor subadditivity (`expectedFinalAbsPos_floor_le_add`), stopping-time conditional regret bounds (`§§2.3–2.4, App. A.4`) |
| [`RegimeBounds.lean`](Papers/arxiv_2403_11443/RegimeBounds.lean) | Lemma 7, Propositions 8 & 10, Theorem 1, Corollaries 9 & 11, unknown-rate robustness (`§§2.3–2.5, App. A.4–A.5`) |
| [`AcceptanceProportions.lean`](Papers/arxiv_2403_11443/AcceptanceProportions.lean) | Online acceptance count/proportions and convergence to DLP optima `z₂* ∈ {0, 1}` as `n → ∞` (`§2.5`) |
| [`ExcursionMoments.lean`](Papers/arxiv_2403_11443/ExcursionMoments.lean) | Rescaling of excursions, overshoot law/PDF of `⌈A⌉ - A`, Hodge's expected above-line duration `𝔼[A] = 1/κ` (`§§2.2.2, 2.5`) |
| [`ExcursionRecoveryDyadic.lean`](Papers/arxiv_2403_11443/ExcursionRecoveryDyadic.lean) | Dyadic Poisson-increment Wald stopping identity and fixed-overshoot recovery expectation `𝔼[B_y] = y / (β - λ₁)` (`§2.5`) |
| [`ExcursionRecovery.lean`](Papers/arxiv_2403_11443/ExcursionRecovery.lean) | Hodge's expected below-line duration `𝔼[B] = (λ₁ + λ₂ - β)/(κ (β - λ₁))` and DLP proportion coincidence `𝔼[A]/(𝔼[A] + 𝔼[B]) = (β - λ₁)/λ₂` (`§2.5`) |
| [`MultiClassModel.lean`](Papers/arxiv_2403_11443/MultiClassModel.lean) | `K > 2` canonical arrival space (`canonicalMultiClassMeasure`), hindsight optimality, cone exit stopping time `S > 0`, `β`-LT policy (`§3`) |
| [`MultiClassCoupling.lean`](Papers/arxiv_2403_11443/MultiClassCoupling.lean) | Multi-class sample-path invariants, pathwise regret bound, two-class reductions, cone upper/lower exit couplings (`§3`) |
| [`MultiClassMeasurability.lean`](Papers/arxiv_2403_11443/MultiClassMeasurability.lean) | Threshold monotonicity, policy AE-measurability, regret integrability, non-negativity, boundary horizons (`§3`) |
| [`MultiClassRegimeBounds.lean`](Papers/arxiv_2403_11443/MultiClassRegimeBounds.lean) | Pushforward integrals on disjoint class subsets and uniform low/high regime bounds (`§3`) |
| [`MultiClass.lean`](Papers/arxiv_2403_11443/MultiClass.lean) | Cone-boundary & interior-cone bounds, Section 3 uniform constant regret (`exists_uniform_multiclass_regret_bound`), asymptotic optimality, `K = 3` non-vacuity witness (`§3`) |

## Main Results Index

- **Theorem 1**: `tendsto_div_regret_zero` & `exists_uniform_regret_bound` (`RegimeBounds.lean`) — uniform constant bound $\rho_\beta(n, n/\alpha) \le \hat{\rho}_\beta$ for all $n \in \mathbb{N}$ and $\alpha > 0$.
- **Lemmas 2, 3**: `hindsight_optimal_of_above_line`, `hindsight_optimal_of_below_line` (`SamplePath.lean`).
- **Proposition 4**: `iSup_expectedFinalAbsPos_on_line_le_stationary` (`StationaryBound.lean`).
- **Corollary 5**: `exists_bound_on_line_rescaled`, `exists_bound_on_line` (`StationaryBound.lean`).
- **Lemmas 6, 7**: `exists_bound_one_below` (`StationaryBound.lean`), `exists_bound_floor` (`RegimeBounds.lean`).
- **Propositions 8, 10**: `exists_regret_bound_above`, `exists_regret_bound_below` (`RegimeBounds.lean`).
- **Corollaries 9, 11**: `tendsto_regret_high_alpha`, `tendsto_regret_low_alpha` (`RegimeBounds.lean`).
- **Section 2.5 Excursion & Acceptance Proportions**: `hasPDF_ceil_sub_excursionAboveTime`, `integral_excursionAboveTime` (`ExcursionMoments.lean`), `integral_excursionBelowTime`, `excursion_above_ratio_eq_dlp` (`ExcursionRecovery.lean`), `tendsto_expectedOnlineAcceptProportion_high_alpha_dlp`, `tendsto_expectedOnlineAcceptProportion_low_alpha_dlp` (`AcceptanceProportions.lean`).
- **Section 3 Multi-Class Extension (`K > 2`)**: `exists_uniform_multiclass_regret_bound_horizon`, `exists_uniform_multiclass_regret_bound`, `tendsto_div_multiclass_regret_zero`, `exists_uniform_multiclass_regret_bound_witness` (`MultiClass.lean`).
- **Compiled-Source Discrepancies**: 6 compiled-text statement discrepancies documented in [Formalization Notes](#formalization-notes) and proved in `Errata.lean` and `QueueErrata.lean`.

## Formalization Notes

This document records six mathematical discrepancies identified in the compiled text of Dipayan Banerjee, Alan Erera, and Alejandro Toriello, *"On Linear Threshold Policies for Continuous-Time Dynamic Yield Management"*, [`arXiv:2403.11443v2`](https://arxiv.org/abs/2403.11443) (`_main.tex`), together with genuine-carrier counterexamples and sharp repairs formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2403_11443/Errata.lean) and [`QueueErrata.lean`](Papers/arxiv_2403_11443/QueueErrata.lean).

1. **Omitted `(0, 1)` transition in the DTMC transition probabilities (`_main.tex`, Section 2.2.1, line 272)**
   - **Printed statement**: The case split for $q_{i, j}$ specifies $i \ge 1, j \in \{1, \dots, i + 1\}$; $i \le -1, j \le i + 1$; and $i \ge 0, j \le 0$, declaring all other entries to be zero.
   - **Discrepancy**: The pair $(i, j) = (0, 1)$ falls outside all three printed cases and is assigned $q_{0, 1} = 0$, leaving row $i = 0$ with sum $1 - \exp(-(\lambda_1 + \lambda_2)) < 1$. In reality, starting at $X^T_t = 0$ (on the $\beta$-line with $\beta = 1$) and observing zero arrivals during $(t - 1, t]$ moves the chain to $X^T_{t - 1} = 1$, which occurs with probability $\exp(-(\lambda_1 + \lambda_2)) > 0$.
   - **Formalization & repair**: `printedMCTransProb`, `repairedMCTransProb`, `finalExtInv_one_of_arrivalCount_zero`, `erratum_line272_counterexample`, and `erratum_line272_repaired` in [`Errata.lean`](Papers/arxiv_2403_11443/Errata.lean) restore $0 \le i \land 1 \le j \land j \le i + 1$ (proved for the actual Markov kernel in `MarkovChainTransition.relChainKernel_apply_singleton_nonneg_pos`).

2. **Lower summation index `j = 0` instead of `j = 1` in `q^+_{i, 0}` (`_main.tex`, Section 2.2.2, line 299)**
   - **Printed statement**: $q^+_{i, 0} = \sum_{j = 0}^{-\infty} q_{i, j} = f^+(\lambda_{1, 2}, i + 1) = 1 - \sum_{j = 0}^{\infty} q_{i, j}$ for $i \ge 0$.
   - **Discrepancy**: Because $q_{i, 0} > 0$ for every $i \ge 0$ when $\lambda_1, \lambda_2 > 0$, including $j = 0$ in the subtracted sum makes $1 - \sum_{j = 0}^{\infty} q_{i, j}$ strictly smaller than $1 - \sum_{l = 0}^{i} f(\lambda_{1, 2}, l) = f^+(\lambda_{1, 2}, i + 1)$.
   - **Formalization & repair**: `erratum_line299_counterexample`, `erratum_line299_witness`, and `erratum_line299_repaired` in [`Errata.lean`](Papers/arxiv_2403_11443/Errata.lean) verify the strict inequality and prove the repaired identity $q^+_{i, 0} = 1 - \sum_{j = 1}^{i + 1} q_{i, j} = f^+(\lambda_{1, 2}, i + 1)$ (used in `QueueComparison.upperRestrictedKernel_eq_dm1ArrivalKernel`).

3. **Sign error `j` instead of `-j` in `q^-_{0, j}` (`_main.tex`, Section 2.2.2, line 309, Eq. (3))**
   - **Printed statement**: For $j \le 0$, $q^-_{0, j} = \int_0^1 g(u)\, f(u\lambda_1, j)\, \mathrm{d}u$.
   - **Discrepancy**: For $j < 0$ (e.g., $j = -1$), the Poisson PMF $f(u\lambda_1, \cdot)$ is supported on $\mathbb{N}$, so evaluating at $j < 0$ yields $0$, whereas the state index $j \le 0$ corresponds to $-j \ge 0$ class-1 arrivals during the remaining fractional interval.
   - **Formalization & repair**: `printedQMinusZero`, `repairedQMinusZero`, `erratum_line309_counterexample`, and `erratum_line309_repaired` in [`Errata.lean`](Papers/arxiv_2403_11443/Errata.lean) prove that replacing $j$ with $-j$ makes every entry non-negative and ensures $\sum_{k = 0}^\infty q^-_{0, -k} = 1$.

4. **Pointwise stationary inequality `ω_i ≤ ψ_i` for the `M/D/1` departure chains (`_main.tex`, Section 2.2.2, line 312)**
   - **Printed statement**: Pathwise queue-length domination between the partial-initial-job chain $\mathcal{Q}'$ (stationary distribution $\bm{\omega}$) and standard $M/D/1$ chain $\mathcal{Q}$ (stationary distribution $\bm{\psi}$) is claimed to imply $\omega_i \le \psi_i$ for all $i \in \mathbb{N}$, and hence $\sum_{i = 1}^\infty i \omega_i \le \sum_{i = 1}^\infty i \psi_i < \infty$.
   - **Discrepancy**: Pathwise domination implies stochastic domination of upper tails $\omega([k, \infty)) \le \psi([k, \infty))$ for every $k \in \mathbb{N}$ (which suffices for the first-moment inequality), rather than pointwise domination $\omega_i \le \psi_i$ at every positive state $i$. Because $\mathcal{Q}'$ shifts mass downward into low states, $\omega_1$ can strictly exceed $\psi_1$ while all standing assumptions hold ($0 < \lambda_1 < \beta = 1 < \lambda_1 + \lambda_2$). Specifically, for $\lambda_1 = 9/10$, $\lambda_2 = 1/5$, $\beta = 1$, and $g$ equal to the excursion overshoot density, $\psi_1 \le 1467/10000 < 57627/386950 < \omega_1$.
   - **Formalization & repair**: `erratum_line312_counterexample` and `erratum_line312_repaired` in [`QueueErrata.lean`](Papers/arxiv_2403_11443/QueueErrata.lean) establish the explicit counterexample and prove the sharp repair via upper-tail domination `partialMD1StationaryDist_Ici_le` and first-moment domination `tsum_mul_partialMD1StationaryDist_le`. (Note that Appendix A.2, `_main.tex` line 724, already deduces the first-moment inequality directly without stating $\omega_i \le \psi_i$.)

5. **Off-by-one threshold index `β_K` instead of `β_{K - 1}` (`_main.tex`, Section 3, line 471)**
   - **Printed statement**: Section 3 defines the threshold vector $\bm{\beta} = (\beta_1, \dots, \beta_{K - 1})$ with $K - 1$ components (line 451), then writes the upper regime as $\alpha > \beta_K$ with uniform bound over $2K$ constants $\zeta_1^-, \zeta_1^+, \dots, \zeta_K^-, \zeta_K^+$ (line 471).
   - **Discrepancy**: Only $K - 1$ thresholds exist ($\beta_1, \dots, \beta_{K - 1}$), so $\beta_K$ is undefined and the upper regime above the top threshold is $\alpha > \beta_{K - 1}$ (e.g., for $K = 3$, $\bm{\lambda} = (1, 1, 1)$, $\bm{\beta} = (3/2, 5/2)$, and $\alpha = 11/4 > \beta_2$).
   - **Formalization & repair**: `erratum_line471_counterexample` and `erratum_line471_repaired` in [`Errata.lean`](Papers/arxiv_2403_11443/Errata.lean) formalize the three-regime partition (`0 < α < β₁`, `∃ k, α ∈ [β_k, β_{k+1}]`, and `β_{K-1} < α`) and bound the regret over the `2(K - 1)` constants; all Section 3 modules use the repaired index $\beta_{K - 1}$.

6. **Non-equivalence of continuous-time crossing and integer-grid check (`_main.tex`, Appendix A.5, line 845)**
   - **Printed statement**: Inside the proof of Corollary 9 ($\alpha = 1$, $n = T \in \mathbb{N}$, $\lambda_{1, 2} < 1$), line 845 writes
     $$\mathbb{P}\big(\exists t \in [0, n] : n - (N_{1, n/\alpha}(t) + N_{2, n/\alpha}(t)) < \lambda_{1, 2} t\big) = \mathbb{P}\big(\exists t \in \{0, 1, \dots, n - 1\} : n - (N_{1, n/\alpha}(t) + N_{2, n/\alpha}(t)) \le \lambda_{1, 2} t\big).$$
   - **Discrepancy**: An arrival inside an open unit interval $(k, k + 1)$ can cross strictly below the $\lambda_{1, 2}$-line between integer grid points while staying strictly above at both endpoints $k$ and $k + 1$ (when $k + 1 = n$). On `canonicalTwoClassMeasure (1/2) (1/4)` with $n = 2$, the integer-grid event is almost surely contained in the continuous crossing event and has strictly smaller probability, separated by the event $\{N_1([0, 1/2]) = 1,\, N_1([0, 2]) = 1,\, N_2([0, 2]) = 0\}$ of probability $\frac{1}{4} e^{-3/2} > 0$.
   - **Formalization & repair**: `erratum_line845_path_counterexample`, `erratum_line845_prob_strict_lt`, and `erratum_line845_repaired` in [`Errata.lean`](Papers/arxiv_2403_11443/Errata.lean) establish the strict probability gap and prove the sharp containment into the shifted grid event $\{\exists k \in \{0, \dots, n - 1\} : n - (N_1(n - k) + N_2(n - k)) < \lambda_{1, 2}(k + 1)\}$ (used directly in `RegimeBounds.prob_cross_high_alpha_le`).
