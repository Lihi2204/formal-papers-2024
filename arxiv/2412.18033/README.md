# Distributed Priority-Based Load Shedding over Time-Varying Communication Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`)
of Adel Aghajan, Miguel Jimenez-Aparicio, Michael E. Ropp, and Jorge I. Poveda, *Distributed
Priority-Based Load Shedding over Time-Varying Communication Networks* (`arXiv:2412.18033v1`).

## Formalization Notes

During the Lean 4 formalization of Adel Aghajan, Miguel Jimenez-Aparicio, Michael E. Ropp, and Jorge I. Poveda, *Distributed Priority-Based Load Shedding over Time-Varying Communication Networks* (`arXiv:2412.18033v1`), seven minor statement and proof discrepancies in the preprint were identified and resolved:

1. **Sign of surrogate root domain in Lemma 3 (Section III-A)**:
   - *Source statement*: States that $\hat{f}(0) = 0$ and restricts the root $\hat{z}$ solving $\hat{f}(\hat{z}) = \mathbb{P}$ to $\hat{z} \in \mathbb{R}_{\ge 0}$.
   - *Discrepancy*: By Definition 3, $\mathbf{w}_c(z - C(\ell)) = \frac{z - C(\ell)}{c} + 1 > 0$ whenever $-c < z - C(\ell) < 0$. Consequently, whenever at least one positive-demand load satisfies $0 \le C(\ell) < c$, we have $\hat{f}(0) > 0$, so for any target power loss $0 < \mathbb{P} < \hat{f}(0)$ the unique root $\hat{z}$ of $\hat{f}(\hat{z}) = \mathbb{P}$ is strictly negative ($\hat{z} \in [-c, 0)$).
   - *Counterexample & repair*: Disproved on a two-load system ($d = (2, 2)$, $C = (0.1, 0.6)$, $c = 0.5$, $\mathbb{P} = 1$, where $\hat{f}(0) = 1.6$ and the unique root is $\hat{z} = -0.15$) in `Papers.arxiv_2412_18033.counterexample_surrogateCCF_neg_root` (`Defs.lean`). Amended in `lem_approxZstar_gt`, `lem_approxZstar_eq`, and `lem_approxZstar` (`Defs.lean`) by allowing $\hat{z} \in \mathbb{R}$.

2. **Minimum vs. maximum in the proof of Lemma 1 (Appendix)**:
   - *Source proof*: Defines $z' = \min_{z \in \{C(\ell) \mid \ell \in \mathcal{L}\} : z < \tilde{z}} z$ for $\tilde{z} \notin \{C(\ell) \mid \ell \in \mathcal{L}\}$ and asserts $f(\tilde{z}) = f(z')$.
   - *Discrepancy*: If $\{C(\ell) \mid C(\ell) < \tilde{z}\}$ contains two or more distinct values, its minimum $z'$ leaves intermediate load criticalities strictly between $z'$ and $\tilde{z}$, so $f(z')$ can be strictly less than $f(\tilde{z})$; the equality $f(\tilde{z}) = f(z')$ requires $z' = \max_{z \in \{C(\ell) \mid \ell \in \mathcal{L}\} : z < \tilde{z}} z$ (and when $\{C(\ell) \mid C(\ell) < \tilde{z}\} = \emptyset$, $f(\tilde{z}) = 0 < \mathbb{P}$ directly contradicts $f(\tilde{z}) \ge \mathbb{P}$).
   - *Repair*: Proved cleanly in `Papers.arxiv_2412_18033.obs_zstar` (`Defs.lean`) using `Finset.sup'` over $\{C(\ell) \mid C(\ell) < \tilde{z}\}$ when nonempty and $f(\tilde{z}) = 0$ when empty.

3. **Step sign in Algorithm 1 Line 6 (Section III-B)**:
   - *Source display*: Algorithm 1 Line 6 writes $x_j(t+1) \leftarrow \sum_{k=1}^n w_{kj}(t) x_k(t) + \eta(t)[\hat{f}_j(x_j(t)) - p_j(t)]$, whereas Equation (10) and Equation (17) write $x(t+1) = W(t) x(t) - \eta(t)(g(t) - p(t))$.
   - *Discrepancy*: Since $\hat{f}_j$ is non-decreasing, the plus sign in Line 6 creates positive feedback away from $\hat{z}$; the minus sign in Equation (10) is the intended descent/root-finding update.
   - *Repair*: Formalized with the minus sign matching Equations (10) and (17) in `Papers.arxiv_2412_18033.loadSheddingStep` and `Papers.arxiv_2412_18033.loadSheddingSeq` (`LoadSheddingAlgorithm.lean`).

4. **Time-varying vs. limit integrand in Assumption 5 (Section IV-A)**:
   - *Source statement*: Writes $\left|H(z) - \frac{1}{n} \sum_{i=1}^n \lim_{t\to\infty} h_i(z, t)\right| \le \theta \eta(t)$.
   - *Discrepancy*: Since $H(z) \triangleq \frac{1}{n} \sum_{i=1}^n \lim_{t\to\infty} h_i(z, t)$ (Section IV-A), the left-hand side as printed is identically $0$. In the proof of Proposition 1 (Section IV-A), the bound is applied to the time-varying average $\frac{1}{n} \sum_{i=1}^n h_i(z, t)$.
   - *Repair*: Formalized as $\left|H(z) - \frac{1}{n} \sum_{i=1}^n h_i(z, t)\right| \le \theta \eta(t)$ in `Papers.arxiv_2412_18033.IsAvgLimitApprox` (`DistributedRootFinding.lean`).

5. **Step-size regularity in Lemma 4 (Section IV-A)**:
   - *Source statement*: Claims $|x_i(t) - \bar{x}(t)| \le \nu \eta(t)$ for all $i \in [n]$ and $t > 0$ assuming only boundedness of $y_i(t)$ and Assumption 6 (`IsMixingMatrixSeq`).
   - *Discrepancy*: Without step-size regularity linking $\eta(s)$ to $\eta(t)$ (for instance, $\eta(t) > 0$ and the asymptotic ratio condition $\forall r > 1,\, \exists N,\, \forall t \ge N,\, \eta(t) \le r \eta(t+1)$, which holds for $\eta(t) = 1/(t+1)$ and any polynomially decaying step size), the linear rate $|x_i(t) - \bar{x}(t)| \le \nu \eta(t)$ can fail even when $\eta(t) > 0$ satisfies all of Assumption 7 ($\sum_{t=0}^\infty \eta(t) = \infty$ and $\sum_{t=0}^\infty \eta(t)^2 < \infty$)—for example, taking $\eta(t) = (1/4)^t$ for even $t$ and $\eta(t) = 1/(t+1)$ for odd $t$ while $x_0(t) = -x_1(t) = (1/2)^t$.
   - *Counterexample & repair*: Disproved on a two-node constant doubly stochastic network with the strictly positive Robbins–Monro schedule above in `Papers.arxiv_2412_18033.counterexample_consensus_linear_rate_without_stepsize_regularity` (`NetworkConsensus.lean`). Repaired via the unconditional geometric convolution bound `exists_geometric_consensus_bound` (which holds for all $\eta(t) \ge 0$ and suffices for Proposition 1 via `tendsto_and_summable_mul_sub_vecMean`), the $O(\eta(t))$ rate under asymptotic step-size regularity `exists_linear_stepsize_consensus_rate`, and the unconditional $O(1/(t+1))$ rate `exists_harmonic_stepsize_consensus_rate` (via `harmonicStepsize_linear_regularity`, `NetworkConsensus.lean`).

6. **Subsequential root selection in Proposition 1 and sign condition in Lemma 5 (Section IV-A and Appendix)**:
   - *Source proofs*: In Proposition 1, after extracting a subsequential limit $\tilde{z} = \lim_{k\to\infty} \bar{x}(t_k)$ with $H(\tilde{z}) = 0$, the proof sets $z^\star = \tilde{z}$ without verifying Assumption 4-3 ($(z - \tilde{z}) H(z) \ge 0$ for all $z \in \mathbb{R}$), which may fail if $H$ has multiple roots. In Lemma 5, the proof justifies $u(T(t)-1) \ge z^\star$ by writing $u(T(t)-1) > 0$ rather than $H(u(T(t)-1)) > 0$ (which holds by minimality of $T(t)$ and yields $(u(T(t)-1) - z^\star) H(u(T(t)-1)) \ge 0 \implies u(T(t)-1) \ge z^\star$).
   - *Repair*: In `Papers.arxiv_2412_18033.tendsto_distributedRootSeq_of_assumptions` (`DistributedRootFinding.lean`), convergence of $\bar{x}(t)$ to a root $z^\star$ of $H$ is established directly from Robbins–Siegmund convergence of $(\bar{x}(t) - z_0)^2$ and vanishing increments $\bar{x}(t+1) - \bar{x}(t) \to 0$; `Papers.arxiv_2412_18033.bounded_of_dissipative_step` (`NetworkConsensus.lean`) proves uniform boundedness directly by induction using $(z - z^\star) H(z) \ge 0$.

7. **Time-index boundary ($t > 0$ vs. $t \ge 0$) between Assumption 2 and Assumption 6 (Sections II-A & IV-A)**:
   - *Source statement*: Assumption 2 requires persistent $B$-connectivity of the communication graph for all $t > 0$, whereas Assumption 6 states spanning-tree connectivity of the directed $\gamma$-threshold union graph $\mathcal{G}_B(t) = ([n], \bigcup_{\tau = tB+1}^{(t+1)B} \mathcal{E}^\gamma(W(\tau)))$ for all $t \ge 0$ (including $t = 0$).
   - *Alignment*: All consensus and convergence proofs (`exists_geometric_consensus_bound`, `tendsto_and_summable_mul_sub_vecMean`, `tendsto_distributedRootSeq_of_assumptions`, and Theorem 1) only invoke block connectivity on blocks $m = r_0 / B + 1 \ge 1$ ($t > 0$). Formalizing `IsMixingMatrixSeq` (`NetworkConsensus.lean`) with the directed threshold graph $\mathcal{E}^\gamma(W(\tau)) = \{(j, i) \mid W_{ij}(\tau) > \gamma\}$, `HasSpanningRootedTree`, and $t > 0$ matches Assumption 2 directly and makes Proposition 1 and Lemma 4 slightly stronger (requiring no connectivity on block $t = 0$) while encompassing asymmetric directed doubly stochastic networks (verified on the constant $3$-cycle in `isMixingMatrixSeq_directedCycle3`).

## Source & Attribution

- **Title**: *Distributed Priority-Based Load Shedding over Time-Varying Communication Networks*
- **Author(s)**: Adel Aghajan, Miguel Jimenez-Aparicio, Michael E. Ropp, Jorge I. Poveda
- **Copyright**: Copyright © 2024 Adel Aghajan, Miguel Jimenez-Aparicio, Michael E. Ropp, Jorge I. Poveda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18033 (`arXiv:2412.18033v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0); adapted mathematical content retains the source paper's CC BY 4.0 attribution and warranty disclaimer.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, assumptions, lemmas, propositions, algorithms, and convergence theorems in Sections II–IV of `arXiv:2412.18033v1`—together with the Section III-A tie example, the Section III-C continuous action-space variation, the Section V-B four-region line-graph communication topology, and the Section V-C four-region continuous benchmark—are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Included**:
  - Priority-based discrete load-shedding formulation, sorted-prefix optimality, regional load partition, and composite criticality (Section II-B–D).
  - Persistent $B$-connectivity of time-varying communication graphs (Section II-A, Assumption 2) and symmetric Metropolis–Hastings mixing matrix construction (Section IV-B).
  - Cumulative criticality functions (CCFs), right-continuity, optimal thresholds $z^*$, tie-set excess-shedding bounds, piecewise-linear Lipschitz surrogate CCFs $\hat{f}$, root recovery (`lem_approxZstar`), and strict isolation gaps around $\hat{z}$ (Section III-A).
  - Distributed consensus-plus-innovation root-finding dynamics, deterministic Robbins–Siegmund convergence, discrete-time dissipative boundedness, geometric and $O(\eta(t))$ consensus contraction bounds, and asymptotic root convergence (Section IV-A, Proposition 1, Proposition 2, Lemma 4, Lemma 5).
  - Distributed priority-based load-shedding algorithm (Algorithm 1), local power-loss tracking (Assumption 3), finite-time regional threshold convergence to $\hat{\zeta}_j$, and global recovery of $z^*$ (Section III-B & Section IV-B, Theorem 1).
  - Continuous action-space priority load shedding, closed-form continuous shedding rule, distributed root convergence, and the four-region continuous benchmark (Section III-C & Section V-C).
- **Outside theorem-proving scope**:
  - Time-domain Simulink transient frequency simulations of the 29-bus Quebec grid and Monte Carlo rate-of-change-of-frequency (ROCOF) simulation plots in Section V-B (Figures 2, 4, 5, and 6).

Seven compiled-source statement and proof discrepancies identified during formalization are documented in `## Formalization Notes`, accompanied by explicit compiling counterexamples and proved repairs.

## Module Map

- [`Papers/arxiv_2412_18033/Defs.lean`](Papers/arxiv_2412_18033/Defs.lean): Section II-B–D priority-based load sets (`IsPriorityBased`, `IsOptimalPrioritySet`, `sortedPrefix`), regional partition (`regionLoads`, `compositeCriticality`), and Section III-A CCFs (`ccf`, `IsOptimalThreshold`, `obs_zstar`), surrogate CCFs (`IsCritGap`, `minCritGap`, `ramp`, `surrogateCCF`, `obs_fequalfhat`, `lem_approxZstar`, `exists_pos_isolation_gap`), and regional decomposition (`regionalCCF`, `regionalSurrogateCCF`, `regionalMinCrit`, `inf_regionalMinCrit_eq_zStar`).
- [`Papers/arxiv_2412_18033/NetworkConsensus.lean`](Papers/arxiv_2412_18033/NetworkConsensus.lean): Section II-A directed threshold graphs and persistent $B$-connectivity (`thresholdGraph`, `HasSpanningRootedTree`, `IsBConnected`, `IsMixingMatrixSeq`, `isMixingMatrixSeq_directedCycle3`), Section IV-B Metropolis–Hastings matrices (`metropolisHastingsMatrix`, `isMixingMatrixSeq_metropolisHastings`), Section IV-A deterministic Robbins–Siegmund convergence (`robbins_siegmund_deterministic`), dissipative trajectory boundedness (`bounded_of_dissipative_step`), and consensus contraction rates (`exists_geometric_consensus_bound`, `exists_linear_stepsize_consensus_rate`, `harmonicStepsize_linear_regularity`, `exists_harmonic_stepsize_consensus_rate`).
- [`Papers/arxiv_2412_18033/DistributedRootFinding.lean`](Papers/arxiv_2412_18033/DistributedRootFinding.lean): Section IV-A generalized distributed root-finding dynamics (`distributedRootStep`, `distributedRootSeq`), regularity/approximation/step-size conditions (`IsUniformlyBoundedLipschitzRoot`, `IsAvgLimitApprox`, `IsRobbinsMonroStepsize`, `harmonicStepsize`), and Proposition 1 (`tendsto_distributedRootSeq_of_assumptions`, `tendsto_distributedRootSeq_unique_root`).
- [`Papers/arxiv_2412_18033/ContinuousShedding.lean`](Papers/arxiv_2412_18033/ContinuousShedding.lean): Section III-C continuous priority-based load shedding (`IsContinuousPriorityShedding`, `continuousCCF`, `continuousSheddingSol`, `isContinuousPriorityShedding_continuousSheddingSol`), necessity of integer criticalities (`counterexample_continuousSheddingSol_non_int`), and the Section V-C four-region continuous benchmark (`sec5Cont_benchmark`).
- [`Papers/arxiv_2412_18033/LoadSheddingAlgorithm.lean`](Papers/arxiv_2412_18033/LoadSheddingAlgorithm.lean): Section III-B distributed load-shedding iteration (`loadSheddingStep`, `loadSheddingSeq`, `regionalThresholdSeq`), local power-loss estimation (`IsPowerLossEstimate`), Theorem 1 (`tendsto_and_finiteTime_loadShedding`, `exists_mixing_stepsize_finiteTime_convergence`, `exists_mixing_finiteTime_convergence_of_stepsize`), Section III-C distributed root convergence (`tendsto_continuousLoadShedding_of_assumptions`), and the Section V-B four-region line-network benchmark (`sec5LineGraph`, `sec5Line_fourRegion_finiteTime_convergence`).
