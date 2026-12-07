# Optimal Denial-of-Service Attacks Against Partially-Observable Real-Time Monitoring Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in `main.tex` (`arXiv:2409.16794v2`).

## Formalization Notes

All line and equation references below refer to the compiled text of `main.tex` (`arXiv:2409.16794v2`, up to `\end{document}` and excluding `\iffalse ... \fi` blocks). Each discrepancy below is accompanied by a compiling formal counterexample on the intended domain in [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean) and a sharp corrected statement proved under standard Lean axioms.

### 1. Theorem 1 (`main.tex:300–302, 318`): Finite Threshold `n ∈ ℕ` vs. Infinite Threshold `∞`

- **Source statement**: Theorem 1 (`main.tex:301`) asserts that for *any* given jamming cost $\lambda$, there exists a finite threshold $n \in \mathbb{N}$ such that the optimal policy is passive ($d_k = 0$) when $s_k < s_n$ and active ($d_k = 1$) when $s_k \ge s_n$. The proof (`main.tex:318`) likewise asserts the existence of $n \in \mathbb{N}$ where $\Delta V(s_i)$ changes sign.
- **Note**: When $\lambda \ge \lambda_\infty := \lim_{k\to\infty} \lambda(s_k)$ (and in particular whenever $\lambda > q / (2r)$), we have $\Delta V(s_k) = -\lambda + pq(V(s_{k+1}) - V(s_0)) < 0$ for every $k \in \mathbb{N}$. Consequently, the uniquely optimal threshold is infinite ($n = \infty$, never jamming, matching Theorem 2(iii) at `main.tex:466`), and every finite threshold $n \in \mathbb{N}$ fails to be canonical for the Bellman optimality equation and achieves strictly lower average reward than `thresholdPolicy ⊤`.
- **Lean counterexamples**:
  - `erratum_theorem1_ge_top` in [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean): proves that for all $0 < p < 1$, $0 < q < 1$, $0 < r \le 1/2$, and $\lambda \ge \lambda_\infty$, every $n \in \mathbb{N}$ fails `IsCanonicalPolicy` and gives strictly smaller `avgCausalReward` than `thresholdPolicy ⊤`.
  - `erratum_theorem1_counterexample` in [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean): concrete instance at $p = 1/2$, $q = 1/2$, $r = 1/4$, $\lambda = 2$, $k_0 = 0$ (where $q/(2r) = 1 < \lambda$ and $\lambda_\infty < 2$).
- **Formal repair**: Thresholds are typed as `ℕ∞` in [`BellmanThreshold.lean`](Papers/arxiv_2409_16794/BellmanThreshold.lean) (`bellmanThreshold`, `exists_optimal_thresholdPolicy`, `bellmanThreshold_eq_top_of_gt`, `avgCausalReward_coe_lt_bellmanGain_of_gt`), unifying Theorems 1 and 2 over `ℕ ∪ {∞}`.

### 2. Proposition 2 (Eq. (21), `main.tex:385–396`): Denominator `(1 - x)` vs. `(1 - w)` and Proof Sum

- **Source statement and proof**:
  1. Eq. (21) (`main.tex:389`) defines $w = (1 - p + pq)(1 - r)$ and $x = (1 - p + pq)(1 - 2r)$ on line 392, but prints `(1 - x)` instead of `(1 - w)` in the denominator of the third bracketed term (leaving $w$ unused):
     $$-\frac{pq(1-p)^n(1-r)^{n+2}}{r(1-z)(1-x)}.$$
  2. The proof (`main.tex:395`) writes $\overline{s}_n = \sum_{k=0}^\infty k\, u_n(s_k)$ rather than $\sum_{k=0}^\infty s_k\, u_n(s_k)$.
- **Note**:
  1. Exact summation of $\sum_{k=0}^\infty s_k\, u_n(s_k)$ yields `(1 - w)` in the third denominator (`avgEAoIIClosedForm`). At $p = 1/2$, $q = 1/2$, $r = 1/4$, $n = 0$, the printed expression equals $21/25$, whereas $\overline{s}_0 = 24/35$.
  2. At the same parameters, $\sum_{k=0}^\infty k\, u_0(s_k) = 3 \ne 24/35$.
- **Lean counterexamples**:
  - `erratum_prop2_counterexample` in [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean) evaluates `printedAvgEAoII (1/2) (1/2) (1/4) 0 = 21/25 ≠ 24/35 = avgEAoII (1/2) (1/2) (1/4) 0`.
  - `erratum_prop2_proof_sum_counterexample` in [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean) proves `(∑' k : ℕ, thresholdProb (1/2) (1/2) 0 k * (k : ℝ)) = 3 ≠ 24/35`.
- **Formal repair**: `avgEAoIIClosedForm` and `avgEAoII_coe_eq` in [`StationaryDistribution.lean`](Papers/arxiv_2409_16794/StationaryDistribution.lean) use `(1 - w)` in the third denominator and derive the closed form directly from $\sum_{k=0}^\infty s_k\, u_n(s_k)$.

### 3. Proposition 1 Proof (`main.tex:377`): Transition Factor `p(1 - q)` vs. `1 - p(1 - q)`

- **Source proof**: While Case III (`main.tex:375`) and Eq. (19) (`main.tex:358`) correctly use $1 - p(1 - q) = pq + 1 - p$, the recurrence sentence at `main.tex:377` prints $u_n(s_k) = p(1 - q)\, u_n(s_{k-1})$ for $k > n$ (and writes exponent $i - n$ in place of $k - n$ in the ensuing induction line).
- **Note**: For $k > n$, the only predecessor transitioning into $s_k$ is $s_{k-1}$ upon a failed transmission, which has probability $1 - p(1 - q)$ rather than $p(1 - q)$. At $p = 1/2$, $q = 1/2$, $n = 0$, $k = 1$, $p(1 - q) u_0(s_0) = 1/16 \ne 3/16 = u_0(s_1)$.
- **Lean counterexample**: `erratum_prop1_proof_recurrence_counterexample` in [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean).
- **Formal repair**: `thresholdProb_succ` and `thresholdProb_balance` in [`StationaryDistribution.lean`](Papers/arxiv_2409_16794/StationaryDistribution.lean) establish the exact balance equations using $(1 - p(1 - q))$ for $k > n$.

### 4. Algorithm 1 (`main.tex:641–657`) and Lemma 5 (`main.tex:659–661`): Step 2 Zero Denominator and Closed Assignment Intervals

- **Source algorithm and lemma**:
  1. Step 2 (`main.tex:645`) writes $W_0^i = \inf_{n \in \mathbb{N}} \frac{\overline{s}_n^i - \overline{s}_0^i}{\overline{d}_n^i - \overline{d}_0^i}$, whereas Step 8 (`main.tex:651`) minimizes over $\mathbb{N} \setminus M_j^i$ with $M_j^i = \{0, \dots, n_j^i\}$.
  2. Step 4 (`main.tex:647`) assigns $W(s_k^i) = W_0^i$ for $k \le n_1^i$, and Step 10 (`main.tex:653`) assigns $W(s_k^i) = W_j^i$ for $n_j^i < k \le n_{j+1}^i$. Lemma 5 (`main.tex:659–661`) asserts equivalence of Algorithm 1's output with Definition 3 (Eq. (36)).
- **Note**:
  1. Including $n = 0$ in Step 2 produces a vanishing denominator $\overline{d}_0^i - \overline{d}_0^i = 0$ (whereas $n > 0$ makes $\overline{d}_n^i - \overline{d}_0^i < 0$).
  2. Because the threshold policy with parameter $s_n$ acts passively on $\{s_k : k < n\}$ and actively on $\{s_k : k \ge n\}$, raising the threshold from $n_j^i$ to $n_{j+1}^i$ adds precisely the states $n_j^i \le k < n_{j+1}^i$ ($0 \le k < n_1^i$ for $j = 0$) to the passive set $D^i(W)$. Assigning $W_j^i$ on right-closed intervals $n_j^i < k \le n_{j+1}^i$ shifts every nonzero state's Whittle index by $-1$ on the EAoII subsystem (where $n_j^i = j$), contradicting Definition 3 (Eq. (36)), Lemma 5, and Theorem 3.
- **Lean counterexamples**:
  - `erratum_alg1_step2_denom_zero` (`paperLiteralStep2IndexSet`, `paperStep2_zero_denom_eq_zero` in [`WhittleAlgorithm.lean`](Papers/arxiv_2409_16794/WhittleAlgorithm.lean) and [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean)): shows $0$ belongs to the literal Step 2 index set and gives denominator $\overline{d}_0 - \overline{d}_0 = 0$.
  - `erratum_alg1_closed_interval_counterexample` (`paperClosedIntervalWhittleAlg_eaoii_succ` in [`WhittleAlgorithm.lean`](Papers/arxiv_2409_16794/WhittleAlgorithm.lean) and [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean)): proves at $p = 1/2$, $q = 1/2$, $r = 1/4$, $k = 1$ that `paperClosedIntervalWhittleAlg` returns a value strictly below `whittleIndex (passiveStates ...) 1`, whereas `repairedWhittleAlg` equals it.
- **Formal repair**: `whittleAlgStep` restricts Step 2 to $n > k$ (`n > 0` at $k = 0$) and `repairedWhittleAlg` assigns $W_j$ on the half-open intervals $n_j \le k < n_{j+1}$, matching `whittleIndex` for both general monotone systems (`repairedWhittleAlg_eq_whittleIndex`) and the EAoII subsystem (`repairedWhittleAlg_eaoii_eq`, `repairedWhittleAlg_eaoii_eq_intersectionLambda`) in [`WhittleAlgorithm.lean`](Papers/arxiv_2409_16794/WhittleAlgorithm.lean).

## Source & Attribution

- **Title**: *Optimal Denial-of-Service Attacks Against Partially-Observable Real-Time Monitoring Systems*
- **Author(s)**: Saad Kriouile, Mohamad Assaad, Amira Alloum, Touraj Soleymani
- **Copyright**: Copyright © 2024 Saad Kriouile, Mohamad Assaad, Amira Alloum, Touraj Soleymani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16794 (`arXiv:2409.16794v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, construction, lemma, proposition, theorem, and algorithm in `main.tex` (`arXiv:2409.16794v2`, up to `\end{document}`, excluding `\iffalse ... \fi` blocks) is formalized in `namespace Papers.arxiv_2409_16794` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Where exact statement or proof discrepancies occur in the compiled preprint—specifically finite vs. `ℕ∞` thresholds in Theorem 1, the `(1 - x)` vs. `(1 - w)` denominator and `k` vs. `s_k` integrand in Proposition 2, a proof recurrence typo in Proposition 1, and Step 2 index inclusion plus closed vs. half-open interval assignment in Algorithm 1 and Lemma 5—the sharp corrected statements are proved alongside compiling counterexamples to the literal source expressions (see `## Formalization Notes`).

The numerical simulation plots in Section 4 (Figures 2–4) are empirical plots rather than mathematical theorems; the parameter regimes of Sections 4.1 and 4.2 are formally instantiated as intended-domain witnesses (`singleSourceSection41_witness`, `multiSourceSection42_witness`). Remark 3 cites background literature on asymptotic optimality of Whittle index policies without stating a formal theorem in the paper.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2409_16794.lean`](Papers/arxiv_2409_16794/) | Umbrella module re-exporting all eight submodules. |
| [`SystemModel.lean`](Papers/arxiv_2409_16794/SystemModel.lean) | Binary symmetric Markov source (`sourceKernel`, `sourceLaw`), exact AoII & closed-form EAoII `s_k` (`ageOfIncorrect`, `eaoii`, `integral_ageOfIncorrect_eq_eaoii`), Lemma 1 (`eaoii_strictMono`), jamming transition kernel (`jammingKernel`), causal policy trajectory measures (`causalPolicyLaw`, `avgCausalReward`), and threshold policies (`thresholdPolicy`). |
| [`StationaryDistribution.lean`](Papers/arxiv_2409_16794/StationaryDistribution.lean) | Threshold DTMC (`thresholdKernel`, Figure 1), Proposition 1 (`thresholdProb`, `thresholdProb_balance`, `invariant_thresholdMeasure`), Cesàro ergodicity via bounded Poisson potential (`tendsto_policyTransitionOp_cesaro_threshold`), Proposition 3 (`avgActiveTime_coe_eq`), and Proposition 2 (`avgEAoIIClosedForm`, `avgEAoII_coe_eq`, `avgEAoII_top_eq`). |
| [`BellmanThreshold.lean`](Papers/arxiv_2409_16794/BellmanThreshold.lean) | Span-contracting relative value iteration on `ℕ →ᵇ ℝ`, Bellman optimality (`satisfiesACOE_bellman`, `bellman_eq_explicit`, `bellman_unique_of_bounded`), Lemma 2 (`bellmanPotential_mono_of_eaoii_le`), causal optimality (`avgCausalReward_le_bellmanGain`), and Theorem 1 over `ℕ∞` (`exists_optimal_thresholdPolicy`). |
| [`SingleSourceOptimal.lean`](Papers/arxiv_2409_16794/SingleSourceOptimal.lean) | Adjacent-threshold intersection sequence (`intersectionLambda`, `intersectionLambdaClosedForm`, `intersectionLambda_eq_closedForm`), Lemma 3 (`intersectionLambda_strictMono`), asymptotic threshold `intersectionLambdaTop`, Lemma 4 (`steadyReward_{ge_succ_of_le,lt_succ_of_gt,lt_of_gt_of_le,ge_of_le_of_gt}`), and Theorem 2 steady-state optimality (`optimalThreshold`, `steadyReward_le_optimalThreshold`). |
| [`WhittleIndex.lean`](Papers/arxiv_2409_16794/WhittleIndex.lean) | Passive sets (`passiveStates`, `strictPassiveStates`), Bellman–intersection equivalence (`mem_passiveStates_iff_bellmanAdvantage`, `bellmanThreshold_eq_optimalThreshold`), Definitions 2–3 (`IsIndexable`, `whittleIndex`), Proposition 4 (`isIndexable_passiveStates`, `isIndexable_strictPassiveStates`), and Lemma 6 (`quotient_ge_succ_of_strictMono_slope`, `avgEAoII_quotient_ge_succ`). |
| [`WhittleAlgorithm.lean`](Papers/arxiv_2409_16794/WhittleAlgorithm.lean) | Theorem 2 causal synthesis (`avgCausalReward_le_optimalThreshold`, `optimalThreshold_regime_{one,two,three}`), Theorem 3 (`whittleIndex_eq_intersectionLambda`, `whittleIndex_eq_closedForm`), general & EAoII Algorithm 1 and Lemma 5 (`whittleAlgStep`, `whittleAlgNext`, `repairedWhittleAlg_eq_whittleIndex`, `repairedWhittleAlg_eaoii_eq`), and literal Algorithm 1 discrepancy analysis (`paperLiteralStep2IndexSet`, `paperClosedIntervalWhittleAlg`). |
| [`LagrangianRelaxation.lean`](Papers/arxiv_2409_16794/LagrangianRelaxation.lean) | Multi-source RMAB (`multiJammingKernel`, `MultiCausalJammingPolicy`, `IsBudgetFeasiblePolicy`, `multiCausalPolicyLaw`, `multiAvgEAoII`), relaxed constraint and Lagrangian (`multiAvgActiveTime`, `lagrangianReward`), weak duality (`multiAvgEAoII_le_lagrangianReward_of_budgetFeasible`, `multiAvgEAoII_le_lagrangianReward_of_limsup_le`), and `N`-subsystem dual decomposition (`lagrangianReward_le_sum_bellmanGain`, `dual_decomposition_optimal`, `multiAvgEAoII_le_dual_bound_of_budgetFeasible`). |
| [`MultiSourcePolicy.lean`](Papers/arxiv_2409_16794/MultiSourcePolicy.lean) | Algorithm 2 (`whittleScore`, `whittleRank`, `whittleIndexAction`, `sum_whittleScore_le_whittleIndexAction`, `whittleIndexCausalPolicy`, `isBudgetFeasiblePolicy_whittleIndexCausalPolicy`, `multiAvgEAoII_whittleIndexCausalPolicy_le_dual_bound`), Section 4.1–4.2 witnesses, and formalization notes counterexamples. |

## Summary of Main Formalized Results

1. **System Model & EAoII Dynamics (Sections 2.1–2.3)**:
   - Binary symmetric Markov chain `sourceLaw` with switching probability $0 < r \le 1/2$, last-match lag `ageOfIncorrect`, closed-form EAoII `eaoii r k` (Eq. (3)) proved equal to `∫ ω, (ageOfIncorrect x₀ ω k : ℝ) ∂sourceLaw ...` (`integral_ageOfIncorrect_eq_eaoii`), and strict monotonicity `eaoii_strictMono` (Lemma 1).
   - Controlled jamming kernel `jammingKernel` (Eq. (4)), Markov expectation operator `jammingExpOp`, causal policy trajectory probability space `causalPolicyLaw`, and infinite-horizon average expected reward `avgCausalReward` (Eq. (5)).

2. **Single-Source Optimality (Section 2.4)**:
   - **Theorem 1**: Via span-contracting relative value iteration on `ℕ →ᵇ ℝ`, `bellmanPotential` and `bellmanGain` solve the average-cost Bellman equation (`satisfiesACOE_bellman`, `bellman_eq_explicit`), `bellmanPotential` increases with `eaoii` (Lemma 2), and `thresholdPolicy (bellmanThreshold ...)` attains `bellmanGain` while maximizing `avgCausalReward` over all `CausalJammingPolicy` (`exists_optimal_thresholdPolicy` over `ℕ∞`).
   - **Propositions 1–3**: Stationary distribution `thresholdProb` and `Kernel.Invariant` (`invariant_thresholdMeasure`), Cesàro ergodicity (`tendsto_policyTransitionOp_cesaro_threshold`, `avgCausalReward_threshold_eq`), closed-form average AAT `avgActiveTime_coe_eq` (Eq. (22)), and repaired closed-form average EAoII `avgEAoII_coe_eq` (Eq. (21)).
   - **Definition 1, Lemmas 3–4, Theorem 2**: Strict monotonicity and positivity of `intersectionLambda`, convergence to `intersectionLambdaTop`, pairwise/interval dominance inequalities (Eqs. (25)–(28)), and the three-regime optimal threshold characterization (`optimalThreshold_regime_one`, `optimalThreshold_regime_two`, `optimalThreshold_regime_three`) synthesizing Bellman and steady-state optimality over all causal policies (`avgCausalReward_le_optimalThreshold`).

3. **Multi-Source RMAB & Whittle Index Policy (Sections 3.1–3.3)**:
   - **Lagrangian Relaxation & Decomposition**: Product kernel `multiJammingKernel`, per-slot hard budget feasibility `IsBudgetFeasiblePolicy`, weak duality (`multiAvgEAoII_le_lagrangianReward_of_budgetFeasible`), and exact decomposition of the dual problem into `N` decoupled single-source problems (`dual_decomposition_optimal`, `multiAvgEAoII_le_dual_bound_of_budgetFeasible`).
   - **Indexability, Algorithm 1, Lemma 5, Lemma 6, Theorem 3**: Equivalence between Bellman-advantage and steady-state passive sets (`mem_passiveStates_iff_bellmanAdvantage`), Proposition 4 indexability (`isIndexable_passiveStates`, `isIndexable_strictPassiveStates`), Lemma 6 triangular quotient inequality (`quotient_ge_succ_of_strictMono_slope`, `avgEAoII_quotient_ge_succ`), closed-form Whittle index `whittleIndex_eq_intersectionLambda` / `whittleIndex_eq_closedForm` (Theorem 3), and correctness of repaired Algorithm 1 (`repairedWhittleAlg_eq_whittleIndex`, `repairedWhittleAlg_eaoii_eq`).
   - **Algorithm 2**: Deterministic top-`M` priority selector `whittleIndexCausalPolicy`, hard budget feasibility (`isBudgetFeasiblePolicy_whittleIndexCausalPolicy`), score-sum optimality (`sum_whittleScore_le_whittleIndexAction`), and Lagrangian dual bound (`multiAvgEAoII_whittleIndexCausalPolicy_le_dual_bound`).

4. **Verification**:
   - Build target: `lake build`
   - Axiom check: `lake exe axioms --module Papers.arxiv_2409_16794` (uses only `propext`, `Classical.choice`, `Quot.sound`).
