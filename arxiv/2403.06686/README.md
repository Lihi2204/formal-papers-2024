# Non-Convex Relaxation and 1/2-Approximation Algorithm for the Chance-Constrained Binary Knapsack Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Junyoung Kim and Kyungsik Lee**, *"Non-convex relaxation and 1/2-approximation algorithm for the chance-constrained binary knapsack problem"*, `arXiv:2403.06686v1` (2024).

## Formalization Notes

Source: Junyoung Kim and Kyungsik Lee, *"Non-convex relaxation and 1/2-approximation algorithm for the chance-constrained binary knapsack problem"*, `arXiv:2403.06686v1` (`main.tex`).

### 1. Boundary Threshold $\rho = 1/2$ in Proposition 8 and Algorithm 1

- **Compiled location**: Proposition 8 (`main.tex`, lines 831–845, including Eq. (10)) and Algorithm 1 (`main.tex`, lines 980–986).
- **Source statement**: Under the paper's standing threshold assumption $\rho \ge 0.5$ (`main.tex`, line 208), Proposition 8 states that for $\{k, l\} \subseteq N$ with $\sigma_k^2 / c_k \le \sigma_l^2 / c_l$, a reverse point uniquely exists if and only if $\sigma_k^2 / c_k < \sigma_l^2 / c_l$ and $a_k / c_k > a_l / c_l$ (Eq. (10)). Algorithm 1 tests Eq. (10) and solves $p_k(\delta) = p_l(\delta)$ (Eq. (11)).
- **Note**: At the boundary $\rho = 1/2$, the standard normal quantile vanishes ($\Phi^{-1}(1/2) = 0$), so $a_j(\delta) = a_j$ and $p_j(\delta) = c_j / a_j$ are independent of $\delta > 0$. Consequently, when $\rho = 1/2$ and Eq. (10) holds, the sequence $\tau(\delta)$ is constant across all $\delta > 0$, the equation $p_k(\delta) = p_l(\delta)$ reduces to $0 = a_l / c_l - a_k / c_k \ne 0$ (no positive root), and no reverse point exists.
- **Counterexample in Lean**: `Papers.arxiv_2403_06686.rhoHalfCounterexample` and `Papers.arxiv_2403_06686.rhoHalfCounterexample_hasReverseCondition_and_no_reversePoint` in `Papers/arxiv-2403.06686/ReversePoints.lean` exhibit a 2-item `CKPInstance 2` with $\rho = 1/2$ satisfying all standing assumptions of Section 1 together with Eq. (10) while admitting no reverse point.
- **Formalization**: `CKPInstance.existsUnique_isReversePoint_iff` adds the strict quantile threshold hypothesis `1 / 2 < P.ρ` (equivalently `0 < P.phi`), while `CKPInstance.isReversePoint_iff_phi_pos_and_eq_pairReverseVal` states the unconditional characterization across all $\rho \in [1/2, 1)$. Setting `CKPInstance.reversePointFinset` to $\emptyset$ when $\Phi^{-1}(\rho) = 0$ ensures that Propositions 9 and 11 and Algorithms 1 and 2 hold unconditionally for every $\rho \in [1/2, 1)$.

### 2. Inequality Direction in the Proof of Theorem 4

- **Compiled location**: Proof of Theorem 4 (`main.tex`, lines 1084–1086).
- **Source proof step**: To show that $x^A$ is a $1/2$-approximate solution for the maximization problem CKP, lines 1084–1085 display
  $$\sum_{j \in N} c_j x^A_j = \max\left\{\sum_{j \in N} c_j x^U_j, \sum_{j \in N} c_j x^D_j\right\} \le \sum_{j \in N} c_j x^U_j + \sum_{j \in N} c_j x^D_j \le 2 z_{OPT}$$
  and conclude from $\sum_{j \in N} c_j x^A_j \le 2 z_{OPT}$ that $x^A$ is a $1/2$-approximate solution.
- **Note**: For a maximization problem, a $1/2$-approximation requires the lower bound $\frac{1}{2} z_{OPT} \le \sum_{j \in N} c_j x^A_j$ (equivalently $z_{OPT} \le 2 \sum_{j \in N} c_j x^A_j$, matching the $\le 50\%$ optimality gap cited in `main.tex`, line 1281), whereas the displayed chain proves an upper bound $\sum_{j \in N} c_j x^A_j \le 2 z_{OPT}$ that holds trivially for every feasible solution (including $x = 0$).
- **Counterexample to the proof step in Lean**: `Papers.arxiv_2403_06686.witnessInstance_zero_le_two_zOPT_not_half_approx` in `Papers/arxiv-2403.06686/ApproxAlgorithm.lean` verifies on the 3-item `witnessInstance` that $0 \in \mathrm{feasibleISP}$ satisfies $\mathrm{obj}(0) \le 2 z_{OPT}$ while failing $\frac{1}{2} z_{OPT} \le \mathrm{obj}(0)$.
- **Formalization**: The statement of Theorem 4 holds unchanged under all standing assumptions via the lower-bound chain
  $$z_{OPT} \le z_{NC} = \sum_{j \in N} c_j x^\star_j \le \sum_{j \in N} c_j x^D_j + \sum_{j \in N} c_j x^U_j \le 2 \max\left\{\sum_{j \in N} c_j x^D_j, \sum_{j \in N} c_j x^U_j\right\} = 2 \sum_{j \in N} c_j x^A_j,$$
  proved in `CKPInstance.zNC_le_two_mul_obj_approxSol`, `CKPInstance.zOPT_le_two_mul_obj_approxSol`, and `CKPInstance.half_mul_zOPT_le_obj_approxSol`.

### 3. Inclusion Direction in the Proof of Proposition 4

- **Compiled location**: Proof of Proposition 4 (`main.tex`, lines 444–466).
- **Note**: After stating the correct inclusion $\mathcal{P}_P \subseteq \mathcal{P}_R = \mathcal{P}_C$ earlier in the proof, the final sentence writes $\mathcal{P}_R \subseteq \mathcal{P}_P$. `CKPInstance.feasibleP_subset_feasibleC` proves the intended inclusion `P.feasibleP ⊆ P.feasibleC` unconditionally (without requiring $\sigma_j > 0$), yielding $z_P \le z_C$.

### 4. Strict vs. Non-Strict Integrality Gap Bound Following Theorem 2

- **Compiled location**: Proof and discussion of Theorem 2 (`main.tex`, lines 522–534).
- **Note**: Theorem 2 proves $z_{NC} \le 2 z_{OPT}$, and the subsequent text states that the integrality gap is "always less than 1" while displaying $(z_{NC} - z_{OPT}) / z_{OPT} \le z_{OPT} / z_{OPT} = 1$. Both the strict bound (`CKPInstance.zNC_lt_two_mul_zOPT`, `CKPInstance.integralityGap_zNC_lt_one`) and the non-strict bound (`CKPInstance.zNC_le_two_mul_zOPT`, `CKPInstance.integralityGap_zNC_le_one`) hold under the standing assumptions and are formalized.

### 5. Fractional Variable Count in the Proof of Proposition 2

- **Compiled location**: Proof of Proposition 2 (`main.tex`, line 396).
- **Note**: The proof writes "more than two fractional variables" where "at least two fractional variables" is intended; `CKPInstance.exists_isMaxOn_feasibleNC_hasAtMostOneFractional` handles any two distinct fractional coordinates directly.

## Source & Attribution

- **Title**: *Non-convex relaxation and 1/2-approximation algorithm for the chance-constrained binary knapsack problem*
- **Author(s)**: Junyoung Kim, Kyungsik Lee
- **Copyright**: Copyright © 2024 Junyoung Kim, Kyungsik Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06686 (`arXiv:2403.06686v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2403_06686` and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional conjecture hypotheses.

- **Formalized scope**: All mathematical definitions, problem formulations, probabilistic-to-second-order-cone reformulations, submodularity and polymatroid extreme-point properties, propositions, examples, algorithms, optimality proofs, integrality-gap bounds, and asymptotic operation-count bounds across Sections 1–4 (`main.tex` lines 178–1107), together with the subset-sum (`c_j = a_j` implies `Q = ∅`) and `50%` relative-gap properties stated in Section 5 (`main.tex` lines 1214 and 1281).
- **Non-theorem empirical scope**: Section 5 (`Computational test results`, Tables 1 and 2) reports empirical C++/XPRESS solver wall-clock times and average duality gaps on randomly generated instances, which are outside mathematical theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2403.06686.lean` | Top-level umbrella exporting all paper modules. |
| `Papers/arxiv-2403.06686/Defs.lean` | `CKPInstance`, product Gaussian weight measure `weightMeasure`, chance-constraint equivalence `chanceConstraint_iff_gConvex_le`, submodularity and polymatroid extreme points for `F`, feasible sets and optimal values (`zOPT`, `zNC`, `zP`, `zC`), `integralityGap`, and 3-item `witnessInstance`. |
| `Papers/arxiv-2403.06686/RelaxationComparison.lean` | Section 2: capacity binding `g_eq_b_of_isMaxOn_feasibleNC`, near-integral optima `exists_isMaxOn_feasibleNC_hasAtMostOneFractional`, ordering `zNC ≤ zP ≤ zC`, Goyal–Ravi `exam1Instance` (`zOPT = 3`, `Ω(√n)` polyhedral/convex integrality gap), and `zNC < 2 * zOPT` (non-convex integrality gap `< 1`). |
| `Papers/arxiv-2403.06686/ParametricReformulation.lean` | Section 3.1: parametric weights `paramWeight`, ratios `paramRatio`, canonical tie-broken sequence `tau`, greedy packing `greedyPack` and `paramSol`, surrogate fractional knapsack `feasibleFK`, and single-variable NCR equivalence `sSup_paramSol_eq_zNC`. |
| `Papers/arxiv-2403.06686/DeltaBounds.lean` | Section 3.2: variance bounds `0 ≤ deltaL ≤ varSum x* ≤ deltaU` and greedy closed-form characterizations `deltaU_eq_varSum_greedyPack_tauMax`, `deltaU_eq_max_zero_tauMax`, and `deltaL_eq_varSum_greedyPack_tauMin`. |
| `Papers/arxiv-2403.06686/ReversePoints.lean` | Section 3.2: relative order `PrecedesInTau`, reverse points `IsReversePoint`, algebraic condition `HasReverseCondition`, finite reverse-point set `reversePointFinset` (`card ≤ n(n - 1)/2`), candidate set `deltaCandFinset`, `ρ = 1/2` boundary witness `rhoHalfCounterexample`, and 3-item `exam2Instance` (`Q = {1, 4, 9}`). |
| `Papers/arxiv-2403.06686/SortingComplexity.lean` | Comparison-counted merge sort `mergeSortWithCount` and `sortFinWithCount` (`≤ n ⌈log₂ n⌉` comparisons, recovering `Tuple.sort`) and asymptotic bounds `isBigO_deltaBoundCost` (`O(n log n)`), `isBigO_algEnumCostBound` (`O(n^3 log n)`), and `isBigO_algApproxCostBound` (`O(n^3 log n)`). |
| `Papers/arxiv-2403.06686/NonConvexAlgorithm.lean` | Section 3.2: reduced candidate set `deltaStarFinset` (`|Δ★| ≤ |Δ|`), sufficiency `exists_mem_deltaStarFinset_tau_eq`, `computeDeltaU`/`computeDeltaL`, Algorithm 1 (`algEnum`, `algEnumCanonical`), unconditional exactness `algEnum_eq_zNC`, cost bound `algEnum_cost_le`, and subset-sum `Q = ∅` reduction. |
| `Papers/arxiv-2403.06686/ApproxAlgorithm.lean` | Section 4: `approxLower` (`x^D`), `approxSingleton` (`x^U`), `approxSol` (`x^A`), Algorithm 2 (`algApprox`, `algApproxCanonical`), ISP feasibility, `1/2`-approximation `half_mul_zOPT_le_obj_approxSol` (`zOPT ≤ 2 * obj x^A`), and `O(n^3 log n)` cost bound `algApprox_cost_le`. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Chance constraint `(1)` ↔ SOCP `(2)` (lines 211–217) | `CKPInstance.map_sum_mul_weightMeasure`, `CKPInstance.chanceConstraint_iff_gConvex_le` |
| Polymatroid formulation `(3)` (lines 357–367) | `CKPInstance.isSubmodular_F`, `CKPInstance.greedyVec_mem_extremePoints_polymatroidPi`, `CKPInstance.feasibleP_eq_feasiblePAll` |
| Proposition 1 (`chap4:prop:pack`, line 385) | `CKPInstance.g_eq_b_of_isMaxOn_feasibleNC` |
| Proposition 2 (`chap4:prop:extreme`, line 392) | `CKPInstance.exists_isMaxOn_feasibleNC_hasAtMostOneFractional` |
| Proposition 3 (`chap4:prop:NCvsP`, line 417) | `CKPInstance.zNC_le_zP` |
| Proposition 4 (`chap4:prop:PvsC`, line 441) | `CKPInstance.ellipsoidalSet_subset_polymatroidPi`, `CKPInstance.feasibleP_subset_feasibleC`, `CKPInstance.zP_le_zC` |
| Theorem 1 (line 481) | `CKPInstance.zNC_le_zP_and_zP_le_zC` |
| Example 1 (`exam1`, line 491) | `exam1Instance`, `exam1Instance_zOPT` |
| Proposition 5 (`chap4:prop:polygap`, line 501) | `exam1Instance_polyhedral_integralityGap_ge`, `exists_polyhedral_integralityGap_omega_sqrt` |
| Theorem 2 (`chap4:prop:intgap`, line 522) | `CKPInstance.zNC_lt_two_mul_zOPT`, `CKPInstance.zNC_le_two_mul_zOPT`, `CKPInstance.integralityGap_zNC_lt_one` |
| Proposition 6 (`chap4:prop:surrogateknapsack`, line 609) | `CKPInstance.zFK_eq_zNC`, `CKPInstance.isMaxOn_feasibleNC_of_isMaxOn_feasibleFK` |
| Proposition 7 (`deltastaropt`, line 653) | `CKPInstance.paramSol_isMaxOn_feasibleFK`, `CKPInstance.paramSol_isMaxOn_feasibleNC`, `CKPInstance.sSup_paramSol_eq_zNC` |
| Example 2 (`exam2`, line 762) | `exam2Instance`, `exam2Instance_reversePointFinset`, `exam2Instance_tau_of_pos` |
| Proposition 8 (`prop:orderchange`, line 831) | `CKPInstance.existsUnique_isReversePoint_iff`, `CKPInstance.precedesInTau_of_isReversePoint` |
| Proposition 9 (`chap4:prop:equiv`, line 904) | `CKPInstance.exists_mem_deltaCandFinset_tau_eq` |
| Proposition 10 (`prop:bound`, line 930) | `CKPInstance.deltaU_eq_varSum_greedyPack_tauMax`, `CKPInstance.deltaL_eq_varSum_greedyPack_tauMin`, `CKPInstance.computeDeltaU`, `CKPInstance.computeDeltaL`, `isBigO_deltaBoundCost` |
| Proposition 11 (`prop:equivopt`, line 964) | `CKPInstance.exists_mem_deltaStarFinset_tau_eq`, `CKPInstance.exists_mem_deltaStarFinset_isMaxOn_feasibleNC` |
| Algorithm 1 & Theorem 3 (`chap4:alg:enum`, `thm:poly`, lines 971–1000) | `CKPInstance.algEnum`, `CKPInstance.algEnumCanonical`, `CKPInstance.algEnum_eq_zNC`, `CKPInstance.algEnum_cost_le`, `isBigO_algEnumCostBound` |
| Theorem 4 & Algorithm 2 (`thm:approx`, `chap4:alg:approx`, lines 1078–1105) | `CKPInstance.approxSol`, `CKPInstance.algApprox`, `CKPInstance.algApproxCanonical_spec`, `CKPInstance.half_mul_zOPT_le_obj_approxSol`, `isBigO_algApproxCostBound` |
