# A Stackelberg Game based on the Secretary Problem: Optimal Response is History Dependent

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David M. Ramsey, *"A Stackelberg Game based on the Secretary Problem: Optimal Response is History Dependent"* (`arXiv:2409.04153v1`).

## Source & Attribution

- **Title**: *A Stackelberg Game based on the Secretary Problem: Optimal Response is History Dependent*
- **Author(s)**: David Ramsey
- **Copyright**: Copyright © 2024 David Ramsey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04153 (`arXiv:2409.04153v1`); arXiv cs.GT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, finite-horizon evaluations, continuous-time integral identities, and certified numerical enclosures in `Papers/arxiv_2409_04153/` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, external axioms, or unproved conjecture assumptions.

Specifically covered across `sec_inc.tex` (`arXiv:2409.04153v1`, Sections 2–5 and Appendix A):

- **Section 2 (`SecretaryBasics.lean`, `PermutationModel.lean`)**: uniform distribution of absolute and relative ranks on `Equiv.Perm (Fin N)`, classical secretary DP `p1Value` and optimality of `p1Threshold`, exact exhaustive enumeration of all $4! = 24$ permutations for $N = 4$ (Table 1 and strategy comparisons $\pi_1, \pi_2, \pi_3$), and rank-`1`/rank-`≤ 2` transition kernels.
- **Section 3 (`PermutationModel.lean`, `EquilibriumTheory.lean`, `FiniteExamples.lean`)**: Player 2's pre- and post-threshold inference (`∃ i₀ < i`), Proposition 1 (strict increase and $\frac{m}{m+1}$ lower bound for `historyBelief`), Proposition 2 (`oslaThreshold` strictly decreasing), Lemma 1 (optimality of the OSLA stopping rule after $n^\ast$), pre-threshold preemption cutoffs `p2PreThreshold`, worked Example 1 ($N = 50$, Tables 2–3, history-dependent response at $n = 24$), and Table 4 equilibrium values across $N \in \{3, \dots, 10, 20\}$ with non-monotonicity in $N$.
- **Section 4 & Appendix A (`ValueMonotonicity.lean`, `NearOptimal.lean`)**: Theorem 1 (monotonicity of $v(n, p)$ in $p$ and $v(n, -1) < v(n, 0)$ for $n^\ast \le n < N$), Appendix A survival and artificial-decision analysis, candidate-count thresholds $K(n)$, $n_m$, and $m_0$, Lemma 2 (`nearOptValue_le_p2Value_historyBelief`) and actual-payoff sandwich bounds, exact coincidence with equilibrium on small horizons $N \in \{3, \dots, 10, 20\}$, and Example 2 ($N = 50$, proving `< 0.001%` relative loss).
- **Section 5 (`Asymptotics.lean`, `MemoryBounds.lean`, `AsymptoticLimit.lean`, `AsymptoticBounds.lean`, `AsymptoticNumerics.lean`)**: asymptotic arrival densities and one-step rewards $z(t), y(t)$, asymptotic Bayesian updating `asympBayesUpdate` (with discrete-to-continuous scaling convergence), asymptotic thresholds `asympThreshold` ($t_m \downarrow e^{-1}$), revealed-rank upper bound (`upperU1`, `upperU2`, `upperUNeg1`, `upperT0`), finite-memory lower-bound hierarchy `memTruncValue` (`v^k`) with integral recurrences and Example 3 ($k = 1$), monotonicity across memory capacities (`memTruncValue_lt_succ_of_lt`, `memTruncT0_succ_sub_le`), general bracketing `memTruncValue_le_upperU` and `memTruncPreValue_lt_upperUNeg1_zero` for all $k : \mathbb{N}$, unlimited-memory limit $v^\infty$ (`asympInfValue`, `asympInfPostPre`, `asympInfT0`, `asympInfT0_le_upperUNeg1_zero`, the Section 5.2 unlimited-memory integral recurrences, and `asympInfPreValue asympInfT0 = asympInfT0`), analytic 1D interval-calculus proofs of the Section 5.2 Poisson truncation error bounds (`memTruncValue_sub_le_poissonTail`, `memTruncErrorBound_bound3`, `memTruncErrorBound_bound5`), and certified enclosures for $t_1, t_2, t_3, t_4$, `memTruncErrorBound 0`–`3`, `memTruncPreValue 0 0`, $t_0^1$, $t_0^u$, and `asympInfT0`.
- **Notes on continuous-time scope**: The Section 5.2 Poisson truncation error bounds (`memTruncErrorBound_bound3`, `memTruncErrorBound_bound5`) are proved analytically directly from the recursive integral characterization `memTruncValue` via `poissonTailFun` rather than by constructing a separate continuous-time Poisson point process probability space on $[e^{-1}, 1]$ (with `poissonParam` and `poissonTailBound` giving the exact Poisson tail upper bound). For Tables 5–6, certified numerical enclosures are proved for `t_1`–`t_4`, `memTruncErrorBound 0`–`3`, `memTruncPreValue 0 0`, `memTruncPreValue 1 0` (`ex3T0`), `upperT0`, and `asympInfT0`; higher rows ($m \ge 5$) of Table 5 and Mathematica-evaluated 6-decimal approximations of $v^k(0, -1)$ at $k \in \{2, 3\}$ are represented symbolically by `asympThreshold m` and `memTruncPreValue k 0` (and proved strictly inside `(ex3T0, upperT0)` and within `memTruncErrorBound k` of `asympInfT0`).

## Module Map

| Module | Source sections / labels | Highlights |
| :--- | :--- | :--- |
| [SecretaryBasics.lean](Papers/arxiv_2409_04153/SecretaryBasics.lean) | §2 (`opt`, `tm1`, `tm2`, `tm4`, `tm5`, `tab1`, `tm7`, `yn`, `tm9`) | Ranks on `Equiv.Perm (Fin N)`, `p1Value`, $N = 4$ enumeration, DP definitions |
| [PermutationModel.lean](Papers/arxiv_2409_04153/PermutationModel.lean) | §1–§3 (`sec1`, `sec2`, `sec3`) | General-$N$ uniform rank laws, `p1Threshold` optimality, Player 2 inference |
| [EquilibriumTheory.lean](Papers/arxiv_2409_04153/EquilibriumTheory.lean) | §3 (`prop1`, `prop2`, `lemma1`, `opt1p2`–`opt7p2`) | Bayesian updating, OSLA optimality, `p2PreThreshold` |
| [FiniteExamples.lean](Papers/arxiv_2409_04153/FiniteExamples.lean) | §3 (`ex1`, `q`, `p`, `exam1`–`exam7`, `tab2c`) | Rational DP mirror, $N = 50$ equilibrium, Table 4 & non-monotonicity |
| [ValueMonotonicity.lean](Papers/arxiv_2409_04153/ValueMonotonicity.lean) | §4 & Appendix A (`thma`, `secA1`, `ap1`, `ap2`, `a3`) | Monotonicity of `p2Value`, `p2PreValue < p2Value · 0`, Appendix A analysis |
| [NearOptimal.lean](Papers/arxiv_2409_04153/NearOptimal.lean) | §4 (`app1`, `thresh1`, `app2`, `lemma2`, `ex2`, `exam21`–`bounda`) | Candidate-count strategy, Lemma 2 sandwich, Example 2 ($N = 50$), small-$N$ equality |
| [Asymptotics.lean](Papers/arxiv_2409_04153/Asymptotics.lean) | §2, §5 (`tm3`, `tm6`, `yt`, `tm8`, `asymp3`–`asymp6`, `upper1`–`upper5`, `ex3`) | Continuous-time densities, $t_m \downarrow e^{-1}$, `upperU2`, `upperUNeg1`, Example 3 |
| [MemoryBounds.lean](Papers/arxiv_2409_04153/MemoryBounds.lean) | §5 (`asymp3`, `upper4`–`upper6`, `lower4`–`lower8`, `bound1`–`bound5`, `tabbound`) | Scaling limit, `memTruncValue`, monotonicity on $(0, t_{k+1})$, $t_1, t_2, t_0^1, t_0^u, E_3$ enclosures |
| [AsymptoticLimit.lean](Papers/arxiv_2409_04153/AsymptoticLimit.lean) | §5.1–§5.2 (`upper`, `lower`, `lower1`–`lower3`) | General $v^k \le u$ bracketing for all $k$, unlimited-memory limit $v^\infty$ (`asympInf*`) |
| [AsymptoticBounds.lean](Papers/arxiv_2409_04153/AsymptoticBounds.lean) | §5.2 (`bound3`, `bound5`) | Analytic Poisson tail bounds proving the Section 5.2 truncation error bounds |
| [AsymptoticNumerics.lean](Papers/arxiv_2409_04153/AsymptoticNumerics.lean) | §5.2 (`tab3`, `tabbound`) | Certified enclosures for $t_3, t_4$, `memTruncErrorBound 0`–`2`, `v^0(0, -1)`, and `asympInfT0` |

## Formalization Notes

During the Lean 4 formalization of `sec_inc.tex` (`arXiv:2409.04153v1`), eleven mathematical, algebraic, and numerical discrepancies (plus two minor typographical slips) were identified and documented below together with compiling counterexamples on canonical carriers and verified repairs.

### 1. Section 3 (`sec_inc.tex`, line 541): Observed vs. True Relative Rank after Player 1 Selects

- **Printed text**: For $n > \mu_0$, when Player 2's observed object is worse than the object selected by Player 1, the text writes $S_n = R_{n+1} + 1$.
- **Discrepancy**: Removing Player 1's strictly better object from Player 2's view reduces the count of strictly superior preceding objects by `1`, so $S_n = R_{n+1} - 1$ (equivalently $R_{n+1} = S_n + 1$, consistent with the paper's deduction $S_n = 1 \implies R_{n+1} \in \{1, 2\}$ at lines 412, 497, and 545).
- **Counterexample & repair ([PermutationModel.lean](Papers/arxiv_2409_04153/PermutationModel.lean))**:
  - Disproof on `Equiv.Perm (Fin 4)` with absolute ranks `(3, 1, 2, 4)` at $i = 3$, $i_0 = 1$: `p2ObsRelRank_ne_relRank_add_one_four`.
  - Repaired general-$N$ identity: `p2ObsRelRank_of_p1Choice_lt` and `relRank_of_p1Choice_lt`.

### 2. Example 1 (`sec_inc.tex`, line 851): Last Coefficient of $v(21, 2/3)$

- **Printed formula**: $v(21, 2/3) = \frac{2v(22, 3/4)}{33} + \frac{21}{75} \sum_{k=23}^{50} \frac{1}{k-1} + \frac{7}{5} \sum_{k=23}^{50} \frac{1}{(k-1)(k-2)}$.
- **Discrepancy**: From Equation (24) at $(N, n, p) = (50, 21, 2/3)$, the coefficient on the second sum is $\frac{(1 - 2/3) \cdot 21 \cdot 20}{50} = \frac{14}{5}$, not $\frac{7}{5}$ (which omits a factor of `2`).
- **Counterexample & repair ([FiniteExamples.lean](Papers/arxiv_2409_04153/FiniteExamples.lean))**:
  - Disproof of the literal printed formula: `ex1_exam2_literal_ne`.
  - Repaired identity: `p2Value_50_21_two_thirds`.

### 3. Example 1 (`sec_inc.tex`, lines 900 & 914): Six-Decimal Approximations for $v(18, -1)$ and $v(0, -1)$

- **Printed approximations**: $v(18, -1) \approx 0.145870$ (line 900) and $v(0, -1) \approx 0.203157$ (line 914).
- **Discrepancy**: Exact rational evaluation via the DP recursion yields $v(18, -1) \approx 0.14587124$ and $v(0, -1) \approx 0.20315643$, differing by roughly $1.2 \times 10^{-6}$ and $6 \times 10^{-7}$ respectively.
- **Certified values ([FiniteExamples.lean](Papers/arxiv_2409_04153/FiniteExamples.lean))**:
  - `p2PreValue_50_18_eq_rat` and `p2PreValue_50_18_bounds` (`0.145871 < p2PreValue 50 18 < 0.145872`).
  - `p2PreValue_50_zero_eq_rat` and `p2PreValue_50_zero_bounds` (`0.203156 < p2PreValue 50 0 < 0.203157`).

### 4. Example 2 (`sec_inc.tex`, line 1082): Last Coefficient of $v^a(21, 2)$

- **Printed formula**: $v^a(21, 2) = \frac{2v^a(22, 3)}{33} + \frac{21}{75} \sum_{k=23}^{50} \frac{1}{k-1} + \frac{7}{5} \sum_{k=23}^{50} \frac{1}{(k-1)(k-2)}$.
- **Discrepancy**: As in Note 2 (Example 1), applying the Section 4 recursion for $v^a(n, m)$ at $(N, n, m) = (50, 21, 2)$ yields coefficient $\frac{21 \cdot 20}{(2 + 1) \cdot 50} = \frac{14}{5}$ rather than $\frac{7}{5}$.
- **Counterexample & repair ([NearOptimal.lean](Papers/arxiv_2409_04153/NearOptimal.lean))**:
  - Disproof of the literal printed formula: `ex2_exam23_literal_ne`.
  - Repaired identity: `nearOptValue_50_21_two`.

### 5. Example 2 (`sec_inc.tex`, line 1108): Denominator in $v^a(n, 0)$ for $n \ge 28$

- **Printed formula**: $v^a(n, 0) = \frac{n(n-1)}{100} \sum_{k=n+1}^{50} \frac{1}{(k-1)(k-2)}$.
- **Discrepancy**: By the Section 4 formula for $w^a(n, m)$ at $m = 0$ and $N = 50$, $(m + 1)N = 50$, so the denominator is `50`, not `100` (matching Example 1 at line 884 and the subsequent $v^a(n, 0)$ formula at line 1116).
- **Counterexample & repair ([NearOptimal.lean](Papers/arxiv_2409_04153/NearOptimal.lean))**:
  - Disproof of the literal printed formula for $28 \le n < 50$: `ex2_exam26_literal_ne`.
  - Repaired identity: `nearOptValue_50_zero_ge`.

### 6. Section 5.1 (`sec_inc.tex`, line 1239): Intermediate Equality for $u(t, 2)$

- **Printed chain**: $u(t, 2) = w(t, 0) = \frac{z(t) + y(t)}{2} = \frac{-t\ln t + t(1 - t)}{2}$ for $t \ge t_1$.
- **Discrepancy**: By the Section 5 definition of $w(t, p)$ (line 1196), $w(t, 0) = y(t) = t(1 - t)$, whereas $\frac{z(t) + y(t)}{2} = w(t, 1/2)$. For $t \in [t_1, 1)$, $w(t, 0) \ne \frac{z(t) + y(t)}{2}$; subsequent derivations in Section 5.1 use $u(t, 2) = w(t, 0) = t(1 - t)$ on $[t_1, 1]$.
- **Counterexample & repair ([Asymptotics.lean](Papers/arxiv_2409_04153/Asymptotics.lean))**:
  - Disproof for $t \in [t_1, 1)$ and at $t = t_1$: `asympW_zero_ne_avg`, `asympW_zero_ne_avg_at_t1`.
  - Repaired relation: `upperU2_eq_asympW_zero`.

### 7. Section 5.1 (`sec_inc.tex`, line 1268): Missing Factor $t$ in Second Integral

- **Printed formula**: $u(t, -1) = \int_t^{e^{-1}} \frac{t\,ds}{s} + \int_{e^{-1}}^1 \frac{u(s, 2)\,ds}{s^2}$.
- **Discrepancy**: Conditional on Player 1 not selecting an object on $(t, e^{-1})$, survival probability is $\frac{t}{e^{-1}}$ and the continuation value at $e^{-1}$ is $u(e^{-1}, -1) = e^{-1} \int_{e^{-1}}^1 \frac{u(s, 2)}{s^2}\,ds$; thus the second term requires a leading factor $t$, without which the expression differs from $c_3 t - t \ln t$ by $(c_3 + 1)(1 - t) > 0$.
- **Counterexample & repair ([MemoryBounds.lean](Papers/arxiv_2409_04153/MemoryBounds.lean))**:
  - Disproof of the literal printed formula on $[t_0^u, e^{-1}]$: `upper6_literal_ne_upperC3_sub_log`.
  - Repaired identity: `upperUNeg1_eq_pre_threshold_integral`.

### 8. Section 5.2 (`sec_inc.tex`, line 1354): Domain of Strict Inequality $v^k(t, m) < v^{k+1}(t, m)$

- **Printed claim**: $v^k(t, m) < v^{k+1}(t, m) < v^\infty(t, m) < v(t, p_{m,t,H})$ for all $t \in [0, 1]$ and $m \le k$.
- **Discrepancy**: For $t \ge t_{k+1}$, both strategies accept the next candidate unconditionally and yield $w^a(t, m)$, so $v^k(t, m) = v^{k+1}(t, m) = v^\infty(t, m)$. Strict inequality holds on $(0, t_{k+1})$.
- **Counterexample & repair ([MemoryBounds.lean](Papers/arxiv_2409_04153/MemoryBounds.lean), [AsymptoticLimit.lean](Papers/arxiv_2409_04153/AsymptoticLimit.lean))**:
  - Coincidence & disproof of strict `<` for $t \ge t_{k+1}$: `memTruncValue_eq_succ_of_ge`, `not_memTruncValue_lt_succ_of_ge`, `memTruncValue_eq_asympInfValue_of_ge`.
  - Sharp strict inequality on $(0, t_{k+1})$: `memTruncValue_lt_succ_of_lt` and `memTruncValue_lt_asympInfValue_of_lt` (with `memTruncValue_le_succ` on $(0, \infty)$).

### 9. Section 5.2, Table 6 (`sec_inc.tex`, line 1564): Upper Bound Entry for $k = 3$

- **Printed table value**: For $k = 3$, the printed upper bound on $v^\infty(0, -1) - v^3(0, -1)$ is $1.714 \times 10^{-6}$.
- **Discrepancy**: Evaluating the Section 5.2 Poisson truncation error bound at $k = 3$ ($t_4 \approx 0.424776$, $\lambda_3 = \frac{2(1 - t_4)}{4} \approx 0.287612$) gives $E_3 \approx 1.17435 \times 10^{-6}$ (rounding to $1.174 \times 10^{-6}$, with digits `17` vs `71` transposed in the table).
- **Certified enclosure ([MemoryBounds.lean](Papers/arxiv_2409_04153/MemoryBounds.lean))**:
  - `memTruncErrorBound_three_bounds`: proves `(1174 : ℝ) / 10 ^ 9 < memTruncErrorBound 3 ∧ memTruncErrorBound 3 < (1175 : ℝ) / 10 ^ 9`.

### 10. Appendix A (`sec_inc.tex`, lines 1899 & 1904): Terminal-Boundary Strict Inequality at $n = N - 1$

- **Printed proof step**: The proof of Theorem 1 writes $v(n, p) > v(n, r)$ for all $n^\ast \le n < N$ and $p > r \ge 0$, asserting strictness from the $j = 0$ formula $\frac{n(p - r)}{N} \sum_{k=n+1}^N \frac{(k - 2) - (n - 1)}{(k - 1)(k - 2)} \ge 0$.
- **Discrepancy**: When $n = N - 1$ ($N \ge 3$), the sum reduces to a single term $k = N$ whose numerator is $(N - 2) - (N - 2) = 0$; hence $v(N - 1, p) = \frac{1}{N}$ is constant in $p$. Strict monotonicity $v(n, r) < v(n, p)$ holds for $n + 1 < N$, and non-strict monotonicity holds for all $n^\ast \le n \le N$.
- **Counterexample & repair ([ValueMonotonicity.lean](Papers/arxiv_2409_04153/ValueMonotonicity.lean))**:
  - Constancy at $n = N - 1$: `p2Value_pred_self_eq`.
  - Sharp monotonicity theorems: `p2Value_mono_p` and `p2Value_strictMono_p`.

### 11. Appendix A (`sec_inc.tex`, lines 1975–1977 & 1997–2013): Artificial Decision Lower Bound

- **Printed proof step**: For $p > r$, the modified process introduces artificial decision points at moment $k$ with unconditional probability $t(r; n, k) - t(p; n, k)$, leading to the Appendix A artificial-decision inequality comparing $v(n, p)$ strictly above the split continuation formula evaluated at $\tilde{q}[p; n, k]$ and $\tilde{s}[p; n, k_0]$.
- **Discrepancy**: Under an unconditional artificial decision rate $t(r; n, k) - t(p; n, k)$, the inferred rank-1 probabilities and survival weights no longer represent a feasible lower bound on $v(n, p)$: for $N = 15, n = 6, r = 0, p = 1/4$ (where $n^\ast = 6$ and $k_0 = 9$), the literal right-hand side of that inequality strictly exceeds `p2Value 15 6 (1/4)`.
- **Counterexample ([ValueMonotonicity.lean](Papers/arxiv_2409_04153/ValueMonotonicity.lean))**:
  - `appendixA_a3_literal_counterexample` (`p1Threshold 15 = 6 ∧ nextAcceptCutoff 15 6 0 = 9 ∧ p2Value 15 6 (1/4) < ...`), while Theorem 1 itself (`p2Value_mono_p`, `p2Value_strictMono_p`) is proved directly by dynamic programming induction without artificial decision points.

### Minor Typographical Notes (Non-Semantic)

- Section 4 (`sec_inc.tex`, line 1013): prints $(j-1)(j-2)$ for $(k-1)(k-2)$ in the second sum of the recursion for $v^a(n, m)$.
- Section 5.1 (`sec_inc.tex`, line 1271): prints $2_1^3$ for $2t_1^3$ in the formula for $c_3$.

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2409_04153
```
