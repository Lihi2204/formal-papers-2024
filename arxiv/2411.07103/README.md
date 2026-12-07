# Total Positivity and Bernoulli Stopping Problems (`arXiv:2411.07103`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2411.07103`)

This document records statement discrepancies and typographical issues identified in the LaTeX
source (`myopic_20251225.tex`, `arXiv:2411.07103`), together with
the compiling counterexamples and sharp repaired statements formalized in
`Papers/arxiv_2411_07103/`.

### 1. Non-Stochastic Monotonicity Preservation in Theorem 2.7 (part (i))

- **Source location**: Section 2, Theorem 2.7 (part (i)) (`myopic_20251225.tex:142-145`).
- **Discrepancy**: Theorem 2.7 assumes only row-summability ($\sum_{j \in \mathbb{N}} K(n, j) < \infty$)
  and $K \in \mathrm{SR}_r$, and asserts in part (i) that *"if $r = 2$ and $u$ is monotone, then
  $v = Ku$ is monotone."* Without constant row sums (e.g. row-stochasticity), even a strictly
  positive rank-$1$ totally positive row-summable kernel fails to preserve monotonicity of constant
  sequences.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2411_07103.counterexample_thm_vd_monotone`
    (`Papers/arxiv_2411_07103/Unimodality.lean`) constructs the strictly positive row-summable
    rank-$1$ kernel $K(n, j) = c_n 2^{-j}$ with $c_2 = 1$ and $c_n = 2$ ($n \ne 2$), verifies that
    every finite submatrix of $K$ is $\mathrm{SR}_r$ ($\varepsilon \equiv 1$) and $\mathrm{TP}_r$
    for all $r \in \mathbb{N}$, and shows that for the bounded constant (monotone and antitone)
    sequence $u \equiv 1$, $(Ku)_1 = 2 > 1 = (Ku)_2 < 2 = (Ku)_3$, which is neither monotone nor
    antitone.
  - `Papers.arxiv_2411_07103.thm_vd_monotone` and `thm_vd_antitone` prove monotonicity and
    antitonicity preservation for row-stochastic $\mathrm{TP}_2$ kernels.

### 2. Zero-Branch Inequality and Absorbing Diagonal Entry in the Embedded Transition Kernel (Section 2.1)

- **Source location**: Section 2.1, definition of $P(i, j)$ (`myopic_20251225.tex:221-228`).
- **Discrepancy**: The piecewise formula defining the one-step transition kernel $P(i, j)$ writes
  $P(i, j) = 0$ for $i \le j$ in the first branch while also writing
  $P(i, j) = p_j \prod_{k=i+1}^{j-1} q_k$ for $i < j < \infty$ in the second branch, and assigns
  $P(\infty, \infty) = 0$ rather than $P(\infty, \infty) = 1$ at the absorbing state $\infty$.
  Row-stochasticity ($\sum_{j \in S} P(i, j) = 1$, lines 229–234) and the factorization
  $O = D_1 P D_2^{-1}$ (lines 249–255) require $P(i, j) = 0$ for $j \le i < \infty$,
  $P(\infty, j) = 0$ for $j < \infty$, and $P(\infty, \infty) = 1$.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2411_07103.literalEmbeddedTransition` and
    `Papers.arxiv_2411_07103.exists_literal_le_formula_not_stochastic`
    (`Papers/arxiv_2411_07103/EmbeddedMarkovChain.lean`) verify that the literal $i \le j$
    zero-branch gives $P(\infty, \infty) = 0$ (violating row-stochasticity at $\infty$) and
    $P(0, 1) = 0 \ne p_1$ for $p_k = 1/2$.
  - `Papers.arxiv_2411_07103.embeddedTransition` implements the corrected kernel and proves
    `embeddedTransition_stochastic` and `embeddedTransition_isTotallyNonneg`.

### 3. Non-Equivalence of Ratio and Difference Conditions in Theorem 3.3

- **Source location**: Section 3.2, Theorem 3.3 (`myopic_20251225.tex:312-325`).
- **Discrepancy**: Line 313 states that a sufficient condition for the myopic strategy to be optimal
  is that "the ratio $g/f$ (or equivalently, the difference $g-f$) is nonincreasing." In fact,
  neither condition implies the other across general positive stopping rewards, although each
  independently suffices for monotonicity of the problem under Section 1's standing terminal
  convention $f_\infty = 0$ (`myopic_20251225.tex:42`).
- **Lean counterexample & repair**:
  - `Papers.arxiv_2411_07103.counterexample_ferguson_ratio_not_iff_diff`
    (`Papers/arxiv_2411_07103/BernoulliStopping.lean`) exhibits the strictly positive summable
    profile $p_k = 4^{-k} \in (0, 1)$ ($k \ge 1$) and $f = (3, 2, 1, 1, \dots)$, for which
    $g_k / f_k$ is nonincreasing on $k \ge 1$ while $g_2 - f_2 < -1 \le g_3 - f_3$.
  - `Papers.arxiv_2411_07103.thm_ferguson`, `thm_ferguson_extended` (allowing $f_k = 0$ via the
    extended `WithTop ℝ` ratio convention when $p_k < 1$, matching `:316`), and `cor_ferguson`
    establish infinite-horizon monotonicity and myopic optimality under all three existence regimes
    `(i)`, `(ii)`, and `(iii)` of Theorem 3.1 (`thm_existence`).

### 4. Pre-Mode Plateaus in Theorem 3.11

- **Source location**: Section 3.4, Theorem 3.11 (`myopic_20251225.tex:417-434`).
- **Discrepancy**: The theorem states that unimodality of the continuation payoff sequence
  $g = (g_0, g_1, \dots)$ implies monotonicity of the Bernoulli stopping problem. Because
  $g_{k-1} - g_k = p_k (f_k - g_k)$ (the continuation-payoff recursion in the proof of Theorem 3.11,
  line 427), a flat plateau $g_{k-1} = g_k$ strictly before the mode $k_-$ ($g_{k-1} = g_k < g_{k_-}$)
  forces $f_k = g_k$, triggering premature myopic stopping before the mode while $f_{k+1} < g_{k+1}$
  holds at a subsequent ascent step.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2411_07103.counterexample_thm_unimodal_myopic`
    (`Papers/arxiv_2411_07103/UnimodalStopping.lean`) constructs an infinite-horizon Bernoulli
    stopping problem with strictly positive summable probabilities $p_k = 1/2$ ($1 \le k \le 4$),
    $p_k = 2^{-k}$ ($k \ge 5$), and $f = (1, 0, 3, 2, 0, \dots)$, where
    $g = (1, 1, 2, 1, 0, \dots)$ is unimodal from $0$ (`IsUnimodalSeqFromZero g`), yet
    $g_1 = 1 \le f_1$ is followed by $g_2 = 2 > 0 = f_2$ (`¬ IsMonotoneBernoulliProblem f g`), and
    the myopic rule achieves expected payoff $3/2 < 2$.
  - `Papers.arxiv_2411_07103.thm_unimodal_myopic` and `thm_unimodal_myopic_optimal` establish
    monotonicity and infinite-horizon optimality under strict pre-mode ascent of $g$
    (`IsStrictAscentUnimodalFromZero g`), and `thm_unimodality_stopping_reward` proves unimodality
    and optimality unconditionally when $g = P f$ arises from a quasi-unimodal stopping reward
    sequence $f$.

### 5. Threshold Index Offset ($k_- + 1$ vs. $k_-$) in Corollary 3.12

- **Source location**: Section 3.4, Corollary 3.12 (`myopic_20251225.tex:439-450`).
- **Discrepancy**: If $k_- \ge 0$ is the earliest mode of $g = (g_0, g_1, \dots)$ with strict ascent
  $g_0 < \dots < g_{k_-}$, then $g_{j-1} - g_j = p_j(f_j - g_j) \ge 0$ holds first at
  $j = k_- + 1$ rather than $j = k_-$ (at $j = k_- \ge 1$, $g_{k_- - 1} < g_{k_-}$ gives
  $f_{k_-} < g_{k_-}$). Thus the optimal stopping threshold is $k_* = k_- + 1$ and the optimal
  expected payoff is $g_{k_* - 1} = g_{k_-}$ (the mode value of $g$).
- **Lean counterexample & repair**:
  - `Papers.arxiv_2411_07103.counterexample_cor_threshold`
    (`Papers/arxiv_2411_07103/UnimodalStopping.lean`) exhibits the strictly positive summable
    profile $p_1 = p_2 = 1/2$, $p_3 = 1/3$, $p_k = 2^{-k}$ ($k \ge 4$), and
    $f = (1/3, 2/3, 1, 0, \dots)$, for which $g = (5/12, 1/2, 1/3, 0, \dots)$ has unique mode at
    $k_- = 1$ ($g_1 = 1/2$), while $f_1 = 1/3 < 1/2 = g_1$ so the optimal threshold is
    $k_* = 2 = k_- + 1$ (expected payoff $1/2$) rather than $k_- = 1$ (expected payoff $5/12$).
  - `Papers.arxiv_2411_07103.cor_threshold` and `cor_threshold_optimal` formalize the sharp
    threshold characterization.

### 6. Non-Contiguous Index Sets in Lemma 4.2 and Remark 4.5

- **Source location**: Section 4, Lemma 4.2 (`myopic_20251225.tex:565-576`) and Remark 4.5 (`:633-635`).
- **Discrepancy**: Lemma 4.2 asserts that for any finite collection $I = \{m_1, \dots, m_N\}$ of
  positive integers, $v(k; I) = \sum_{j \in I} s_j(k)$ is unimodal in $k \ge 1$, applying
  Lemma 3.16 to $a_k = s_0(k) = \prod_{j \ge k} (1 - p_j)$.
  However, $s_0(k)$ is nondecreasing rather than nonincreasing in $k$, and for non-contiguous $I$
  the sum $v(k; I)$ can have multiple strict peaks and the corresponding Bernoulli stopping problem
  (Remark 4.5, `:633-635`) need not be monotone.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2411_07103.counterexample_lem_new`
    (`Papers/arxiv_2411_07103/LastSuccessUnimodality.lean`) sets $I = \{1, 3\}$ and the strictly
    positive summable profile $p_k = 9/10$ for $1 \le k \le 5$, $p_k = 10^{-k}$ for $k \ge 6$,
    yielding $v(4; I) < 2/10 < 7/10 < v(3; I)$ and $v(4; I) < 2/10 < 8/10 < v(5; I)$, which
    refutes both unimodality of $v(\cdot; I)$ (`¬ IsUnimodalSeq`) and monotonicity of the
    associated stopping problem (`¬ IsMonotoneBernoulliProblem`).
  - `Papers.arxiv_2411_07103.lem_new_contiguous_repair` proves unimodality whenever
    $I = \{\ell, \ell + 1, \dots, m\}$ is a contiguous interval of positive integers under
    $0 \le p_j < 1$ and $\sum p_j < \infty$.

### 7. Off-by-One Threshold Index in Headline Theorem 4.3

- **Source location**: Section 4.1, Theorem 4.3 (`myopic_20251225.tex:580-586`).
- **Discrepancy**: Theorem 4.3 defines $k^* := \min \{j : e_m(j) \le e_{m-1}(j)\}$ and claims that
  the threshold rule $\tau_{k^*} = \inf \{k \ge k^* : X_k = 1\}$ is optimal for stopping on the
  $m$-th last success with optimal probability $s_m(k^*)$. Because stopping on $X_k = 1$ succeeds
  iff the remaining trials $\{k + 1, k + 2, \dots\}$ contain $m - 1$ successes, the immediate
  reward is $f_k = s_{m-1}(k + 1)$ and the continuation payoff is $g_k = s_m(k + 1)$ (`:588-599`),
  so $g_k \le f_k$ is $e_m(k + 1) \le e_{m-1}(k + 1)$ rather than $e_m(k) \le e_{m-1}(k)$. Hence
  the sharp optimal threshold is $k^* = \max(1, j^* - 1)$ where
  $j^* = \min \{j \ge 1 : e_m(j) \le e_{m-1}(j)\}$, achieving optimal probability $s_m(k^*)$.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2411_07103.counterexample_thm_unimodality_lastm_infinite`
    (`Papers/arxiv_2411_07103/LastSuccess.lean`) constructs an infinite-horizon Bernoulli sequence
    with strictly positive probabilities $p_k = 2^{-k} \in (0, 1)$ ($k \ge 1$),
    $\sum_{k \ge 1} p_k < \infty$, and $m = 1$, for which the printed threshold is
    $k_{\mathrm{lit}}^* = 2$ ($e_1(1) \ge 4/3 > 1$ and $e_1(2) \le 5/6 < 1$), yet the admissible
    threshold rule $\tau_1$ achieves
    $\mathbb{P}[\sum_{j \ge \tau_1} X_j = 1] = s_1(1) > s_1(2) =
    \mathbb{P}[\sum_{j \ge \tau_2} X_j = 1]$, refuting both optimality of $\tau_{k_{\mathrm{lit}}^*}$
    and optimality of $s_m(k_{\mathrm{lit}}^*)$.
  - `Papers.arxiv_2411_07103.thm_unimodality_lastm_infinite` proves the sharp
    $\max(1, j^* - 1)$ theorem for all $p_j \in [0, 1)$ with $\sum p_j < \infty$.

### 8. Subscripts and Threshold Indexing in Headline Theorem 4.4 and Proposition 4.1

- **Source locations**: Section 4, Proposition 4.1 (`myopic_20251225.tex:558`) and Section 4.2,
  Theorem 4.4 (`:608-614, :628`).
- **Discrepancy**:
  1. Line 558 prints "For any $m < n \in \mathbb{N}$" in the infinite-horizon statement of
     Proposition 4.1 where $1 \le \ell \le m$ is intended.
  2. In Theorem 4.4, the threshold display (`:611`) prints
     $\ell^* := \min \{j : e_{m-1}(j) \le e_\ell(j)\}$ (and `:628` writes
     $e_{m-1}(j) \ge e_\ell(j)$) with claimed optimal value $u_m(\ell^*; \ell)$. Telescoping
     $u_{m-1}(j; \ell - 1) - u_m(j; \ell) = s_0(j)(e_{\ell - 1}(j) - e_m(j))$ requires comparing
     $e_m(j) \le e_{\ell - 1}(j)$ and shifting by $-1$ to $k^* = \max(1, j^* - 1)$, with optimal
     value $u_m(k^*; \ell)$. In particular, when $m = \ell + 1$, both printed inequalities
     collapse tautologically to $e_\ell(j) \le e_\ell(j)$ ($\ell^* = 1$) regardless of the trial
     probabilities.
- **Lean counterexample & repair**:
  - `Papers.arxiv_2411_07103.counterexample_thm_existence_any_l_to_m`
    (`Papers/arxiv_2411_07103/LastSuccess.lean`) sets $\ell = 1, m = 2$ and strictly positive
    infinite-horizon probabilities $p_1 = p_2 = p_3 = 2/3$, $p_k = 2^{-k}$ ($k \ge 4$), for which
    both printed thresholds equal $1$ while $e_2(2) \ge 4 > 1 = e_0(2)$ implies
    $u_2(1; 1) < u_2(2; 1) = \mathbb{P}[1 \le \sum_{j \ge \tau_2} X_j \le 2]$.
  - `Papers.arxiv_2411_07103.prop_unimodal_sm`
    (`Papers/arxiv_2411_07103/LastSuccessUnimodality.lean`) and
    `Papers.arxiv_2411_07103.thm_existence_any_l_to_m`
    (`Papers/arxiv_2411_07103/LastSuccess.lean`) formalize the sharp repaired statements under
    $0 \le p_j < 1$ and $\sum p_j < \infty$.

## Source & Attribution

- **Title**: *On a connection between total positivity and Bernoulli stopping problems*
- **Author(s)**: Zakaria Derbazi
- **Copyright**: Copyright © 2025 Zakaria Derbazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.07103 (`arXiv:2411.07103v3`, December 2025 revision `myopic_20251225.tex`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of Zakaria Derbazi,
*"On a connection between total positivity and Bernoulli stopping problems"* (`arXiv:2411.07103`),
building on reusable `PaperLib` modules including
`PaperLib/Analysis/SignRegularity/VariationDiminishing.lean` and
`PaperLib/Probability/OptimalStopping/SnellEnvelope.lean`. Every sound theorem, proposition,
lemma, and corollary in the paper is proved verbatim, while the eight literal statement
discrepancies documented above under `## Formalization Notes` (including the non-contiguous claim
in Lemma 4.2 / Remark 4.5) are paired with compiling counterexamples and sharp repaired theorems—all
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
zero custom axioms.

### Summary of Formalized Results

1. **Variation-diminishing kernels and preservation of quasi-unimodality (Section 2)**:
   - Sign-variation characterizations of unimodal and quasi-unimodal sequences (`lemma_sign_chg`,
     `lemma_unimodal_quasiUnimodal`, `lemma_sup`).
   - Karlin's variation-diminishing and sign-pattern preservation theorems for finite sign-regular
     matrices (`Matrix.IsSignRegularOfOrderWith.weakSignChanges_mulVec_le`) and infinite
     row-summable sign-regular kernels (`thm_vd`, `thm_vd_monotone`, `thm_vd_antitone`), together
     with the non-stochastic monotonicity counterexample (`counterexample_thm_vd_monotone`).
   - Preservation of quasi-unimodality under stochastic $\mathrm{TP}_3$ kernels (`thm_unimodality`,
     `thm_unimodality_finite`), illustrated by the $3 \times 3$ $\mathrm{TP}_2 \setminus \mathrm{TP}_3$
     counterexample (`exists_tpTwo_not_tpThree_not_unimodal`).
   - Total nonnegativity (`embeddedTransition_isTotallyNonneg`) and row-stochasticity
     (`embeddedTransition_stochastic`) of the Markov chain embedded in success epochs on
     $\mathbb{N} \cup \{0, \infty\}$ (`WithTop ℕ`), and quasi-unimodality preservation for its
     $n$-step transition kernel (`lemma_nth_transition_quasi`,
     `embeddedSeqApply_preserves_quasiUnimodal`).
2. **Optimality of the myopic strategy in Bernoulli stopping problems (Section 3)**:
   - Existence conditions (A1) and (A2) via summability and the first Borel–Cantelli lemma
     (`thm_existence`).
   - Finite-horizon optimality of the myopic strategy in general and Bernoulli monotone stopping
     problems via the Snell envelope (`thm_monotone_finite`, `thm_monotone_finite_bernoulli`).
   - Ferguson's nonincreasing ratio and difference sufficient conditions across all three
     existence regimes of Theorem 3.1 (`thm_ferguson`, `thm_ferguson_extended`, `cor_ferguson`),
     paired with a counterexample refuting the parenthetical equivalence between the two conditions
     (`counterexample_ferguson_ratio_not_iff_diff`).
   - Uniform integrability of future excess rewards (`lem_uniformT`, `lem_vanish`), convergence of
     finite-horizon optimal values $V_n^* \to V^*$ (`thm_convergence`), and infinite-horizon
     optimality of the myopic strategy (`thm_convergence_myopic`, `cor_monotone`).
   - Optimality and threshold characterization under unimodal continuation payoffs
     (`thm_unimodal_myopic`, `cor_threshold`) and quasi-unimodal stopping rewards
     (`thm_unimodality_stopping_reward`, `cor_quasi_unimodality_nstopping`,
     `lem_quasi_unimodality_sum_nstopping`).
3. **Applications to infinite-horizon last-success problems (Section 4)**:
   - Unimodality of $k \mapsto s_m(k)$ and $k \mapsto u_m(k; \ell)$ (`prop_unimodal_sm`), the
     counterexample and contiguous-interval repair for Lemma 4.2 (`counterexample_lem_new`,
     `lem_new_contiguous_repair`), and optimality of the sharp multiplicative-odds threshold rules
     for selecting the $m$-th last success (`thm_unimodality_lastm_infinite`) and any success
     between the $\ell$-th and $m$-th last (`thm_existence_any_l_to_m`) under $p_k \in [0, 1)$ and
     $\sum p_k < \infty$, paired with infinite-horizon counterexamples refuting the literal printed
     thresholds (`counterexample_thm_unimodality_lastm_infinite`,
     `counterexample_thm_existence_any_l_to_m`).

## Module Map

- [`Papers/arxiv_2411_07103.lean`](Papers/arxiv_2411_07103/): top-level module re-exporting all
  paper modules below.
- [`EmbeddedMarkovChain.lean`](Papers/arxiv_2411_07103/EmbeddedMarkovChain.lean): embedded success-epoch Markov kernel on
  `WithTop ℕ`, stochasticity, total nonnegativity of all orders, multistep powers, and the literal
  transition-formula counterexample.
- [`Unimodality.lean`](Papers/arxiv_2411_07103/Unimodality.lean): sequence sign variations, unimodal and quasi-unimodal
  characterizations, infinite variation-diminishing theorem, non-stochastic monotonicity
  counterexample (`counterexample_thm_vd_monotone`), stochastic $\mathrm{TP}_3$ preservation,
  $\mathrm{TP}_2 \setminus \mathrm{TP}_3$ witness, and $n$-step Markov kernel preservation.
- [`BernoulliStoppingSetup.lean`](Papers/arxiv_2411_07103/BernoulliStoppingSetup.lean): independent Bernoulli trials,
  natural filtration, reward process, continuation payoff recurrence, myopic stopping rule, and
  Existence Theorem (`thm_existence`).
- [`BernoulliStopping.lean`](Papers/arxiv_2411_07103/BernoulliStopping.lean): finite-horizon Snell-envelope optimality
  (`thm_monotone_finite`), Ferguson's sufficient conditions and parenthetical counterexample
  (`thm_ferguson`, `thm_ferguson_extended`, `cor_ferguson`,
  `counterexample_ferguson_ratio_not_iff_diff`), uniform integrability (`lem_uniformT`,
  `lem_vanish`), and infinite-horizon convergence (`thm_convergence`, `thm_convergence_myopic`,
  `cor_monotone`).
- [`UnimodalStopping.lean`](Papers/arxiv_2411_07103/UnimodalStopping.lean): threshold rules, unimodal continuation payoff
  optimality (`thm_unimodal_myopic`, `cor_threshold`), quasi-unimodal stopping reward optimality
  (`thm_unimodality_stopping_reward`, `cor_quasi_unimodality_nstopping`,
  `lem_quasi_unimodality_sum_nstopping`), and counterexamples.
- [`LastSuccessDefs.lean`](Papers/arxiv_2411_07103/LastSuccessDefs.lean): odds ratios, tail zero-success products,
  elementary symmetric sums, and exact/range last-success probabilities.
- [`LastSuccessUnimodality.lean`](Papers/arxiv_2411_07103/LastSuccessUnimodality.lean): Proposition 4.1 (`prop_unimodal_sm`)
  and the Lemma 4.2 counterexample and contiguous-interval repair.
- [`LastSuccessProb.lean`](Papers/arxiv_2411_07103/LastSuccessProb.lean): reduction of last-success probabilities to
  expected stopped Bernoulli rewards (`integral_bernoulliReward_eq_prob_lastSuccessRangeEvent`).
- [`LastSuccess.lean`](Papers/arxiv_2411_07103/LastSuccess.lean): sharp optimal multiplicative-odds threshold rules and
  counterexamples for the $m$-th last-success (`thm_unimodality_lastm_infinite`,
  `counterexample_thm_unimodality_lastm_infinite`) and $\ell$-th-to-$m$-th last-success
  (`thm_existence_any_l_to_m`, `counterexample_thm_existence_any_l_to_m`) problems, plus a
  geometric Bernoulli benchmark witness.
