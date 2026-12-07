# Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single Correct Output (`arXiv:2402.11830v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Dror Baron, Hrushikesh Pramod Patil, and Huiyang Zhou, *Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single Correct Output* (`arXiv:2402.11830v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers all mathematical definitions, theorem statements, derivations, shot-complexity bounds, and all five numbered examples from Sections II, III, and IV of `arXiv:2402.11830v1`:

- **Section II (Problem formulation and estimation)**: Mode, maximum likelihood (ML), and maximum a posteriori (MAP) estimators on $\mathcal{X}_n = \{0,1\}^n$ with $S$ i.i.d. shots; Bayes' rule posterior identity; equivalence of MAP and ML under a uniform prior; Example 1.
- **Section III.A & Section IV.A (Qubit-wise majority vote and Theorem 1)**: Product-channel likelihood factorization across coordinates; single-qubit symmetric bit-flip likelihood ratio; **Theorem 1** (`qmv_isMLEstimator`) proving that qubit-wise majority vote (QMV) produces an ML estimator whenever $0 \le p < 1/2$; exact ML characterization for $0 < p < 1/2$ and uniqueness for odd $S$; uniform-prior MAP corollary; failure/reversal for $p > 1/2$; Examples 2, 3, and 4.
- **Section III.B & Section IV.B (Shot complexity bounds)**: Exact binomial-tail formula for $\Pr(\text{QMV } 1 \mid 0, S, p)$ at even $S = 2m$; consecutive-term ratio decrease and geometric-series bound; Stirling expansion of $\binom{S}{S/2}$ with $O(1/S^2)$ relative remainder and non-asymptotic strict upper bound; parametrization $p = 1/2 - \epsilon$, exponential/polynomial bound for $S \ge c_2/\epsilon^2$, specialization $c_2 = \frac{1}{2}\ln n$, and union bound over all $n$ qubits yielding overall error $< \frac{1/2 + \epsilon}{\sqrt{\pi \ln n}} = O((\ln n)^{-1/2})$; exponential shot lower bound $S \ge \delta (1 - p)^{-n}$ for directly observing $x_0$ (comparison with M3). One tie-breaking discrepancy for even $S$ between Type-I and Type-II single-qubit error probabilities is documented with a counterexample and adjusted formulation in `## Formalization Notes`.
- **Section III.C (Asymmetric noise)**: Single-qubit and $n$-qubit asymmetric bit-flip channels ($p_{01}, p_{10}$); likelihood ratio and log-likelihood ratio weighted vote; global ML optimality of the weighted vote; reduction to unweighted QMV when $p_{01} = p_{10} = p \in (0, 1/2)$; Example 5.
- **Section III.E (Two antipodal outputs)**: Uniform antipodal pair distribution, marginal probability $1/2$ per qubit, adjacent-pair parity invariance, unique reconstruction of the antipodal pair from the $n - 1$ overlapping two-qubit windows, effective per-window parity flip probability $2p(1-p) < 1/2$, exact per-window ML optimality under the induced marginal parity channel (`slidingWindowParityVote_window_isMLEstimator`), and composite-likelihood ML optimality under the independent-window product channel (`slidingWindowParityVote_isMLEstimator`; note that overlapping adjacent windows share a qubit and are correlated under `symQubitChannel (n + 1) p`).

Empirical quantum hardware benchmarks on `ibm_sherbrooke` (Section V, Tables I–VI) and the heuristic Adaptive Measurement Subsetting (AMS) shot-allocation protocol (Section III.D, Fig. 1) contain no mathematical theorems and are outside the formal proof scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2402.11830.lean`](Papers/arxiv_2402_11830/) | Top-level umbrella module exporting all four components. |
| [`Papers/arxiv-2402.11830/Defs.lean`](Papers/arxiv_2402_11830/Defs.lean) | Mode, ML, and MAP estimators; Bayes' rule and uniform-prior coincidence; symmetric and asymmetric qubit channels on canonical `InformationTheory.DiscreteChannel` / `InformationTheory.binarySymmetricChannel` / `InformationTheory.binaryAsymmetricChannel` / `PMF.pi`; QMV and asymmetric weighted vote. |
| [`Papers/arxiv-2402.11830/MainTheorem.lean`](Papers/arxiv_2402_11830/MainTheorem.lean) | Proof of Theorem 1 (`qmv_isMLEstimator`), ML characterization and odd-`S` uniqueness, uniform-prior MAP corollary, `p > 1/2` reversal, asymmetric weighted-vote ML optimality (`asymWeightedVote_isMLEstimator`), and two-antipodal sliding-window parity QMV (per-window `slidingWindowParityVote_window_isMLEstimator` and independent-window composite-likelihood `slidingWindowParityVote_isMLEstimator`). |
| [`Papers/arxiv-2402.11830/ShotBounds.lean`](Papers/arxiv_2402_11830/ShotBounds.lean) | Exact binomial-tail formulas, Type-I vs. Type-II even-`S` counterexample and adjusted formulation, geometric-series bound (`qmvSingleBitErrorProb_lt_central_mul`), Stirling expansion (`centralBinom_stirling_asymptotic`) and non-asymptotic bound (`centralBinom_lt_stirling`), logarithmic shot-complexity and union bound (`qmvErrorProb_lt_inv_sqrt_log`), and M3 exponential lower bound (`shots_lower_bound_of_observe_prob`). |
| [`Papers/arxiv-2402.11830/Examples.lean`](Papers/arxiv_2402_11830/Examples.lean) | Formalizations of Examples 1–5 (`example1_prior_overrides_ml`, `example2_exact_error_prob`, `example3_expected_ones_eq_half_shots`, `example4_hard_prior_forces_zero`, `example5_qmv_suboptimal`). |

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled text of Dror Baron, Hrushikesh Pramod Patil, and Huiyang Zhou, *Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single Correct Output* (`arXiv:2402.11830v1`, `conference_101719.tex`), together with formalized counterexamples and adjusted formulations.

### 1. Equality of Type-I and Type-II Single-Qubit QMV Error Probabilities for Even Shot Count $S$

- **Location**: `conference_101719.tex`, Section III.B (lines 473–477) and Section IV.B (lines 853–857), read together with the deterministic tie-breaking rule in Section III.A (lines 382–383) and the even-$S$ assumption in Section III.B (line 482) and Section IV.B (lines 684–690).
- **Compiled claim**: Under the symmetric bit-flip model $\Pr(y = 1 \mid z = 0) = \Pr(y = 0 \mid z = 1) = p$ with even shot count $S$ and the QMV rule "If $N_{0i} > N_{1i}$ then we declare the outcome to be $0$, else we declare it to be $1$", Sections III.B and IV.B state that $\Pr(\text{QMV } 0 \mid 1, S, p)$ equals $\Pr(\text{QMV } 1 \mid 0, S, p)$.
- **Note**: For even $S = 2m$, a tie $N_0 = N_1 = m$ occurs with positive probability $\binom{2m}{m} (p(1-p))^m$ whenever $0 < p < 1$. Because QMV breaks ties deterministically in favor of $1$, a tie counts as a Type-I error (ground truth $0$, QMV outputs $1$), whereas it counts as a correct decision when the ground truth is $1$:
  $$\Pr(\text{QMV } 1 \mid 0, 2m, p) = \sum_{a=0}^{m} \binom{2m}{a} (1-p)^a p^{2m-a},$$
  $$\Pr(\text{QMV } 0 \mid 1, 2m, p) = \sum_{b=0}^{m-1} \binom{2m}{b} (1-p)^b p^{2m-b} = \Pr(\text{QMV } 1 \mid 0, 2m, p) - \binom{2m}{m} \bigl(p(1-p)\bigr)^m.$$
- **Counterexample**: At $S = 2$ ($m = 1$) and $p = 1/4$ (satisfying all standing assumptions $S$ even and $0 < p < 1/2$),
  $$\Pr(\text{QMV } 1 \mid 0, 2, 1/4) = \frac{7}{16} \neq \frac{1}{16} = \Pr(\text{QMV } 0 \mid 1, 2, 1/4).$$
  Formalized in [`ShotBounds.lean`](Papers/arxiv_2402_11830/ShotBounds.lean) as `erratum_type2_ne_type1_counterexample`.
- **Formalization**: For even $S = 2m$, the exact identity `qmvSingleBitErrorProb_true_eq_sub_even` yields the strict inequality $\Pr(\text{QMV } 0 \mid 1, 2m, p) < \Pr(\text{QMV } 1 \mid 0, 2m, p)$ (`qmvSingleBitErrorProb_true_lt_false_even`) for all $0 < p < 1$, so every upper bound derived in Section IV.B for $\Pr(\text{QMV } 1 \mid 0, 2m, p)$ remains a valid upper bound for $\Pr(\text{QMV } 0 \mid 1, 2m, p)$ and for the $n$-qubit union bound (`qmvErrorProb_lt_inv_sqrt_log`). For odd $S = 2m + 1$ (where ties cannot occur), the two error probabilities are strictly equal (`qmvSingleBitErrorProb_true_eq_false_odd`).

## Source & Attribution

- **Title**: *Maximum Likelihood Quantum Error Mitigation for Algorithms with a Single Correct Output*
- **Author(s)**: Dror Baron, Hrushikesh Pramod Patil, Huiyang Zhou
- **Copyright**: Copyright © 2024 Dror Baron, Hrushikesh Pramod Patil, Huiyang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11830 (`arXiv:2402.11830v1`); DOI: https://doi.org/10.1109/QCE60285.2024.00024; 2024 IEEE International Conference on Quantum Computing and Engineering (QCE)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
