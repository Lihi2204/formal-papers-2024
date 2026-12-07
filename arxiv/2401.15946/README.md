# Approaching Maximum Likelihood Decoding Performance via Reshuffling ORBGRAND

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all mathematical definitions, equations, theorems, lemmas, corollaries, and propositions from Li Wan and Wenyi Zhang, *Approaching Maximum Likelihood Decoding Performance via Reshuffling ORBGRAND* (`arXiv:2401.15946v3`).

## Formalization Notes

The notes below record mathematical and index-ordering discrepancies identified in the compiled LaTeX source (`Approaching_Maximum_Likelihood_Decoding_Performance_via_Reshuffling_ORBGRAND.tex`, `arXiv:2401.15946v3`), together with compiling counterexamples on the genuine BPSK-AWGN channel model and the corresponding repaired formalizations in `Papers.arxiv_2401_15946`.

### 1. Index Swap in the `i > j` Branch of Pairwise Excess Matrix $\mathcal{R}$ (Section III-C, Equation (8) `\label{eq:m_ij}`, lines 448–455)

- **Compiled claim**: Equation (8) (`\label{eq:m_ij}`, lines 448–453) defines the $(j, i)$-th entry of the $2^n \times 2^n$ matrix $\mathcal{R}$ as
  $$\mathcal{R}_{j, i} = \begin{cases} \mathbf{E}_{\underline{Y}}[(S_j - S_i) \cdot \mathbf{1}(S_j > S_i)], & i < j, \\ 0, & i = j, \\ \mathbf{E}_{\underline{Y}}[(S_i - S_j) \cdot \mathbf{1}(S_i > S_j)], & i > j. \end{cases}$$
  Immediately afterward (line 455 and Figure 1 `\label{fig:Gray}`), the text states that before reshuffling one can have $\mathcal{R}_{j, i} > \mathcal{R}_{i, j}$ for $i < j$, and that reshuffling interchanges $\mathcal{R}_{j, i}$ with $\mathcal{R}_{i, j}$ so that normalized lower-triangular values $\mathcal{R}_{j, i} / (\mathcal{R}_{j, i} + \mathcal{R}_{i, j})$ are at most $0.5$.
- **Why the literal formula fails**: Evaluating the third branch of `\label{eq:m_ij}` at row $i$ and column $j$ for $i < j$ (where the column index $j$ exceeds the row index $i$) gives $\mathcal{R}_{i, j} = \mathbf{E}_{\underline{Y}}[(S_j - S_i) \cdot \mathbf{1}(S_j > S_i)] = \mathcal{R}_{j, i}$. Thus the literal formula makes $\mathcal{R}$ symmetric ($\mathcal{R}_{j, i} = \mathcal{R}_{i, j}$ for all $i, j$), so $\mathcal{R}_{j, i} > \mathcal{R}_{i, j}$ never holds and every nonzero normalized ratio equals $0.5$.
- **Counterexample**: `Papers.arxiv_2401_15946.literalExcessMatrix` formalizes the literal formula and `Papers.arxiv_2401_15946.literalExcessMatrix_symmetric` proves $\mathcal{R}^{\mathrm{lit}}_{j, i} = \mathcal{R}^{\mathrm{lit}}_{i, j}$ unconditionally. On a 2-bit BPSK-AWGN channel ($n = 2$, $\sigma = 1$, uniform codeword prior), `Papers.arxiv_2401_15946.literalExcessMatrix_symmetric_counterexample` constructs a measurable ORB-type policy with $\mathbf{E}_{\underline{Y}}[S_2] < \mathbf{E}_{\underline{Y}}[S_3]$ ($i = 2 < 3 = j$) for which $\mathcal{R}^{\mathrm{lit}}_{3, 2} = \mathcal{R}^{\mathrm{lit}}_{2, 3}$, whereas the repaired matrix satisfies $\mathcal{R}_{2, 3} < \mathcal{R}_{3, 2}$.
- **Formalization**: `Papers.arxiv_2401_15946.excessMatrix` defines $\mathcal{R}_{j, i} = \mathbf{E}_{\underline{Y}}[(S_j - S_i) \cdot \mathbf{1}(S_i < S_j)]$ for all $j \neq i$ (and $0$ on the diagonal), recovering $\Delta Q = \sum_{i < j} \mathcal{R}_{j, i}$ (`excessQueries_eq_sum_lowerTriangular`), $\mathcal{R}_{j, i} - \mathcal{R}_{i, j} = \mathbf{E}_{\underline{Y}}[S_j] - \mathbf{E}_{\underline{Y}}[S_i]$ (`excessMatrix_sub_transpose`), $\mathcal{R}_{j, i} \le \mathcal{R}_{i, j}$ after reshuffling (`excessMatrix_rsOrbgrand_lower_le_upper`), and $\mathcal{R}_{j, i} / (\mathcal{R}_{j, i} + \mathcal{R}_{i, j}) \le 1/2$ (`excessMatrix_normalized_le_half`).

### 2. Permutation vs. Inverse Permutation in Reliability-Metric Ordering (Section II-B, Equation (2), lines 168–172)

- **Compiled claim**: Having specified on line 166 that step $t$ queries $\theta(\underline{y}) \oplus \underline{e}(\pi(t))$, Equation (2) (lines 169–172) states that $\sum_{e_i(t) = 1} \gamma_i(\underline{y}) \le \sum_{e_i(t') = 1} \gamma_i(\underline{y})$ implies $\pi(t) \le \pi(t')$.
- **Why the literal formula fails**: Because $\underline{e}(\pi(t))$ is queried at step $t$, pattern $\underline{e}(k)$ is queried at step $\pi^{-1}(k)$, not $\pi(k)$. When $\pi$ is not an involution, sorting $\pi(t)$ rather than $\pi^{-1}(t)$ in ascending reliability order fails to sort the queried patterns $\underline{e}(\pi(t))$ by ascending weight, giving a counterexample to Proposition 1 for $n \ge 2$.
- **Counterexample**: `Papers.arxiv_2401_15946.literalEq2_not_antitone_counterexample` exhibits a pattern enumeration $e : \mathrm{Fin}\,4 \simeq \mathbb{F}_2^2$, channel output $y = [1, 2]$ ($\sigma = 1$, uniform codeword prior), and 3-cycle policy $\pi_{\mathrm{lit}}$ satisfying $\sum_{e_i(t_1)=1} |\ell_i(y)| \le \sum_{e_i(t_2)=1} |\ell_i(y)| \implies \pi_{\mathrm{lit}}(t_1) \le \pi_{\mathrm{lit}}(t_2)$ for all $t_1, t_2$, for which $s_0(y) < s_1(y)$ so $t \mapsto s_t(y)$ is not monotonically non-increasing.
- **Formalization**: `Papers.arxiv_2401_15946.IsReliabilityOrdered` requires $t_1 \le t_2 \implies \sum_{e_i(\pi(t_1))=1} \gamma_i(\underline{y}) \le \sum_{e_i(\pi(t_2))=1} \gamma_i(\underline{y})$, under which Proposition 1 (`antitone_posteriorQueryProb_iff_isSGRANDOrdered`) holds unconditionally.

### 3. Left vs. Right Composition in Reshuffled Querying (Section III-C `\label{3.2}`, line 363)

- **Compiled claim**: Line 363 writes the concatenated reshuffled policy as $\pi = \tilde{\pi} \circ \pi_{\mathrm{base}}$, where $\tilde{\pi}$ sorts $\{\mathbf{E}_{\underline{Y}}[S_t]\}_{t=1}^{2^n}$ in descending order.
- **Why the literal composition order fails**: Because query step $t$ evaluates $\underline{e}(\pi(\underline{y})(t))$, placing the $\tilde{\pi}(t)$-th base query into query slot $t$ corresponds to right-composition $\pi(\underline{y})(t) = \pi_{\mathrm{base}}(\underline{y})(\tilde{\pi}(t))$, whereas left-composition $(\tilde{\pi} \circ \pi_{\mathrm{base}}(\underline{y}))(t) = \tilde{\pi}(\pi_{\mathrm{base}}(\underline{y})(t))$ permutes pattern-table indices rather than query slots and does not preserve the descending expectation order when $\pi_{\mathrm{base}}(\underline{y})$ does not commute with $\tilde{\pi}$.
- **Counterexample**: `Papers.arxiv_2401_15946.leftComposition_not_antitone_counterexample` exhibits an ORB-type base policy on $n = 2$, $\sigma = 1$ (uniform codeword prior) with $\tilde{\pi} = (2\;3)$ for which right-composition `rsOrbgrandPolicy` yields monotonically non-increasing $\mathbf{E}_{\underline{Y}}[S_t]$, whereas left-composition `fun y ↦ τ * π y` violates `Antitone (expectedPosterior ...)`.
- **Formalization**: `Papers.arxiv_2401_15946.rsOrbgrandPolicy` and `Papers.arxiv_2401_15946.rsOrbgrandTruncPolicy` define slot-level right-composition `fun y ↦ π_base y * reshufflePerm ...`.

## Source & Attribution

- **Title**: *Approaching Maximum Likelihood Decoding Performance via Reshuffling ORBGRAND*
- **Author(s)**: Li Wan, Wenyi Zhang
- **Copyright**: Copyright © 2024 Li Wan, Wenyi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15946 (`arXiv:2401.15946v3`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

All mathematical claims and proofs in Sections II and III of `arXiv:2401.15946v3` are formalized inside `namespace Papers.arxiv_2401_15946` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s (see `## Formalization Notes` for three index-ordering typos in the compiled preprint together with compiling counterexamples and amended statements):

- **Channel & Posterior Model (Section II.A)**: Binary block codes on `Fin n → ZMod 2` (with bridge from `TauCeti.LinearCode`), BPSK modulation, AWGN channel densities (`ProbabilityTheory.gaussianPDFReal`), log-likelihood ratios, hard decisions, single-bit posterior flip probabilities, and Bayes disintegration over the joint measure.
- **GRAND Policies & Idealized Search Setup (Section II.B `\label{2.2}`, Section III.A `\label{Question setting}`)**: Full and truncated GRAND decoders (`grandDecode`, `grandDecodeTrunc`), measurable ordering policies, reliability-ordered policies, unique stopping step `searchQueryStep`, and 1-based query count `searchQueries`.
- **Search Analysis, Monotonicity & SGRAND Optimality (Section III.B)**: Expected query count identity **Theorem 1**, i.i.d. uniform product decomposition **Lemma 1**, **Corollary 1** showing that minimizing expected queries over fixed outer permutations (or all measurable policies) forces `t ↦ 𝔼_Y[S_t]` to be monotonically non-increasing, and **Proposition 1** characterizing SGRAND policies as those rendering `t ↦ S_t(y)` monotonically non-increasing for every channel output `y`.
- **Reshuffled ORBGRAND & Excess Queries (Section III.C)**: ORB-type policies, offline reshuffling (`rsOrbgrandPolicy`) and truncated prefix reshuffling (`rsOrbgrandTruncPolicy`), preservation of the ORB-type property and reduction of expected queries, **Proposition 2** expressing the excess expected queries relative to SGRAND as `ΔQ = 𝔼_Y[∑_{i < j : S_i < S_j} (S_j - S_i)]`, the pairwise excess matrix `ℛ` with `ℛ_{j, i} ≤ ℛ_{i, j}` and normalized entry `≤ 1 / 2` after reshuffling, compiling counterexamples for the three formalization notes, and strict-improvement non-vacuity witnesses on a 2-bit BPSK-AWGN channel.

Section IV of `arXiv:2401.15946v3` presents empirical Monte Carlo simulation plots (BLER and average query counts) without mathematical theorem statements.

## Module Map

| File | Summary & Key Declarations | Source Correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv_2401_15946.lean` | Umbrella module re-exporting all submodules. | Full paper (`arXiv:2401.15946v3`) |
| `Papers/arxiv_2401_15946/ChannelModel.lean` | `BlockCode`, `LinearCode.toBlockCode`, `bpsk`, `awgnDensity`, `llr`, `llr_eq`, `hardDecision`, `bitPosterior`, `bitPosterior_ne_hardDecision`, `jointMeasure`, `outputMeasure`, `vecPosterior`, `integral_jointMeasure_eq_integral_posterior`. | Section II.A, `\label{eq:p_error}` |
| `Papers/arxiv_2401_15946/SearchProblem.lean` | `PatternTable`, `OrderingPolicy`, `IsMeasurablePolicy`, `grandDecode`, `grandDecodeTrunc`, `searchQueryStep`, `searchQueries`, `posteriorQueryProb`, `expectedPosterior`, `expectedQueries`, `expectedQueries_eq_sum`, `posteriorQueryProb_uniform_eq_prod`. | Section II.B, Section III.A, **Theorem 1**, **Lemma 1** |
| `Papers/arxiv_2401_15946/MonotonicityAndSGRAND.lean` | `antitone_of_min_weighted_sum`, `sum_mul_sortDesc_le`, `expectedPosterior_antitone_of_isMinReshuffling`, `expectedPosterior_antitone_of_isMinGlobal`, `sgrandReliability`, `IsSGRANDOrdered`, `sgrandPolicy`, `antitone_posteriorQueryProb_iff_isSGRANDOrdered`, `posteriorQueryProb_sgrand_eq_sortDesc`, `literalEq2_not_antitone_counterexample`. | Section III.B, **Corollary 1**, **Proposition 1** |
| `Papers/arxiv_2401_15946/ReshuffledQuerying.lean` | `llrRankVec`, `IsORBType`, `orbgrandPolicy`, `reshufflePerm`, `rsOrbgrandPolicy`, `rsOrbgrandTruncPolicy`, `expectedQueries_rsOrbgrand_le`, `expectedQueries_rsOrbgrandTrunc_le`, `excessQueries_eq_expected_weighted_sub`, `sum_mul_sub_sortDesc_eq_sum_lt`, `excessQueries_eq_expected_inversionSum`, `excessQueries_nonneg`, `excessMatrix`, `excessMatrix_comp_perm`, `excessQueries_eq_sum_lowerTriangular`, `excessMatrix_lower_le_upper_iff`, `excessMatrix_normalized_le_half`. | Section III.C, **Proposition 2**, `\label{eq:m_ij}` |
| `Papers/arxiv_2401_15946/WitnessesAndErrata.lean` | `nonvacuous_n2_bpsk_awgn_witness`, `strict_reshuffling_witness_n2_bpsk_awgn`, `literalExcessMatrix`, `literalExcessMatrix_symmetric`, `literalExcessMatrix_symmetric_counterexample`, `leftComposition_not_antitone_counterexample`. | Section III.C, and `## Formalization Notes` counterexamples |
