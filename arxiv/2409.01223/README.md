# Exact Error Exponents of Concatenated Codes for DNA Storage (`arXiv:2409.01223`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exact Error Exponents of Concatenated Codes for DNA Storage*
- **Author(s)**: Yan Hao Ling, Jonathan Scarlett
- **Copyright**: Copyright © 2025 Yan Hao Ling, Jonathan Scarlett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01223 (`arXiv:2409.01223v2`); DOI: https://doi.org/10.1109/tit.2025.3581559; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes in Lean 4 all definitions, lemmas, propositions, theorems, corollaries, and proofs compiled from `main.tex` (with `\input{isit_part}` and `\input{appendix}`, `arXiv:2409.01223`, excluding the empirical numerical plot comparing Poisson and multinomial exponents). All declarations across both the paper modules (`namespace Papers.arxiv_2409_01223`) and the supporting `PaperLib.Probability.Combinatorics.BallsAndBins` modules are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Three non-asymptotic boundary discrepancies in the source preprint (Theorem 14, Theorem 23, and Theorem 25) have explicit compiling counterexamples and verified repairs documented under `## Formalization Notes` below.

## Module Map

- [Papers/arxiv_2409_01223.lean](Papers/arxiv_2409_01223/): top-level umbrella importing all 12 paper modules below.
- [Models.lean](Papers/arxiv_2409_01223/Models.lean): inner codes, outer multiset/multiset-free/index-based codebooks, multinomial sampling and channel output laws, deterministic decoder reduction, and the noiseless, erasure, random replacement, and adversarial sequencing channels.
- [CodebookSeparation.lean](Papers/arxiv_2409_01223/CodebookSeparation.lean): pairwise intersection counts `codewordInterCard`, separation parameters `K_1`, `K_2`, `K_3`, and greedy disjoint collision-pair extraction.
- [CodebookBounds.lean](Papers/arxiv_2409_01223/CodebookBounds.lean): index-based collision-free codebook existence (Lemma 7), Gilbert–Varshamov `K_1` upper bound (Theorem 13), pigeonhole `K_2` lower bound with boundary counterexamples and repairs (Theorem 14), Plotkin/Cauchy–Schwarz `K_3` lower bound (Theorem 17), and asymptotic `K_1` and `K_2` scaling.
- [MultisetIntersection.lean](Papers/arxiv_2409_01223/MultisetIntersection.lean): repeated-molecule outer codebooks with small pairwise intersections in the `J ≤ exp(M ^ (2 - α))` regime (Theorem 20).
- [GenieConverse.lean](Papers/arxiv_2409_01223/GenieConverse.lean): balls-and-bins outage exponent (Theorem 5, Lemma 27, Appendix A), Poisson-vs-multinomial comparison, and the constant-rate genie converse, backed by reusable carriers in `PaperLib.Probability.Combinatorics.BallsAndBins.{Defs,Concentration,Asymptotics,Poisson}`.
- [ConstantRate.lean](Papers/arxiv_2409_01223/ConstantRate.lean): maximum support-overlap decoder, sufficient decoding condition (Lemma 6), constant-rate achievability, Theorem 4, and positive-exponent rate threshold.
- [SuperLinear.lean](Papers/arxiv_2409_01223/SuperLinear.lean): multiplicity-counting decoder, undersampled-molecules lemma (Lemma 9), KL Chernoff tails, and super-linear coverage error exponent `log (1 / R_0)` (Theorem 8, Section III).
- [LowRateNoiseless.lean](Papers/arxiv_2409_01223/LowRateNoiseless.lean): low-rate noiseless bounds and exponents across large-`J` (Theorem 12, Theorem 15, Corollary 16), small-`J` without multisets (Corollary 18), and small-`J` with multisets (Theorem 19, Section IV).
- [LowRateNoisy.lean](Papers/arxiv_2409_01223/LowRateNoisy.lean): noisy-regime asymptotic squeeze machinery and Section V.A erasure model non-asymptotic bounds (Theorem 21) and exponent (Corollary 22).
- [LowRateAdversarial.lean](Papers/arxiv_2409_01223/LowRateAdversarial.lean): Section V.B adversarial model achievability, cyclic split converse, odd-`N` counterexamples and `(N + 1) / 2` repairs (Theorem 23), and asymptotic exponent (Corollary 24).
- [LowRateRandom.lean](Papers/arxiv_2409_01223/LowRateRandom.lean): Section V.C random replacement model coupled sampling-error-output law, achievability, `N = 0` counterexample and general/restricted bounds (Theorem 25), and exponent (Corollary 26).
- [ModelComparison.lean](Papers/arxiv_2409_01223/ModelComparison.lean): Section V.D non-asymptotic channel ordering chains across all four sequencing models and the joint scaling regime where all four models share the exact exponent `1`, together with concrete non-vacuity scaling witnesses.

## Formalization Notes

Three non-asymptotic boundary discrepancies observed in Yan Hao Ling and Jonathan Scarlett, *"Exact Error Exponents of Concatenated Codes for DNA Storage"* (`arXiv:2409.01223`, `main.tex`) are documented below together with explicit compiling counterexamples and sharp verified repairs in `namespace Papers.arxiv_2409_01223`.

### 1. Boundary Equality Case in the Pigeonhole Lower Bound on `K_2` (Theorem 14)

- **Compiled location**: Theorem 14 (`main.tex:277-293`).
- **Source statement**: For any `J ≤ 2 * M ^ (α * M)`, the separation parameter `K_2` satisfies
  `⌊(1 / α) * (log (J / 2) / log M)⌋ ≤ K_2` (written with `Q = M ^ α`).
- **Discrepancy**: In the proof (`main.tex:292`), there are at most `Q ^ K = M ^ (α * K)` subsets of
  size `K` inside `{1, …, M ^ α}` (more precisely `(Q).choose K ≤ Q ^ K`), and the pigeonhole step
  concludes two of the `J / 2` subsets must collide. Requiring a strict collision among `J / 2`
  subsets from at most `Q ^ K` bins needs **strictly fewer** than `J / 2` bins (`Q ^ K < J / 2`),
  whereas defining `K = ⌊log (J / 2) / (α * log M)⌋` only yields `M ^ (α * K) ≤ J / 2`. Whenever
  `J / 2 = M ^ (α * K)` with `K = 1` (and more generally when `M ^ (α * K) = J / 2`), `J / 2`
  distinct subsets of size `K` can exist without any collision.
- **Counterexamples**:
  - Concrete instance ([CodebookBounds.lean](Papers/arxiv_2409_01223/CodebookBounds.lean):
    `Papers.arxiv_2409_01223.counterexample_separationK2_bound`):
    `(M, α, Q, J) = (2, 2, 4, 8)` gives `J = 8 ≤ 2 * 2 ^ (2 * 2) = 32` and
    `⌊(1 / 2) * (log (8 / 2) / log 2)⌋₊ = 1`, while taking the `J / 2 = 4` pairwise disjoint
    multisets `replicate 2 0, …, replicate 2 3` shows `separationK2 4 2 8 = 0 < 1`.
  - Infinite family ([CodebookBounds.lean](Papers/arxiv_2409_01223/CodebookBounds.lean):
    `Papers.arxiv_2409_01223.counterexample_separationK2_family`): for every `M ≥ 2`,
    `Q = M ^ 2`, `J = 2 * M ^ 2`, and `α = 2`, the bound gives
    `⌊(1 / 2) * (log (M ^ 2) / log M)⌋₊ = 1`, whereas `separationK2 (M ^ 2) M (2 * M ^ 2) = 0`.
- **Verified repairs**:
  - `Papers.arxiv_2409_01223.floor_sub_one_le_separationK2` ([CodebookBounds.lean](Papers/arxiv_2409_01223/CodebookBounds.lean)):
    for `2 ≤ M`, `1 ≤ Q`, `1 < α`, `(Q : ℝ) ≤ (M : ℝ) ^ α`, `4 ≤ J`, and
    `(J : ℝ) ≤ 2 * (M : ℝ) ^ (α * M)`, shifting the floor down by `1`
    (`⌊log ((J : ℝ) / 2) / (α * log M)⌋₊ - 1 ≤ separationK2 Q M J`) holds unconditionally.
  - `Papers.arxiv_2409_01223.floor_log_pred_le_separationK2` ([CodebookBounds.lean](Papers/arxiv_2409_01223/CodebookBounds.lean)):
    for `2 ≤ M`, `1 ≤ Q`, `1 < α`, `(Q : ℝ) ≤ (M : ℝ) ^ α`, `6 ≤ J`, and
    `(J : ℝ) ≤ 2 * (M : ℝ) ^ (α * M)`, replacing `J / 2` by `J / 2 - 1` gives
    `⌊log ((J / 2 - 1 : ℕ) : ℝ) / (α * log M)⌋₊ ≤ separationK2 Q M J`.
  - Neither adjustment changes the asymptotic `Ω(log J / log M)` scaling used in Theorem 15
    and Section V.

### 2. Parity Hypothesis in the Adversarial Converse (Theorem 23)

- **Compiled location**: Theorem 23 (`main.tex:717-724, 758-766`).
- **Source statement**: `(1 / 2) * (p * (1 - p) / 2) ^ (N / 2) ≤ P_e^*(M)` for general read counts
  `N`.
- **Discrepancy**: The converse proof (`main.tex:758-766`) splits the `N` reads into two blocks of
  size `N / 2` and pairs the event `ξ_j` on the first `N / 2` reads / `ξ_0` on the remaining `N / 2`
  reads with the reversed event under message `j`. This split requires `N` to be **even** (`Even N`).
  When `N = 2 * k + 1` is odd, any integer split `a + b = N` has `max a b ≥ k + 1 = (N + 1) / 2`, so
  the indistinguishable-pair lower bound scales as `p ^ ((N + 1) / 2)` rather than `p ^ (N / 2)`.
- **Counterexamples**:
  - Concrete instance ([LowRateAdversarial.lean](Papers/arxiv_2409_01223/LowRateAdversarial.lean):
    `Papers.arxiv_2409_01223.counterexample_adversarial_odd_N`): for
    `(Q, M, J, N) = (8, 2, 4, 1)` and `p = 1 / 100`, taking four pairwise disjoint codewords
    (`{0, 1}, {2, 3}, {4, 5}, {6, 7}`) with `maxMultiplicityOverlapDecoder` achieves adversarial
    error probability at most `p = 1 / 100`, which is strictly smaller than
    `(1 / 2) * (p * (1 - p) / 2) ^ (1 / 2) ≈ 0.0352`.
  - Infinite odd-`N` family ([LowRateAdversarial.lean](Papers/arxiv_2409_01223/LowRateAdversarial.lean):
    `Papers.arxiv_2409_01223.counterexample_adversarial_odd_N_family`):
    for every `k : ℕ`, with `N = 2 * k + 1`, the same `8`-molecule, `4`-codeword codebook at small
    `p > 0` satisfies
    `optAdversarialErrProb 8 2 4 (2 * k + 1) hM p < (1 / 2) * (p * (1 - p) / 2) ^ ((2 * k + 1 : ℝ) / 2)`.
- **Verified repairs**:
  - `Papers.arxiv_2409_01223.half_mul_even_le_optAdversarialErrProb` and
    `Papers.arxiv_2409_01223.adversarial_nonAsymp_bounds_even`
    ([LowRateAdversarial.lean](Papers/arxiv_2409_01223/LowRateAdversarial.lean)): establish the paper's exact `(N / 2)`
    lower bound when `Even N`.
  - `Papers.arxiv_2409_01223.adversarial_converse_general` and
    `Papers.arxiv_2409_01223.adversarial_nonAsymp_bounds`
    ([LowRateAdversarial.lean](Papers/arxiv_2409_01223/LowRateAdversarial.lean)):
    replace `N / 2` by `⌈N / 2⌉ = (N + 1) / 2` for every `N : ℕ`, which matches the even-`N` bound
    whenever `N` is even and repairs every odd `N`. Corollary 24 is unaffected as
    `(N + 1) / (2 * N) → 1 / 2`.

### 3. Zero-Read Boundary and Standing Scaling Hypothesis in Theorem 25

- **Compiled location**: Theorem 25 (`main.tex:802-813`).
- **Source statement**: Under the random sequencing error model,
  `P_e^*(M) ≤ N ^ 3 * 2 ^ (M + 3 * N) * max (K_1 / M, p, M ^ (1 - α)) ^ (N - log J / ((α - 1) * log M))`.
- **Discrepancy**: The non-asymptotic inequality omits the standing hypotheses `1 ≤ N` and
  `M ^ α ≤ Q` (where `Q` is the inner codebook size). At `N = 0` reads (`M ≥ 2`, `J ≥ 2`), the
  prefactor `N ^ 3` vanishes (`0 ^ 3 = 0`) so the right-hand side equals `0`, whereas with zero
  reads no decoder can distinguish the `J` messages and the optimal error probability equals
  `1 - 1 / J ≥ 1 / 2 > 0`. The factor `N ^ 3` entered in the proof via a rough count of the integer
  triples `(n_1, n_2, n_{3,j})`, and that polynomial prefactor can be dropped altogether because the
  sum over `n_1` and `n_2` is absorbed directly by the binomial sum `∑ n, N.choose n = 2 ^ N` (see
  `main.tex:843-886`, where `N_1, N_2` already range over `{0, …, N}` with `n_{3,j} ≥ N - n_1 - n_2`
  determined by `(n_1, n_2)`).
- **Counterexamples**:
  - Zero-read identity ([LowRateRandom.lean](Papers/arxiv_2409_01223/LowRateRandom.lean):
    `Papers.arxiv_2409_01223.optRandomErrProb_zero_reads`,
    `Papers.arxiv_2409_01223.optRandomErrProbNoMultiset_zero_reads`): for `M ≤ Q`, `0 < M`, `0 < J`,
    `N = 0`, both optimal random-model error probabilities equal `1 - 1 / J`.
  - Concrete witness ([LowRateRandom.lean](Papers/arxiv_2409_01223/LowRateRandom.lean):
    `Papers.arxiv_2409_01223.counterexample_random_N_zero`): on
    `(Q, M, J, N) = (4, 2, 2, 0)` with `α = 2` (for any `p : unitInterval`), the paper's upper
    bound evaluates to `0`, whereas `optRandomErrProb = optRandomErrProbNoMultiset = 1 / 2 > 0`.
- **Verified repairs**:
  - `Papers.arxiv_2409_01223.optRandomErrProbNoMultiset_le_random_bound_general`
    ([LowRateRandom.lean](Papers/arxiv_2409_01223/LowRateRandom.lean)): omits the `N ^ 3`
    prefactor (giving `2 ^ (M + 3 * N) * max (...) ^ (...)`) under explicit `1 < α`, `2 ≤ M`,
    `(M : ℝ) ^ α ≤ Q`, `1 ≤ J`, holding unconditionally for **all** `N : ℕ` (including `N = 0`).
  - `Papers.arxiv_2409_01223.optRandomErrProbNoMultiset_le_random_bound`
    ([LowRateRandom.lean](Papers/arxiv_2409_01223/LowRateRandom.lean)): restores the exact
    `N ^ 3 * 2 ^ (M + 3 * N) * ...` right-hand side under `1 ≤ N` (together with `1 < α`, `2 ≤ M`,
    `(M : ℝ) ^ α ≤ Q`, `1 ≤ J`). Corollary 26 is unaffected since `N → ∞`.
