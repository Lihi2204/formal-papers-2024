# Formalization of `arXiv:2404.02251v1`: Generating Gaussian Pseudorandom Noise with Binary Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Generating gaussian pseudorandom noise with binary sequences*
- **Authors**: Francisco-Javier Soto, Ana I. Gómez, Domingo Gómez-Pérez
- **Preprint**: `arXiv:2404.02251v1` ([https://arxiv.org/abs/2404.02251](https://arxiv.org/abs/2404.02251), categories `cs.IT`, `math.IT`)

## Scope

All definitions, repaired theorems, small-parameter counterexamples, and concrete finite-field
witnesses in this formalization are verified in Lean 4 (`v4.36.0`) under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem
axioms. In particular, the mixed multiplicative-additive polynomial Weil bound used in Theorem 3,
Part 1 is proved from first principles via zeta functions and $L$-functions of curves over finite
fields in `PaperLib/NumberTheory/ExponentialSum/`.

### Covered Paper Content

- **Section 2 (Gaussian Random Number Generation from Binary Sequences)**:
  - **Definition 1 (Eq. (1))**: combined correlation measure $\theta_k(s, N)$
    (`combinedCorrelation`) and $\max_{1 \le r \le k} \theta_r(s, N)$
    (`maxCombinedCorrelation`).
  - **Theorem 1 (Eq. (2))**: repaired moment bound under `1 ≤ M`, `1 ≤ T`, `T + M ≤ N`
    (`abs_moment_bound_of_binary`, `moment_bound_of_binary`) and explicit counterexample showing
    necessity of `T + M ≤ N` (`bounds_moments_counterexample`).
  - **Eq. (5)**: block-normalized Gaussian sequence $S(i) = M^{-1/2} \sum_{n=1}^M s(n + iM)$
    (`blockGaussianSeq`).
  - **Theorem 2 (Eq. (6))**: repaired product-moment bound under `1 ≤ M`, `1 ≤ T`, `1 ≤ k`,
    `StrictMono d`, and `∀ j, M * (T + d j + 1) ≤ N` (`blockGaussianSeq_product_moment_bound`),
    plus counterexample without the period link (`block_gaussian_moments_counterexample`).
- **Section 2.1 (Correlation properties of Gold codes)**:
  - $\mathbb{F}_{2^n} \to \mathbb{F}_2$ trace equivalence (`algebraMap_trace_zmod_two_eq_sum_Icc`),
    trace additive character (`goldTraceChar`), and **Definition 2 (Eq. (7))** Gold codes
    (`goldCode`).
  - **Theorem 3, Part 1 (`1 ≤ k ≤ 4`)**:
    $\theta_k(s, 2^n - 1) \le 9 n 2^{2r + 1 + n/2}$ for Mersenne primes $2^n - 1$ and
    $\gcd(r, n) = 1$ (`goldCode_combinedCorrelation_le_of_le_four`), using Gold polynomial
    non-degeneracy (`gold_coeffs_ne_zero_of_le_four`).
  - **Theorem 3, Part 2 (`k = 5`)**: periodic full peak for all $n \ge 4$
    (`goldCode_order5_full_peak`), non-periodic upper bound $\theta_5(s, N) \le N - 4 < N$
    (`combinedCorrelation_order5_lt`), counterexamples at Mersenne primes $n = 2$ and $n = 3$
    (`goldCode_order5_counterexample_dim2`, `goldCode_order5_counterexample_dim3`), and concrete
    $n = 5$ ($2^5 - 1 = 31$) witness (`goldCode_witness_mersenne_31`).
- **Section 3 (Computational Experiments)**:
  - **Definition 3**: maximum-length LFSR step (`lfsrStep`) and output stream (`lfsrOut`),
    proved to satisfy the characteristic linear recurrence (`lfsrOut_isSolution`) and to be a
    binary $m$-sequence (`IsBinaryMSequence`, `lfsrOut_isBinaryMSequence`), inheriting period
    $2^n - 1$, minimal period $2^n - 1$, shift-and-add, and Golomb balance.
  - Tausworthe dyadic map $\varphi : \mathbb{F}_2^B \to [0, 1)$ (`tauswortheMap`): containment in
    $[0, 1)$ (`tauswortheMap_mem_Ico`), positivity on nonzero states
    (`tauswortheMap_pos_of_ne_zero`), and injectivity (`tauswortheMap_injective`).
  - Note: Section 3 simulation runs (Table 1 and Figures 1–2 for degree-89 polynomials with
    $M = 256$, $B = 32$, $T = 10^5$) and Section 4 discussion/open problems are empirical and
    expository.

See [Formalization Notes](#formalization-notes) for details of the three repairable source discrepancies in Theorems 1,
2, and 3 Part 2.

## Module Map

- [Defs.lean](Papers/arxiv_2404_02251/Defs.lean): `combinedCorrelation`, `maxCombinedCorrelation`,
  `blockGaussianSeq`, `goldTraceChar`, `goldCode`, `lfsrStep`, `lfsrOut`, `tauswortheMap`, and
  basic properties.
- [MSequence.lean](Papers/arxiv_2404_02251/MSequence.lean): `IsPrimitiveBinaryPoly`,
  `IsBinaryMSequence`, trace representation, periodicity, minimal period, shift-and-add, and
  Golomb balance.
- [Moments.lean](Papers/arxiv_2404_02251/Moments.lean): Theorem 1, Theorem 2, and counterexamples.
- [GoldCodes.lean](Papers/arxiv_2404_02251/GoldCodes.lean): characteristic-2 Frobenius helpers,
  Gold polynomial non-degeneracy ($1 \le k \le 4$), and Theorem 3 Part 1.
- [GoldCodesPeak.lean](Papers/arxiv_2404_02251/GoldCodesPeak.lean): Theorem 3 Part 2 ($n \ge 4$
  order-5 periodic full peak), counterexamples for $n = 2, 3$, and the $n = 5$ ($31$-period)
  Mersenne-prime witness.
- [LfsrTausworthe.lean](Papers/arxiv_2404_02251/LfsrTausworthe.lean): LFSR/$m$-sequence
  equivalence and Tausworthe map properties.
- Supporting paper-independent modules in `PaperLib/`:
  - [PaperLib/NumberTheory/ExponentialSum/MixedLSeries.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ExponentialSum/MixedLSeries.lean):
    additive-character polynomial Weil bound via $L$-series and $L$-polynomials.
  - [PaperLib/NumberTheory/ExponentialSum/MixedPolySum.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ExponentialSum/MixedPolySum.lean):
    mixed multiplicative-additive polynomial Weil bound over finite fields.

## Source & Attribution

- **Title**: Generating gaussian pseudorandom noise with binary sequences
- **Authors / Creators**: Francisco-Javier Soto, Ana I. Gómez, Domingo Gómez-Pérez
- **Copyright**: Copyright (c) 2024 the author(s) (Francisco-Javier Soto, Ana I. Gómez,
  Domingo Gómez-Pérez)
- **Source Preprint**: `arXiv:2404.02251v1` ([https://arxiv.org/abs/2404.02251](https://arxiv.org/abs/2404.02251))
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/),
  legal code at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided "as is", without warranties of any kind (see CC BY 4.0 Section 5
  at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: Adapted work (AI-generated Lean 4 formalization and documentation) based
  on the `arXiv:2404.02251v1` LaTeX source.
  Mathematical definitions, theorem statements, and proofs were translated and formalized in Lean 4
  with omitted range/dimension hypotheses repaired and documented in [Formalization Notes](#formalization-notes).
- **Non-Endorsement**: No endorsement by the original authors or copyright holders is implied.

## Formalization Notes

This section records repairable discrepancies between the informal statements in
*Generating gaussian pseudorandom noise with binary sequences*
(Francisco-Javier Soto, Ana I. Gómez, Domingo Gómez-Pérez, `arXiv:2404.02251v1`)
and the exact conditions under which they hold mathematically. All bounds and counterexamples below
are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 1 (Eq. (2), Section 2)

- **Source discrepancy**: The theorem statement takes a binary sequence $s(i)$ of period $N$, a
  positive integer $M \ll N$, and $k \ge 0$, without introducing $T$ or constraining
  $T + M \le N$ and $1 \le T$. However, the proof (Eq. (4)) bounds
  $\left|\sum_{i=1}^T s(i + d'_1) \cdots s(i + d'_r)\right| \le \theta_r(s, N)$ for subsets
  $d'_1 < \dots < d'_r$ of $\{1, \dots, M\}$, which by Definition 1 (Eq. (1)) requires
  $i + d'_j \in \{1, \dots, N\}$ for all $1 \le i \le T$ and $1 \le d'_j \le M$, i.e.,
  $T + M \le N$.
- **Counterexample (`Papers.arxiv_2404_02251.bounds_moments_counterexample`)**: For every
  $N \ge 1$, the $N$-periodic constant sequence $s \equiv 1$ with $M = 1$ (so $M \ll N$ for large
  $N$), $k = 1$, and $T = 2N$ satisfies $\theta_1(s, N) = N$, giving
  $$\frac{1}{T} \sum_{i=1}^T \left(\sum_{n=1}^M s(i + n)\right)^k = 1 > \frac{1}{2} =
    0 + \frac{1^1 \cdot N}{2N}.$$
- **Repaired formalization**: `Papers.arxiv_2404_02251.abs_moment_bound_of_binary` and
  `Papers.arxiv_2404_02251.moment_bound_of_binary` (`Moments.lean`) prove the bound under the
  repaired hypotheses `1 ≤ M`, `1 ≤ T`, and `T + M ≤ N`.

### 2. Theorem 2 (Eq. (6), Section 2)

- **Source discrepancies**:
  1. The informal statement quantifies over $0 \le M \le T$ ($M$ a non-negative integer), omitting
     the positivity condition $M \ge 1$ required for $M^{-1/2}$ in Eq. (5).
  2. No hypothesis connects $M$, $T$, and $d_1, \dots, d_k$ to the period $N$ of the underlying
     binary sequence $s$. In the proof, applying Definition 1 to the inner sum
     $\sum_{i=1}^T \prod_{j=1}^k s(Mi + Md_j + n_j)$ with $1 \le n_j \le M$ requires
     $Mi + Md_j + n_j \in \{1, \dots, N\}$, i.e., $M(T + d_j + 1) \le N$ for all $j$.
- **Counterexample (`Papers.arxiv_2404_02251.block_gaussian_moments_counterexample`)**: For
  $s \equiv 1$ of period $N = 7$ with $M = 7$, $T = 100$ (satisfying $M \le T$, and small $M$
  relative to $T$), $k = 1$, and $d_0 = 0 < T - M$, Definition 1 gives $\theta_1(s, 7) = 7$, while
  $$\left|\frac{1}{T}\sum_{i=1}^T S(i + d_0)\right| = \sqrt{7} > \frac{7\sqrt{7}}{100}.$$
- **Repaired formalization**: `Papers.arxiv_2404_02251.blockGaussianSeq_product_moment_bound`
  (`Moments.lean`) proves both the paper's bound and the sharper bound $M^{k/2} \theta_k(s, N) / T$
  (since `StrictMono d` makes $M d_j + n_j$ pairwise distinct) under `1 ≤ M`, `1 ≤ T`, `1 ≤ k`,
  `StrictMono d`, and `∀ j, M * (T + d j + 1) ≤ N`.

### 3. Theorem 3, Part 2 (Section 2.1)

- **Source discrepancies**: Theorem 3 asserts that for every finite field $\mathbb{F}_q$ with
  Mersenne prime $q - 1 = 2^n - 1$, a Gold code has "a full peak at $k = 5$".
  1. **Small Mersenne primes $n = 2$ ($2^2 - 1 = 3$) and $n = 3$ ($2^3 - 1 = 7$)**:
     - For $n = 2$, $2^2 - 1 = 3 < 5$, so there do not exist five distinct shifts
       $0 \le d_0 < \dots < d_4 < 3$, and `combinedCorrelation s 3 5 = 0 < 3`
       (`Papers.arxiv_2404_02251.goldCode_order5_counterexample_dim2`).
     - For $n = 3$ ($\mathbb{F}_8$) and any $r$ with $\gcd(r, 3) = 1$, every $x \in \mathbb{F}_8
       \setminus \{0, 1\}$ satisfies $\mathrm{Tr}(x + x^{2^r + 1}) = 1$ while at $x = 1$ the trace
       is $0$; hence `goldCode α r i = 1` iff $\alpha^i = 1$ and `-1` otherwise. Consequently, every
       strictly increasing $5$-tuple $0 \le d_0 < \dots < d_4 < 7$ yields periodic $5$-correlation
       $\sum_{i=1}^7 \prod_{j=0}^4 s(i + d_j) = 3 < 7$, and
       `combinedCorrelation (goldCode α r) 7 5 ≤ 3 < 7`
       (`Papers.arxiv_2404_02251.goldCode_order5_counterexample_dim3`).
  2. **Non-periodic window vs. periodic 5-correlation**: Definition 1 (Eq. (1)) requires
     $L \cdot i + d_j \in \{1, \dots, N\}$, forcing $T \le N - 4$ at $k = 5$ and hence
     `combinedCorrelation s N 5 ≤ N - 4 < N` for every $\pm 1$ sequence and $N \ge 5$
     (`Papers.arxiv_2404_02251.combinedCorrelation_order5_lt`). Thus an order-5 peak of height
     $2^n - 1$ exists only in the **periodic** correlation sum
     $\sum_{i=1}^{2^n-1} \prod_{j=0}^4 s(i + d_j) = 2^n - 1$.
- **Repaired formalization**: `Papers.arxiv_2404_02251.goldCode_order5_full_peak`
  (`GoldCodesPeak.lean`) proves the full periodic order-5 peak for every dimension $n \ge 4$
  (covering every Mersenne prime $2^n - 1 \ge 31$) and $\gcd(r, n) = 1$. Part 1 of Theorem 3
  (`1 ≤ k ≤ 4`, `Papers.arxiv_2404_02251.goldCode_combinedCorrelation_le_of_le_four` in
  `GoldCodes.lean`) holds without restriction on $n$ whenever $2^n - 1$ is prime and
  $\gcd(r, n) = 1$.
