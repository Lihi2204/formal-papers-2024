# Inequalities for $k$-regular partitions (`arXiv:2406.10987v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bernhard Heim and Markus Neuhauser, *Inequalities for $k$-regular
partitions* (`arXiv:2406.10987v1`, *Research in Number Theory* **11** (2025), Art. 121).

## Formalization Notes

The notes below record one minor prose boundary discrepancy noted while formalizing Bernhard Heim and
Markus Neuhauser, *Inequalities for $k$-regular partitions* (`arXiv:2406.10987v1`, DOI:
`10.1007/s40993-025-00684-0`, `main.tex`).

### 1. Strict vs. Weak Cutoff at $n = 25$ in Section 4 Background Prose (`main.tex:825-830` vs. `main.tex:853`)

- **Compiled source statement**: In the introductory paragraph of Section 4 (`main.tex:825-830`),
  summarizing Nicolas (1978) and DeSalvo and Pak (2015), the text writes that the ordinary
  partition function $p_\infty(n)$ satisfies $p_\infty(n)^2 \ge p_\infty(n - 1)\,p_\infty(n + 1)$
  *"if and only if $n \ge 25$ or $n$ is even."*
- **Note**: S. DeSalvo and I. Pak (*Ramanujan J.* **38** (2015), 61–73, Theorem
  1.1) state the strict inequality $n > 25$ (i.e., $n \ge 26$), and 23 lines later in the same
  section (`main.tex:853`) Heim and Neuhauser state the exact exception set and threshold:
  *"This set is given by all odd numbers $1 \le n \le 25$. We put $N_\infty := 26$."* At the odd
  boundary index $n = 25$, one has $p_\infty(24) = 1575$, $p_\infty(25) = 1958$, and
  $p_\infty(26) = 2436$, so
  \[
    p_\infty(25)^2 - p_\infty(24)\,p_\infty(26) = 3{,}833{,}764 - 3{,}836{,}700 = -2{,}936 < 0,
  \]
  meaning $p_\infty$ is not log-concave at $n = 25$.
- **Lean counterexample and amended statement** ([`Papers/arxiv_2406_10987/LogConcavity.lean`](Papers/arxiv_2406_10987/LogConcavity.lean)):
  - **Counterexample at $n = 25$**: `Papers.arxiv_2406_10987.natLogConcaveDiscr_partitionCount_25`
    proves `natLogConcaveDiscr partitionCount 25 = -2936`, and
    `Papers.arxiv_2406_10987.not_isLogConcaveAt_partitionCount_25` proves
    `¬ IsLogConcaveAt partitionCount 25` on the canonical `Nat.Partition` carrier.
  - **Prefix and conditional characterizations**: For $1 \le n \le 25$,
    `Papers.arxiv_2406_10987.isLogConcaveAt_partitionCount_iff_even_of_le_25` proves
    unconditionally that `IsLogConcaveAt partitionCount n ↔ Even n` (with $n = 26$ verified
    log-concave in `isLogConcaveAt_partitionCount_26`), and under Section 4's conjecture
    `Nat.Partition.RegularLogConcaveThresholdConjecture`,
    `Papers.arxiv_2406_10987.isLogConcaveAt_partitionCount_iff_of_conjecture` establishes the
    repaired equivalence `IsLogConcaveAt partitionCount n ↔ 26 ≤ n ∨ Even n` for every $n \ge 1$.

## Source & Attribution

- **Title**: *Inequalities for $k$-regular partitions*
- **Author(s)**: Bernhard Heim, Markus Neuhauser
- **Copyright**: Copyright © 2025 Bernhard Heim, Markus Neuhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10987 (`arXiv:2406.10987v1`, `arXiv:2406.10987v1`); DOI: https://doi.org/10.1007/s40993-025-00684-0; Research in Number Theory (Rank #121)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All proved theorems, lemmas, generating-function identities, recurrences, Bessenrodt--Ono
classifications, sharpness witnesses, and finite log-concavity exception catalogs in
`arXiv:2406.10987v1` (Sections 1--4) are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems:

- **Open conjecture disclosure (Section 4)**: Section 4 formulates an open conjecture asserting
  that for every modulus $k \ge 30$, the eventual log-concavity threshold $N_k$ of the $k$-regular
  partition sequence $\{p_k(n)\}_n$ equals $N_\infty = 26$. This open conjecture is defined once as
  `Nat.Partition.RegularLogConcaveThresholdConjecture : Prop` in
  `PaperLib/Combinatorics/Enumerative/LogConcaveThreshold.lean` and passed as an explicit
  hypothesis binder `(h : Nat.Partition.RegularLogConcaveThresholdConjecture)` in the conditional
  Section 4 Corollary (`regularLogConcaveExceptionSet_eq_partition_of_conjecture` and related
  conditional theorems in `Papers/arxiv_2406_10987/LogConcavity.lean`). All theorems in Sections
  1--3 and all finite-prefix and sharpness theorems in Section 4 are proved unconditionally under
  standard Lean axioms.
- **Combinatorial carriers, generating series, and Euler's recurrence (`Defs.lean`)**:
  - $k$-regular partition counts $p_k(n)$ (`regularCount`) and ordinary partition counts
    $p(n) = p_\infty(n)$ (`partitionCount`) defined on `Nat.Partition` and bridged to
    `Combinatorics.ColoredPartition`, `Combinatorics.weightedPartitionCount`, Glaisher's
    multiplicity-restricted partitions `Nat.Partition.countRestricted`, odd-parts partitions
    `Nat.Partition.odds`, and distinct-parts partitions `Nat.Partition.distincts`.
  - Formal infinite-product identities $\sum_{n \ge 0} p_k(n) X^n = \prod_{n \ge 1} (1 - X^{kn}) /
    (1 - X^n)$ and $\prod_{n \ge 1} (1 - X^{2n})/(1 - X^n) = \prod_{n \ge 1} (1 - X^{2n - 1})^{-1}$,
    exponential generating identity $\exp(\sum_{n \ge 1} g_k(n) X^n / n)$, and Euler's recurrence
    $n p_k(n) = \sum_{\ell = 1}^n g_k(\ell) p_k(n - \ell)$ for $g_k(n) = \sigma(n) - \mathbf{1}_{k
    \mid n} k \sigma(n / k)$.
- **Divisor-sum and partition growth bounds (`GrowthBounds.lean`)**:
  - Section 3 Lemma and Remark: $g_k(n) \le n(1 + \ln n)$,
    $2^{\lfloor \sqrt{2n/3 + 1/4} - 1/2 \rfloor} \le p_k(n)$, and
    $2^{\sqrt{2n/3 + 1/4} - 3/2} < p_k(n)$ for all $k \ge 2$, together with combinatorial doubling
    bounds $p_k(n + 1) \le 2 p_k(n)$, Taylor-certificate exponential dominance for $a \ge 1470$ and
    $a \ge 2000$, and the $L + R$ / $R_3 = R_{31} + R_{32} + R_{33}$ decomposition bounds.
- **Prefix verification, $(2, b) \in F_2$ family, and main Bessenrodt--Ono theorems
  (`PrefixExceptions.lean`, `BessenrodtOno.lean`)**:
  - Section 3.1 $R_1$, $R_2$, and final-step inequalities, strong induction for
    $k \ge 4$, and direct inductive proofs for $k \in \{2, 3\}$ following the Section 3.1 Remark.
  - Complete proof of the main classification theorem:
    `regularEqSet_eq_regularEqTable`, `regularLtSet_eq_regularLtTable`,
    `satisfiesBessenrodtOno_regularCount_iff`, and `satisfiesBessenrodtOno_regularCount_symm_iff`
    for all $k \ge 2$, plus the bidirectional stabilization equivalence
    $E_k = E_\infty \wedge F_k = F_\infty \iff k \ge 10$
    (`regularEqSet_and_regularLtSet_eq_partition_iff`).
  - Unconditional deductions of Bessenrodt--Ono (2016) for $p_\infty(n)$
    (`partitionEqSet_eq_partitionEqTable`, `partitionLtSet_eq_partitionLtTable`,
    `satisfiesBessenrodtOno_partitionCount_iff`) via stabilization $k > a + b$ and of
    Beckwith--Bessenrodt (2016) for $2 \le k \le 6$ including the $(n_k, m_k)$ sum
    threshold (`satisfiesBessenrodtOno_of_ge_beckwithBessenrodt`).
- **Eventual log-concavity thresholds, sharpness, and exception tables (`LogConcavity.lean`)**:
  - Conditional Section 4 Corollary (`regularLogConcaveExceptionSet_eq_partition_of_conjecture` and
    `regularLogConcaveExceptionSet_eq_odd_le_25_of_conjecture`), sharpness of $k \ge 30$ at
    $k = 29$ (`natLogConcaveDiscr_regularCount_29_29`, `not_regularLogConcaveThresholdConjectureAt_29`),
    the $k = 3$ odd exception range $1 \le n \le 57$ up to $n = 60$, the complete $19$-column
    exception table for $2 \le k \le 20$ and $1 \le n \le 45$, and the $n = 25$
    counterexample noted in `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2406_10987.lean`](Papers/arxiv_2406_10987/): root umbrella re-exporting all paper
  modules under `namespace Papers.arxiv_2406_10987`.
- [`Papers/arxiv_2406_10987/Defs.lean`](Papers/arxiv_2406_10987/Defs.lean): core definitions, generating series, Euler's
  recurrence, and exception tables.
- [`Papers/arxiv_2406_10987/GrowthBounds.lean`](Papers/arxiv_2406_10987/GrowthBounds.lean): divisor-sum and partition
  growth bounds, exponential thresholds, and $L + R$ / $R_3$ bounds.
- [`Papers/arxiv_2406_10987/PrefixExceptions.lean`](Papers/arxiv_2406_10987/PrefixExceptions.lean): $(2, b) \in F_2$
  injection, interval quadratic bounds, prefix Bessenrodt--Ono positivity, and small-sum tables.
- [`Papers/arxiv_2406_10987/BessenrodtOno.lean`](Papers/arxiv_2406_10987/BessenrodtOno.lean): Section 3.1 inductive proofs
  and complete proofs of Theorems 1.1, 2.1, and 2.2.
- [`Papers/arxiv_2406_10987/LogConcavity.lean`](Papers/arxiv_2406_10987/LogConcavity.lean): Section 4 log-concavity
  thresholds, conditional stabilization corollary, $k = 29$ sharpness, and exception catalog.
- `## Formalization Notes`: formalization note on the $n = 25$ cutoff in
  Section 4 prose.
- [`PaperLib/Combinatorics/Enumerative/LogConcaveThreshold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Enumerative/LogConcaveThreshold.lean):
  universe-polymorphic eventual log-concavity thresholds, exception sets, and
  `Nat.Partition.RegularLogConcaveThresholdConjecture`.
