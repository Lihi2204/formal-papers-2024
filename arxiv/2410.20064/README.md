# Some Restricted Partition Functions in Terms of 2-Adic Valuation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2410.20064v1` (`arXiv:2410.20064`, submitted 2024-10-26) by Sabi Biswas and Nipen Saikia.

## Source & Attribution

- **Title**: *Some restricted partition functions in terms of 2-adic valuation*
- **Author(s)**: Sabi Biswas, Nipen Saikia
- **Copyright**: Copyright © 2024 Sabi Biswas, Nipen Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.20064 (`arXiv:2410.20064v1`, `arXiv:2410.20064`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, generating-function identity, infinite $2$-adic binomial product representation, finite binomial-multiplicity corollary, intermediate proof identity, and benchmark evaluation in Sections 1 and 2 of `arXiv:2410.20064v1` is formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), unconditionally and with no additional axioms or hypotheses:

1. **Overpartitions into odd parts $\overline{p}_o(n)$** (`Nat.Partition.oddOverpartitionCount`): analytic generating function $\sum_{n=0}^\infty \overline{p}_o(n) q^n = \frac{(-q; q^2)_\infty}{(q; q^2)_\infty}$, infinite product $\prod_{n=1}^\infty (1 + q^n)^{v(n)}$ for $\lVert q \rVert < 1$, finite binomial-multiplicity sum, and $\overline{p}_o(5) = 8$.
2. **Partitions with even parts distinct $\mathrm{ped}(n)$** (`Nat.Partition.pedCount`): analytic generating function $\sum_{n=0}^\infty \mathrm{ped}(n) q^n = \frac{(-q^2; q^2)_\infty}{(q; q^2)_\infty}$, infinite product $\prod_{n=1}^\infty (1 + q^n)^{v(n)}$ for $\lVert q \rVert < 1$, finite binomial-multiplicity sum, and $\mathrm{ped}(5) = 6$.
3. **Partitions into distinct parts $p_d(n)$** (`(Nat.Partition.distincts n).card`): analytic generating function $\sum_{n=0}^\infty p_d(n) q^n = \frac{1}{(q; q^2)_\infty}$, infinite product $\prod_{n=1}^\infty (1 + q^n)^{v_2(4n - 2)}$ for $\lVert q \rVert < 1$, finite binomial-multiplicity sum, and $p_d(5) = 3$.
4. **Partitions with odd parts distinct $\mathrm{pod}(n)$** (`Nat.Partition.podCount`): analytic generating function $\sum_{n=0}^\infty \mathrm{pod}(n) q^n = \frac{(-q; q^2)_\infty}{(q^2; q^2)_\infty}$, infinite product $\prod_{n=1}^\infty (1 + q^n)^{v(n)}$ for $\lVert q \rVert < 1$, finite binomial-multiplicity sum, and $\mathrm{pod}(5) = 4$.
5. **Partitions into even parts $p_e(n)$** (`Papers.arxiv_2410_20064.evenPartitionCount`, recalling `Nat.Partition.evenPartitionCount`): analytic generating function $\sum_{n=0}^\infty p_e(n) q^n = \frac{1}{(q^2; q^2)_\infty}$, infinite product $\prod_{n=1}^\infty (1 + q^n)^{v_2(n)}$ for $\lVert q \rVert < 1$, finite binomial-multiplicity sum, and $p_e(8) = 5$.

All analytic identities are proved over arbitrary complete normed fields for $\lVert q \rVert < 1$ with explicit specializations to $\mathbb{C}$ ($\lVert q \rVert < 1$) and $\mathbb{R}$ ($|q| < 1$). Reusable paper-independent foundations are factored into `PaperLib.Combinatorics.Overpartition.EvenParts` and `PaperLib.Combinatorics.Enumerative.BinomialPartitionProduct`.

## Section-to-Module Mapping

| Source section | Lean module | Contents |
| :--- | :--- | :--- |
| Section 1 & Section 2 (`(2.2)`–`(2.5)`) | `Papers/arxiv-2410.20064/Preliminaries.lean` | Canonical `PaperLib` recalls (`multiplicityTuples`, `boundedMultiplicityTuples`, `partitionMultiplicityEquiv`, `evenParts`, `evenPartitionCount`, `binomialPartitionSum`), $2$-adic valuation characterizations, dyadic telescoping products, and $p(n)$, $p_d(n)$, $\overline{p}(n)$ generating functions |
| Section 2 (Theorems 2.1, 2.4; Corollaries 2.2, 2.5; Remarks 2.3, 2.6) | `Papers/arxiv-2410.20064/OddDenominator.lean` | Odd-denominator $(q; q^2)_\infty$ overpartition and even-distinct families $\overline{p}_o(n)$ and $\mathrm{ped}(n)$ |
| Section 2 (Theorem 2.7; Corollary 2.8; Remark 2.9) | `Papers/arxiv-2410.20064/DistinctParts.lean` | Distinct-parts partition family $p_d(n)$ |
| Section 2 (Theorems 2.10, 2.13; Corollaries 2.11, 2.14; Remarks 2.12, 2.15) | `Papers/arxiv-2410.20064/EvenDenominator.lean` | Even-denominator $(q^2; q^2)_\infty$ restricted partition families $\mathrm{pod}(n)$ and $p_e(n)$ |
| Full paper | `Papers/arxiv-2410.20064.lean` | Paper umbrella re-exporting all modules and a joint complex unit-disc non-vacuity witness |

## Formalization Notes

None.
