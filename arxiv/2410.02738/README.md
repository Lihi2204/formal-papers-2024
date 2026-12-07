# Identities Involving Partitions with Distinct Even Parts and $4$-Regular Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of George E. Andrews and Mohamed El Bachraoui,
*"Identities involving partitions with distinct even parts and $4$-regular partitions"*,
`arXiv:2410.02738v1` (2024-10-03).

## Source & Attribution

- **Title**: *Identities involving partitions with distinct even parts and $4$-regular partitions*
- **Authors**: George E. Andrews and Mohamed El Bachraoui
- **Copyright**: Copyright © 2024 George E. Andrews and Mohamed El Bachraoui (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2410.02738v1 (`arXiv:2410.02738v1`, 2024-10-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) — see the repository `LICENSE` file.
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties of any
  kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2410.02738.lean` and
  `Papers/arxiv-2410.02738/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint `arXiv:2410.02738v1`, translating
  the paper's definitions, theorems, corollaries, concrete examples, and proofs into machine-checked
  Lean 4 code. No endorsement by, or affiliation with, the original authors or copyright holders is
  implied.

## Mathematical Scope

This formalization covers all definitions, analytic $q$-series identities, generating-function
identities, enumerative partition corollaries, and concrete numerical examples across Sections 1–5
of `arXiv:2410.02738v1` (Section 6 consists solely of a brief concluding remark asking for
combinatorial proofs). Every declaration is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions (`megatheorem`s)
and no open-conjecture hypotheses.

Let $\mathrm{ped}(n)$ (`Nat.Partition.pedCount`) denote the number of integer partitions of $n$ in
which no even part is repeated (`Nat.Partition.evenDistinctParts`), and recall that an integer
partition of $n$ is $4$-regular (`Nat.Partition.restricted n (¬ 4 ∣ ·)`) when none of its parts is
divisible by $4$. Andrews and El Bachraoui study three restricted subfamilies of partitions into
distinct even parts:

1. $\mathrm{DE1}(n)$ (`Nat.Partition.de1Count`): partitions of $n$ with distinct even parts whose
   largest part is odd.
2. $\mathrm{DE2}(n)$ (`Nat.Partition.de2Count`): partitions of $n$ with distinct even parts whose
   largest part is odd and appears at least twice.
3. $\mathrm{DE3}(n)$ (`Nat.Partition.de3Count`): partitions of $n$ with distinct even parts whose
   largest part is odd and appears with multiplicity one.

Over the open complex unit disk $\lVert q \rVert < 1$, combining Fubini/Tonelli fiber summations by
the largest odd part $2k + 1$ with basic hypergeometric transformations (the $q$-binomial theorem
and the Andrews–Subbarao–Vidyasagar formula) relates the generating series of $\mathrm{DE1}$,
$\mathrm{DE2}$, and $\mathrm{DE3}$ to the infinite $q$-Pochhammer products
$(q^4; q^4)_\infty / (q; q)_\infty$ and $(q^4; q^4)_\infty / (q^2; q)_\infty$, yielding four
two-term partition identities:

- For $n > 0$, $\mathrm{DE1}(n) + \mathrm{DE1}(n - 1)$ equals the number of $4$-regular partitions
  of $n$ (`Nat.Partition.de1Count_add_sub_one_eq_card_fourRegular`).
- For $n > 0$, $\mathrm{DE2}(n) + \mathrm{DE2}(n - 3)$ (with $\mathrm{DE2}$ extended by $0$ to
  negative integers via `Function.extend (Nat.cast : ℕ → ℤ) de2Count 0`, and specialized directly
  to `de2Count (n - 3)` for $3 \le n$) equals the number of $4$-regular partitions of $n$ into
  parts strictly greater than $1$
  (`Nat.Partition.de2Count_add_extend_sub_three_eq_card_fourRegularGtOne`,
  `Nat.Partition.de2Count_add_sub_three_eq_card_fourRegularGtOne`).
- For $n > 1$, $\mathrm{DE3}(n + 2) + \mathrm{DE3}(n - 1)$ equals the number of $4$-regular
  partitions of $n$ (`Nat.Partition.de3Count_add_two_add_sub_one_eq_card_fourRegular`).
- For $n > 1$, $\mathrm{DE3}(n + 2) + \mathrm{DE3}(n - 1) = \mathrm{DE1}(n) + \mathrm{DE1}(n - 1)$
  (`Nat.Partition.de3Count_add_two_add_sub_one_eq_de1Count_add_sub_one`).

## Section-to-Module Mapping

All paper-specific declarations live inside `namespace Papers.arxiv_2410_02738`.

| Paper Section & Items (`arXiv:2410.02738v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: $q$-Pochhammer preliminaries, generating series of $\mathrm{ped}(n)$, and $\mathrm{ped}(n) = \lvert\text{$4$-regular}(n)\rvert$ | `Papers/arxiv_2410_02738/RestrictedSeries.lean` | `Nat.Partition.hasSum_pedCount_mul_pow_odd`, `Nat.Partition.hasSum_pedCount_mul_pow`, `Nat.Partition.hasSum_card_fourRegular_mul_pow`, `Nat.Partition.pedCount_eq_card_fourRegular`, `Nat.Partition.hasSum_card_fourRegularGtOne_mul_pow` |
| Section 2: Definitions 1–3 (`DE1`, `DE2`, `DE3`), disjoint decomposition, largest-odd-part fibers, and numerical examples ($n = 7, 8, 10$) | `Papers/arxiv_2410_02738/Defs.lean` | `Nat.Partition.IsDE1`, `Nat.Partition.de1Parts`, `Nat.Partition.de1Count`, `Nat.Partition.IsDE2`, `Nat.Partition.de2Parts`, `Nat.Partition.de2Count`, `Nat.Partition.IsDE3`, `Nat.Partition.de3Parts`, `Nat.Partition.de3Count`, `Nat.Partition.de1Count_eq_add`, `Nat.Partition.de1MaxFiber`, `Nat.Partition.de2MaxFiber`, `Nat.Partition.de1Count_seven`, `Nat.Partition.de1Count_eight`, `Nat.Partition.card_fourRegular_eight`, `Nat.Partition.de2Count_seven`, `Nat.Partition.de2Count_ten`, `Nat.Partition.card_fourRegularGtOne_ten`, `Nat.Partition.de3Count_seven`, `Nat.Partition.de3Count_ten` |
| Sections 2–5: Theorems 1–3 (`(2.1)`–`(2.6)`) and their basic-hypergeometric proofs via the $q$-binomial theorem and Andrews–Subbarao–Vidyasagar formula | `Papers/arxiv_2410_02738/AnalyticIdentities.lean` | `QSeries.hasSum_help_id_1`, `QSeries.tsum_help_id_1`, `QSeries.hasSum_de1_qSeries`, `QSeries.tsum_main_id_1`, `QSeries.hasSum_help_id_2`, `QSeries.tsum_help_id_2`, `QSeries.hasSum_de2_qSeries`, `QSeries.tsum_main_id_2`, `QSeries.hasSum_help_id_3`, `QSeries.tsum_help_id_3`, `QSeries.hasSum_de3_qSeries`, `QSeries.tsum_main_id_3` |
| Section 2: Hypergeometric generating-series identities for `DE1`, `DE2`, `DE3`, infinite-product bridges, Corollaries 1–4, and intended-domain non-vacuity check | `Papers/arxiv_2410_02738/MainResults.lean` | `Nat.Partition.hasSum_de1Count_mul_pow`, `Nat.Partition.tsum_de1Count_mul_pow`, `Nat.Partition.hasSum_de2Count_mul_pow`, `Nat.Partition.tsum_de2Count_mul_pow`, `Nat.Partition.hasSum_de3Count_mul_pow`, `Nat.Partition.tsum_de3Count_mul_pow`, `Nat.Partition.de1Count_add_sub_one_eq_card_fourRegular`, `Nat.Partition.de2Count_add_extend_sub_three_eq_card_fourRegularGtOne`, `Nat.Partition.de2Count_add_sub_three_eq_card_fourRegularGtOne`, `Nat.Partition.de3Count_add_two_add_sub_one_eq_card_fourRegular`, `Nat.Partition.de3Count_add_two_add_sub_one_eq_de1Count_add_sub_one`, `Nat.Partition.nonvacuity_de_identities_half` |
| Paper Umbrella Re-export | `Papers/arxiv_2410_02738.lean` | Re-exports `Defs`, `RestrictedSeries`, `AnalyticIdentities`, and `MainResults` |
