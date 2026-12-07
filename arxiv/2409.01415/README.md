# Coalescence Probabilities of Cycle Products (`arXiv:2409.01415`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Coalescence Probabilities of Cycle Products*
- **Author(s)**: Holden Mui
- **Copyright**: Copyright © 2025 Holden Mui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01415 (`arXiv:2409.01415v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization establishes every definition, claim, lemma, bijection, enumeration corollary, and the main theorem of Holden Mui, *Coalescence Probabilities of Cycle Products* (`arXiv:2409.01415`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

$$\Pr_{\sigma_1, \sigma_2}\bigl[1, 2, \dots, k \text{ lie in the same cycle of } \sigma_1 \sigma_2\bigr]
= \frac{1}{k} + \frac{4 (-1)^n}{\binom{2k}{k}} \sum_{\substack{1 \leq i \leq k-1 \\ i \not\equiv n \bmod 2}} \binom{2k-1}{k+i} \left(\frac{1}{n+i+1} - \frac{1}{n-i}\right)$$

for all integers $1 \leq k \leq n$. All declarations live inside `namespace Papers.arxiv_2409_01415` and are re-exported by `Papers/arxiv_2409_01415.lean`.

## Section-to-Module Mapping

| Source item (`main.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, Theorem 1.1 | `Papers/arxiv_2409_01415/Coalescence.lean` | `theorem_coalescence`, `coalescenceProb_one` |
| Section 2, core definitions & Figures 1–2 | `Papers/arxiv_2409_01415/Defs.lean` | `stdCycle`, `CoalescenceEvent`, `coalescenceProb`, `ColoredCycle`, `ColoredCycleSubset`, `exists_coloredCycleSubset_fig2` |
| Section 2, Lemma 2.1 | `Papers/arxiv_2409_01415/Setup.lean` | `lemma_coalescence` |
| Section 2, Claim 2.2 | `Papers/arxiv_2409_01415/Setup.lean` | `claim_partitionsum` |
| Section 2, Claim 2.3 | `Papers/arxiv_2409_01415/Setup.lean` | `claim_cycleparity` |
| Section 3, sequence-colored cycles & strips | `Papers/arxiv_2409_01415/Defs.lean` | `SeqColoredCycle`, `ColoredStrip`, `ColoredStripSubset` |
| Section 3, Lemma 3.2 | `Papers/arxiv_2409_01415/BijectionCycle.lean` | `lemma_bijectionstep1` |
| Section 3, Lemma 3.3 | `Papers/arxiv_2409_01415/BijectionCycle.lean` | `lemma_bijectionstep2` |
| Section 3, Lemma 3.4 | `Papers/arxiv_2409_01415/BijectionCycleStep3.lean` | `lemma_bijectionstep3` |
| Section 3, Theorem 3.1 | `Papers/arxiv_2409_01415/BijectionCycleStep3.lean` | `theorem_bijection` |
| Section 3, Corollary 3.5 | `Papers/arxiv_2409_01415/BijectionCycleStep3.lean` | `corollary_seqcoloredcycle`, `corollary_seqcoloredcycle_mul` |
| Section 3, Corollary 3.6 | `Papers/arxiv_2409_01415/BijectionCycleStep3.lean` | `corollary_coloredcycle` |
| Section 3, Lemma 3.7 | `Papers/arxiv_2409_01415/BijectionSubset.lean` | `lemma_extendedbijection` |
| Section 3, Lemma 3.8 | `Papers/arxiv_2409_01415/BijectionSubset.lean` | `lemma_coloredstrip` |
| Section 3, Corollary 3.9 | `Papers/arxiv_2409_01415/Coalescence.lean` | `corollary_coloredcyclesubset` |
| Section 4, partial-fraction decomposition | `Papers/arxiv_2409_01415/Coalescence.lean` | `coalescenceTermA`, `coalescenceTermB`, `coalescenceTermA_eq_sum`, `coalescenceTermB_eq_sum` |
| Section 4, Lemma 4.1 | `Papers/arxiv_2409_01415/Identities.lean` | `lemma_identity1` |
| Section 4, Lemma 4.2 | `Papers/arxiv_2409_01415/Identities.lean` | `lemma_identity2` |
| Section 4, Lemma 4.3 | `Papers/arxiv_2409_01415/Identities.lean` | `lemma_identity3` |
| Section 4, Lemma 4.4 | `Papers/arxiv_2409_01415/Identities.lean` | `lemma_identity4` |
| Section 4, Fact 4.5 | `Papers/arxiv_2409_01415/Identities.lean` | `fact_binomial` |
