# Dyck Paths Enumerated by the $\mathbb{Q}$-bonacci Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Elena Barcucci, Antonio Bernini, Stefano Bilotta, and Renzo Pinzani**, *"Dyck Paths Enumerated by the $\mathbb{Q}$-bonacci Numbers"*, `arXiv:2406.16394v1` (published in *Electronic Proceedings in Theoretical Computer Science* (EPTCS) 403, 2024, pp. 49–53, DOI: `10.4204/EPTCS.403.13`).

## Source & Attribution

- **Title**: *Dyck Paths Enumerated by the Q-bonacci Numbers*
- **Author(s)**: Elena Barcucci, Antonio Bernini, Stefano Bilotta, Renzo Pinzani (Dipartimento di Matematica e Informatica "U. Dini", Università degli Studi di Firenze)
- **Copyright**: Copyright © 2024 Elena Barcucci, Antonio Bernini, Stefano Bilotta, Renzo Pinzani (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2406.16394](https://arxiv.org/abs/2406.16394) (`arXiv:2406.16394v1`); DOI: [10.4204/EPTCS.403.13](https://doi.org/10.4204/EPTCS.403.13); EPTCS 403, 2024, pp. 49–53
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary: [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2406_16394.lean` and `Papers/arxiv_2406_16394/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2406.16394v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled definitions, structural decompositions, concrete benchmark examples, and enumeration theorems from `arXiv:2406.16394v1` are formalized inside `namespace Papers.arxiv_2406_16394` over the canonical `DyckWord` and `Nat.kBonacci` types (`PaperLib.Combinatorics.BoundedDyck.{Basic,PeakValley}` and `PaperLib.NumberTheory.KBonacci.Basic`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional assumptions:

1. **Peak–Valley and Maximal `1`-Peak Block Infrastructure (`PeakBlocks`)**:
   - Reuses canonical `DyckWord.height`, `DyckWord.HeightBounded`, `DyckWord.zigZag`, `DyckWord.elev`, `DyckWord.IsPeakAtHeight`, `DyckWord.IsValleyAtHeight`, `DyckWord.ConsecPeaksAt`, `DyckWord.ConsecValleysAt`, and `DyckWord.semilengthFinset` / `DyckWord.boundedDyckFinset`.
   - Adds paper-specific leading-`UD` prefix extraction (`leadingUDCount`, `leadingUDTail`, `zigZag_add_leadingUDTail`), `1`-peak existence and maximal `1`-peak block API (`HasOnePeak`, `IsMaximalOnePeakBlockAt`, `exists_isMaximalOnePeakBlockAt_of_isPeakAtHeight`, `forall_not_consecPeaksAt_one_iff_forall_isMaximalOnePeakBlockAt_le`), and exact trailing `0`-valley run counts after `elev k` (`consecValleysAt_zero_after_elev_of_not_hasOnePeak`, `consecValleysAt_zero_after_elev_of_hasOnePeak`).

2. **Section 2 — Preliminaries ($\mathcal{D}_n^q$ and $(q+1)$-Generalized Fibonacci Numbers)**:
   - Peak–valley avoidance equivalence on height-at-most-`2` Dyck paths (`isQBoundedDyck_iff_avoid_valleys`, proved via `DyckWord.forall_not_consecPeaksAt_one_iff_forall_not_consecValleysAt_one`).
   - Definition of $\mathcal{D}_n^q$ (`IsQBoundedDyck`, `qBoundedDyckFinset` on `DyckWord.semilengthFinset`), prime-factor union decompositions (`qBoundedDyckFinset_eq_biUnion`, `setOf_isQBoundedDyck_eq_iUnion`), enumeration by the canonical generalized Fibonacci sequence `Nat.kBonacci (q + 1) (n + q)` (`card_qBoundedDyckFinset`) and $q = 1$ classical Fibonacci specialization (`card_qBoundedDyckFinset_one`), plus the opening Section 3.1 boundary property and sharpness witnesses (`consecPeaksAt_one_followed_by_zero_valley`, `exists_qBoundedDyck_boundary`, `not_isQBoundedDyck_elev_succ`).

3. **Section 3.1 — The Particular Case $q = 1/s$ ($\mathcal{D}_n^{1/s}$)**:
   - Definition 3.1 via `IsOneOverSDyck` and `oneOverSDyckFinset`, together with the two-clause characterization that either $P = (UD)^n$ has no `1`-peaks or every non-last `1`-peak is followed by at least $s$ consecutive `0`-valleys (`isOneOverSDyck_iff_no_onePeak_or_followed`).
   - Building blocks $UUD(DU)^{s-1}D$ (`oneOverSFullFactor`) and $U \cdot p_{n-1}(UD(DU)^{s-1}) \cdot D$ (`oneOverSPrefixFactor`), four-regime generation across $n = 0$, $n = 1$, $2 \le n \le s + 1$, and $n > s + 1$ (`oneOverSDyckFinset_zero`, `oneOverSDyckFinset_one`, `oneOverSDyckFinset_of_two_le_le`, `oneOverSDyckFinset_of_gt`, `oneOverSDyckFinset_of_gt_succ`), and enumeration $|\mathcal{D}_n^{1/s}| = w_n$ (`oneOverSSeq`, `oneOverSSeq_rec_of_gt_s`, `card_oneOverSDyckFinset`).

4. **Section 3.2 — The General Case $q = r/s$ ($\mathcal{D}_n^{r/s}$)**:
   - Ceiling quantity $\lceil p s / r \rceil$ (`ceilRatio`) and equivalence with $p / v \le r / s$ of `\label{numvalli}` (`rat_div_le_iff_ceilRatio_le`).
   - Definition 3.2 via `IsROverSDyck`, exact three-bullet equivalence (`isROverSDyck_iff_three_bullets`), Bullet-3 terminal block characterization (`IsROverSDyck.terminal_block_le`, `isROverSDyck_elev_of_le`), and the concrete $q = 4/5$ examples $UUDUDDUDUD \notin \mathcal{D}_5^{4/5}$ (`not_isROverSDyck_exampleDisallowedFourFifths`) and $UUDUDUDUDDUDUDUD \in \mathcal{D}_8^{4/5}$ (`isROverSDyck_exampleAllowedFourFifths`).
   - Block factors $U(UD)^p(DU)^{\lceil ps/r \rceil - 1}D$ (`rOverSBlockFactor`) and prefix factors $U \cdot p_{n-1}((UD)^r(DU)^{s-1}) \cdot D$ (`rOverSPrefixFactor`), four-regime generation on `DyckWord.boundedDyckFinset 2 n` (`rOverSDyckFinset`, `rOverSDyckFinset_zero`, `rOverSDyckFinset_one`, `rOverSDyckFinset_of_two_le_le`, `rOverSDyckFinset_of_gt`), and the $\mathbb{Q}$-bonacci enumeration theorem $|\mathcal{D}_n^{r/s}| = w_n$ (`rOverSSeq`, `card_rOverSDyckFinset`, holding for all `1 ≤ r` and `1 ≤ s`, and in particular for reduced rational parameters).
   - Cross-section specialization consistency linking `IsROverSDyck 1 s` back to `IsOneOverSDyck s` (`isROverSDyck_one_left_iff`, `rOverSDyckFinset_one_left`, `rOverSSeq_one_left`) and `IsROverSDyck q 1` back to `IsQBoundedDyck q` and `Nat.kBonacci` (`isROverSDyck_one_right_iff`, `rOverSDyckFinset_one_right`, `rOverSSeq_one_right`).

(The paper also notes in prose that the resulting recurrence relations for $w_n$ match Kirgizov's $\mathbb{Q}$-bonacci recurrences for $q$-decreasing binary strings; $q$-decreasing strings themselves belong to prior work cited in the introduction and are not separately formalized here.)

## Section-to-Module Mapping

All declarations below reside in `namespace Papers.arxiv_2406_16394`.

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & 3 (Block and valley helpers) | `Papers/arxiv_2406_16394/PeakBlocks.lean` | `leadingUDCount`, `leadingUDTail`, `zigZag_add_leadingUDTail`, `HasOnePeak`, `hasOnePeak_iff_ne_zigZag`, `IsMaximalOnePeakBlockAt`, `isMaximalOnePeakBlockAt_elev_add_iff`, `forall_not_consecPeaksAt_one_iff_forall_isMaximalOnePeakBlockAt_le`, `consecValleysAt_zero_after_elev_of_not_hasOnePeak`, `consecValleysAt_zero_after_elev_of_hasOnePeak` |
| Section 2 ($\mathcal{D}_n^q$ and $f_n^{(q+1)}$) | `Papers/arxiv_2406_16394/Preliminaries.lean` | `IsQBoundedDyck`, `isQBoundedDyck_iff_avoid_valleys`, `qBoundedDyckFinset`, `qBoundedDyckFinset_eq_biUnion`, `setOf_isQBoundedDyck_eq_iUnion`, `card_qBoundedDyckFinset`, `card_qBoundedDyckFinset_one`, `consecPeaksAt_one_followed_by_zero_valley`, `exists_qBoundedDyck_boundary`, `not_isQBoundedDyck_elev_succ` |
| Section 3.1 ($q = 1/s$, Def. 3.1 & Eq. (1)) | `Papers/arxiv_2406_16394/OneOverS.lean` | `IsOneOverSDyck`, `isOneOverSDyck_iff_no_onePeak_or_followed`, `oneOverSFullFactor`, `oneOverSPrefixFactor`, `oneOverSDyckFinset`, `oneOverSDyckFinset_of_two_le_le`, `oneOverSDyckFinset_of_gt`, `oneOverSDyckFinset_of_gt_succ`, `oneOverSSeq`, `oneOverSSeq_rec_of_gt_s`, `card_oneOverSDyckFinset`, `exists_oneOverSDyck_two_peaks` |
| Section 3.2 ($q = r/s$, Eq. (2), Def. 3.2, factors) | `Papers/arxiv_2406_16394/GeneralCase.lean` | `ceilRatio`, `rat_div_le_iff_ceilRatio_le`, `IsROverSDyck`, `isROverSDyck_iff_three_bullets`, `IsROverSDyck.terminal_block_le`, `isROverSDyck_elev_of_le`, `exampleDisallowedFourFifths`, `not_isROverSDyck_exampleDisallowedFourFifths`, `exampleAllowedFourFifths`, `isROverSDyck_exampleAllowedFourFifths`, `rOverSBlockFactor`, `rOverSPrefixFactor`, `isROverSDyck_elev_add_iff` |
| Section 3.2 (Enumeration & $r=1, s=1$ consistency) | `Papers/arxiv_2406_16394/Enumeration.lean` | `rOverSDyckFinset`, `rOverSDyckFinset_of_two_le_le`, `rOverSDyckFinset_of_gt`, `rOverSSeq`, `card_rOverSDyckFinset`, `isROverSDyck_one_left_iff`, `rOverSDyckFinset_one_left`, `rOverSSeq_one_left`, `isROverSDyck_one_right_iff`, `rOverSDyckFinset_one_right`, `rOverSSeq_one_right`, `exists_rOverSDyckFinset_two_blocks` |
| Top-level paper module | `Papers/arxiv_2406_16394.lean` | Re-exports `PeakBlocks`, `Preliminaries`, `OneOverS`, `GeneralCase`, and `Enumeration` |
