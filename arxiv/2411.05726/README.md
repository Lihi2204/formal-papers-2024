# Generating Trees Growing on the Left for Pattern-Avoiding Inversion Sequences (`arXiv:2411.05726`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Benjamin Testart, *Generating trees growing on the left for
pattern-avoiding inversion sequences* (`arXiv:2411.05726`, Discrete Mathematics & Theoretical
Computer Science, vol. 27:1, 2025, DOI `10.46298/dmtcs.14716`), built directly on canonical shared
types (`Equiv.Perm.Subexceedant`, `IsOrderIsomorphic`, `PowerSeries.posSqrt`, `LaurentSeries`,
`RatFunc`, `minpoly`) and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Generating trees growing on the left for pattern-avoiding inversion sequences*
- **Author(s)**: Benjamin Testart
- **Copyright**: Copyright © 2025 Benjamin Testart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05726 (`arXiv:2411.05726v3`); DOI: https://doi.org/10.46298/dmtcs.14716; Discrete Mathematics & Theoretical Computer Science, vol. 27:1, Permutation Patterns 2024, Special issues (September 23, 2025) dmtcs:14716
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**:
  - **Sections 1–4**: Complete formalization of all definitions, constructions, propositions,
    lemmas, corollaries, and theorems from Sections 1–4 of `main.tex`
    (Propositions 1, 2, 3, 6, 7, 9; Corollary 8; Lemmas 4, 10; Theorems 5, 11), plus concrete
    verification of Figures `GT_left`, `GT010+102`, and examples. As in the paper itself
    (`main.tex:323`), the jumping succession rule `\Omega_{\{010,102\}}` (`omega010_102`) in
    Section 4.1 is defined explicitly and verified against Figure `GT010+102`, while Theorem 11
    proceeds through the `\push`-restricted class `\mathfrak B`.
  - **Section 5**: Formalizes all statistics (`zerosCount`, `prefixZerosCount`, `suffixZerosCount`,
    `isConstantSeq`), all seven Table 1 succession rules (`rule001`, `rule011`, `rule012`,
    `rule021`, `rule101_110`, `rule102`, `rule201_210_table`), the additional rules `omega120`,
    `omega000`, `omegaZeroPow`, `omega100`, `omega010`, `omega120Prime`, and
    `omega120DoublePrimeLevel`, exact closed-form radical equations for `gfA120` and `gfB120`
    (`gfA120_closed_form`, `two_mul_X_sub_one_mul_gfB120`), finite-level cardinality checks for
    sizes `0..4` against `avoidsFinset`, closure of restricted growth functions under `leftParent`
    (`isRestrictedGrowth_leftParent`), and the explicit counterexample for ascent sequences
    (`not_isAscentSeq_leftParent_counterexample`). Following the source paper (`main.tex:536`),
    general all-`n` tree-isomorphism proofs are not claimed for the survey succession rules of
    Section 5.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_05726/Defs.lean` | §1.1, §1.3 | `InversionSeq`, `IsPattern`, `HasOccurrence`, `Avoids`, `vals`, `zeros`, `seqMin`, `seqMax`, `isSaturated`, `avoidsFinset` |
| `Papers/arxiv_2411_05726/LeftTree.lean` | §2 | `SuccessionRule`, `levelMultiset`, `IsGeneratingTree`, `leftParent`, `leftChild`, `omegaLeft`, `isGeneratingTree_omegaLeft` |
| `Papers/arxiv_2411_05726/PreservedPatterns.lean` | §2 | `propNecessaryPatterns`, `propSufficientPatterns`, `preserved_ten_length3_patterns`, `nonpreserved_three_length3_patterns`, `omegaPCat`, `isGeneratingTree_omegaPCat_101`, `isGeneratingTree_omegaPCat_110` |
| `Papers/arxiv_2411_05726/Avoid201210Tree.lean` | §3 | `leadingZeros`, `trailingZeros`, `label201_210`, `propZeros201_210`, `omega201_210`, `isGeneratingTree_omega201_210` |
| `Papers/arxiv_2411_05726/Avoid201210GF.lean` | §3 | `avoid201_210Finset`, `gfA201_210`, `ogf201_210`, `gfA201_210_cleared_eq`, `gfA201_210_eval_two`, `thmGF201_210` |
| `Papers/arxiv_2411_05726/Avoid010102Push.lean` | §4, §4.1, §4.2 | `prop010`, `JumpingSuccessionRule`, `omega010_102`, `push`, `propImgPush`, `corolPushBijection`, `sites`, `propSitesA` |
| `Papers/arxiv_2411_05726/Avoid010102Cases.lean` | §4.2 | `IsNonConstNoOne`, `bCard`, `bZerosCard`, `bCardTriple`, `bounds_of_isNonConstNoOne`, `bCardTriple_eq_sum_cases`, `card_case1`, `card_case211`, `card_case212`, `card_case22` |
| `Papers/arxiv_2411_05726/Avoid010102Recurrence.lean` | §4.2 | `case23Equiv`, `card_case23`, `bZerosCard_eq_sum_bCardTriple`, `bCard_eq_sum_bZerosCard`, `lem010_102` |
| `Papers/arxiv_2411_05726/SeriesKernel.lean` | §3, §4.2 | `evalPolySeries`, `kernelU201_210`, `solve_201_210_kernel`, `kernelV010_102`, `kernelU010_102`, `polyB010_102`, `polyF010_102`, `elim_B010_102`, `elim_F010_102`, `isAlgebraic_and_minpoly_of_polyF010_102` |
| `Papers/arxiv_2411_05726/Avoid010102GF.lean` | §4.2 | `avoid010_102Finset`, `gfF010_102`, `gfB010_102`, `one_sub_X_mul_gfB11010_102`, `gfB010_102_cleared_eq`, `gfB11010_102_kernel_eq`, `thmGF010_102` |
| `Papers/arxiv_2411_05726/Perspective.lean` | §5, Table 1 | `ConstFlag`, `rule001`–`rule201_210_table`, `omega120`, `omega000`, `omegaZeroPow`, `omega100`, `omega010`, `IsRestrictedGrowth`, `isRestrictedGrowth_leftParent`, `IsAscentSeq`, `not_isAscentSeq_leftParent_counterexample` |
| `Papers/arxiv_2411_05726/Perspective120.lean` | §5 | `aCoeff120Nat`, `gfA120`, `gfA120_closed_form`, `omega120Prime`, `bCoeff120Int`, `bCoeff120Int_nonneg`, `gfB120`, `two_mul_X_sub_one_mul_gfB120`, `omega120DoublePrimeLevel` |
