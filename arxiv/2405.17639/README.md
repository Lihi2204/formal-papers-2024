# Formalization of arXiv:2405.17639v2 — *Some new Bollobás-type inequalities*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Erfei Yue, *Some new Bollobás-type inequalities*, *Discrete Mathematics* (2026), DOI: `10.1016/j.disc.2025.114948` ([arXiv:2405.17639v2](https://arxiv.org/abs/2405.17639))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv_2405_17639.lean` (`Papers.arxiv_2405_17639`)
- **`PaperLib` reused foundations**:
  - `PaperLib.Combinatorics.FormalizedPaper.SetPair` (`Finset.IsCrossDisjointPairs`, `Numbering.SeparatesPair`, `Numbering.separatingFinset`, `Numbering.card_separatingFinset_mul_choose`, Bollobás's set-pairs inequality, LYM deduction, and powerset-slice sharpness)
  - `PaperLib.Combinatorics.SetFamily.SkewTwoFamilies` (`Finset.IsSkewCrossDisjointPairs`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *Some new Bollob\'as-type inequalities*
- **Author(s)**: Erfei Yue
- **Source**: [https://arxiv.org/abs/2405.17639](https://arxiv.org/abs/2405.17639) (latest arXiv record: [`arXiv:2405.17639v2`](https://arxiv.org/abs/2405.17639v2), 2024-06-29)
- **Copyright**: Copyright © 2024 Erfei Yue (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2405_17639.lean` and `Papers/arxiv_2405_17639/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Overview & Highlights

1. **Ordered Skew Systems, Sentinel Separation & Strengthened Skew Bound (`OrderedSetPair.lean`)**:
   - Formalizes the diagonal characterization `Finset.isCrossDisjointPairs_iff_disjoint_iff` (`Disjoint (A i) (B j) ↔ i = j`) and preordered skew systems `Finset.IsOrderedCrossDisjointPairs`, together with strict-monotone index pullback, embedding pushforward, and the linear-order bridge to `Finset.IsSkewCrossDisjointPairs`.
   - Formalizes sentinel separation `Numbering.SentinelSeparates` on `Option X` (`f (some x) < f none < f (some y)`), pairwise disjointness of `Numbering.sentinelSeparatingFinset`, and the exact factorial-binomial enumeration `#(sentinelSeparatingFinset A B) * ((1 + #A + #B) * (#A + #B).choose #A) = (Fintype.card (Option X))!`.
   - Proves the strengthened nonuniform skew inequality `∑ i, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1`, deduces the Hegedűs–Frankl inequality `≤ 1 + n`, exhibits simultaneous sharpness on `Fin 2`, and proves the AM-GM partition product bound `∏ k : Fin r, (1 + #(X k)) ≤ (1 + (n : ℝ) / r) ^ r`.
2. **Partite Uniform & Nonuniform Skew Bollobás Inequalities (`PartiteSkew.lean`)**:
   - Proves Alon's 1985 $r$-partite uniform skew Bollobás bound `m ≤ ∏ k : Fin r, (a k + b k).choose (a k)` and Frankl's 1982 uniform skew bound `m ≤ (a + b).choose a` completely under standard Lean axioms via upper-triangular evaluation in `MvPolynomial (Σ k : κ, Fin (a k)) ℚ` and block-degree monomial enumeration.
   - Proves the nonuniform $r$-partite skew Bollobás inequalities via block-wise sentinel permutations on `∀ k : κ, Numbering (Option ↥(X k))`, establishing both `≤ ∏ k, (1 + #(X k))` and `≤ (1 + (n : ℝ) / r) ^ r`, along with the `r = 1` specialization.
   - Formalizes Section 2's cardinality-descending complementary construction (`Fin (2 ^ n)`) proving tightness of `∏ k, (1 + #(X k))` for every partition and `(1 + (n : ℝ) / r) ^ r` for equipartitions, plus multi-block non-symmetric skew witnesses on `Fin 4` and `Fin 6`.
3. **Hybrid Separation, Partite Symmetric Inequalities & Partite LYM Variations (`PartiteSymmetric.lean`)**:
   - Proves Lemma 3.1 via hybrid block permutations on `Numbering ↥(X l) × ∀ k : ↥(Finset.univ.erase l), Numbering (Option ↥(X k.1))`, bounding the inverse-binomial sum by `(∏ k, (1 + #(X k))) / (1 + #(X l))`.
   - Deduces the sharp 2-partition symmetric Bollobás inequality `≤ min(1 + #X₁, 1 + #X₂) ≤ 1 + ⌊n / 2⌋`, proves tightness `= 1 + ⌊n / 2⌋` for every `n : ℕ` via complementary `⌊n / 2⌋`-subsets, and proves the general $r$-partition symmetric Bollobás bound `≤ (∏ k, (1 + #(X k))) ^ ((r - 1) / r) ≤ (1 + (n : ℝ) / r) ^ (r - 1)` with its `r = 2` specialization `≤ 1 + n / 2`.
   - Formalizes the antichain-to-Bollobás equivalence `IsCrossDisjointPairs F (fun i ↦ (F i)ᶜ) ↔ Pairwise fun i j ↦ ¬ F i ⊆ F j`, the classical LYM inequality, and the 2-partition and $r$-partition LYM corollaries in both `Finset` and `Fin m`-indexed forms, with a joint `r = 3, n = 6` intended-domain witness.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Def. 1.1 (`dingyi`, lines 93–103) | `OrderedSetPair.lean` | `Finset.isCrossDisjointPairs_iff_disjoint_iff`, `Finset.IsOrderedCrossDisjointPairs`, `Finset.IsOrderedCrossDisjointPairs.isSkewCrossDisjointPairs` |
| Sec. 1, Thm. 1.2 (`\label{Th:Bollobas}`, lines 108–113) & Cor. 1.3 (`\label{Th:uniform}`, lines 118–121) | `OrderedSetPair.lean` | `Finset.sum_inv_choose_add_le_one_fin`, `Finset.le_choose_add_of_isCrossDisjointPairs_fin` |
| Sec. 1, Frankl uniform skew bound (lines 126–127) | `PartiteSkew.lean` | `Finset.card_le_choose_add_of_isOrderedCrossDisjointPairs`, `Finset.le_choose_add_of_isOrderedCrossDisjointPairs_fin` |
| Sec. 1, Thm. 1.4 (`\label{Th:Hegedus}`, lines 132–137) | `OrderedSetPair.lean` | `Finset.sum_inv_choose_add_le_one_add_card_of_isSkewCrossDisjointPairs`, `Finset.sum_inv_choose_add_le_one_add_fin` |
| Sec. 1 & 2, Thm. 1.5 (`\label{Th:1}`, lines 141–146, 226–270) | `OrderedSetPair.lean` | `Numbering.SentinelSeparates`, `Numbering.card_sentinelSeparatingFinset_mul_choose`, `Finset.sum_inv_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs`, `Finset.sum_inv_one_add_mul_choose_le_one_fin` |
| Sec. 1, Thm. 1.6 (`\label{Th:Sets}`, Alon 1985, lines 157–167) | `PartiteSkew.lean` | `Finset.card_le_prod_choose_add_of_isOrderedCrossDisjointPairs`, `Finset.le_prod_choose_add_of_isOrderedCrossDisjointPairs_fin` |
| Sec. 1 & 2, Thm. 1.7 (`\label{Th:skew}`, lines 171–182, 276–316) | `PartiteSkew.lean` | `Finset.sum_inv_prod_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs`, `Finset.sum_inv_prod_choose_add_le_prod_one_add_card_fin`, `Finset.sum_inv_prod_choose_add_le_prod_and_one_add_div_pow_fin`, `Finset.sum_inv_prod_choose_add_le_one_add_div_pow_fin`, `Finset.sum_inv_prod_choose_add_le_one_add_fin_one` |
| Sec. 2, Ex. 1 (`lizi`, lines 320–334) | `PartiteSkew.lean` | `Finset.exists_isOrderedCrossDisjointPairs_eq_prod_one_add_card`, `Finset.exists_isOrderedCrossDisjointPairs_eq_one_add_div_pow` |
| Sec. 3, Lem. 3.1 (`\label{L1}`, lines 343–422) | `PartiteSymmetric.lean` | `Finset.sum_inv_prod_choose_add_le_div_one_add_card_of_isCrossDisjointPairs`, `Finset.sum_inv_prod_choose_add_le_div_one_add_card_fin` |
| Sec. 1 & 3, Thm. 1.8 (`\label{Th:2}`, lines 188–195, 424–429) & Ex. 2 (`lizi`, lines 431–437) | `PartiteSymmetric.lean` | `Finset.sum_inv_mul_choose_add_le_min_one_add_card_fin`, `Finset.sum_inv_mul_choose_add_le_one_add_div_two_fin`, `Finset.exists_isCrossDisjointPairs_eq_one_add_div_two` |
| Sec. 1 & 3, Thm. 1.9 (`\label{Th:sym}`, lines 197–211, 439–444) | `PartiteSymmetric.lean` | `Finset.sum_inv_prod_choose_add_le_rpow_prod_one_add_card_fin`, `Finset.sum_inv_prod_choose_add_le_one_add_div_pow_sub_one_fin`, `Finset.sum_inv_mul_choose_add_le_one_add_half_fin` |
| Sec. 3, Thm. 3.2 (LYM) & Cors. 3.3–3.4 (lines 446–475) | `PartiteSymmetric.lean` | `Finset.isCrossDisjointPairs_compl_iff`, `Finset.sum_inv_choose_le_one_of_isAntichain_fin`, `Finset.sum_inv_mul_choose_le_one_add_div_two_of_isAntichain_fin`, `Finset.sum_inv_prod_choose_le_one_add_div_pow_sub_one_of_isAntichain_fin` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2405_17639/OrderedSetPair.lean` | 730 |
| `Papers/arxiv_2405_17639/PartiteSkew.lean` | 997 |
| `Papers/arxiv_2405_17639/PartiteSymmetric.lean` | 843 |
| `Papers/arxiv_2405_17639.lean` | 91 |
| **Total (`Papers/arxiv-2405.17639*`)** | **2,661** |
