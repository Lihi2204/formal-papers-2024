# Multiple Subset Problem as an Encryption Scheme for Communication (`arXiv:2401.09221`)

Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Yair Zadok, Nadav Voloch, Noa Voloch-Bloch, and Maor Meir Hajaj, *"Multiple Subset Problem as an encryption scheme for communication"* (`arXiv:2401.09221`).

## Source & Attribution

- **Title**: *Multiple Subset Problem as an encryption scheme for communication*
- **Author(s)**: Yair Zadok, Nadav Voloch, Noa Voloch-Bloch, Maor Meir Hajaj
- **Copyright**: Copyright © 2024 Yair Zadok, Nadav Voloch, Noa Voloch-Bloch, Maor Meir Hajaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.09221 (`arXiv:2401.09221`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, complexity claims, probabilistic monotonicity properties, cryptographic scheme properties, dictionary protocol round-trip guarantees, and worked numerical examples in `arXiv:2401.09221`:

- **Upstream SSP recall, Horowitz–Sahni MITM & Equal Subset Sum (§1)**: Recalls `Cslib.Complexity.SubsetSum` and its `NP`-completeness (`ssp_npComplete`), formalizes the Horowitz–Sahni meet-in-the-middle subset-sum solver (`sortedSums`, `twoPointerSum`, `twoPointerSum_sortedSums_iff`, `isSingular_of_mitm`), defines Equal Subset Sum (`IsEqualSubsetSum`, `IsEqualSubsetSumFinset`), and proves its equivalence to two-set MISSP over a partition (`isEqualSubsetSum_iff_exists_split_missp`).
- **MISSP & verified solvers (Abstract, §2)**: Defines `MISSPInstance`, `IsNonemptySubsetSum` (nonempty subsets, matching Table 1 Set `B` having no solution), `IsCommonSubsetSum`, `MISSP`, the equal-size positive specialization `EqualSizePositiveMISSP`, and the singularity constraint `IsSingular`. Implements both the range-pruned sorted-list solver `solveMISSP` (discarding sums above the minimum row sum, with `mem_solveMISSP_iff` and `isSingular_iff_solveMISSP_eq_singleton`) and a radix-2 bucketed trie solver `NatTrie` (`mem_natTrie_commonSubsetSumsList_iff`, `isSingular_of_natTrie`) for kernel-checked uniqueness on larger grids.
- **Turing-machine `NP`-completeness (Abstract, §2–§3)**: Proves `MISSP` (`missp_npComplete`) and `EqualSizePositiveMISSP` (`equalSizePositiveMISSP_npComplete`) are `NP`-complete in `Cslib.Complexity` via polynomial-time mask verifiers and polynomial-time many-one reductions from `Cslib.Complexity.SubsetSum`.
- **Probabilistic monotonicity (§2)**: Proves that for any entry distribution `μ : PMF ℕ`, the probability that `n` i.i.d. sets of size `m` share a common nonempty subset sum is non-increasing in `n ≥ 1` (`misspExistenceProb_antitone_sets`) and non-decreasing in `m` (`misspExistenceProb_monotone_items`), with strict decrease verified on uniform `d`-digit distributions (`misspExistenceProb_uniformDigit_strict_sets`).
- **Encryption scheme, key equivalence & dictionary protocol (§3–§4)**: Proves fixed-width base-`b` digit encoding bijections, order-invariance of sets-first vs. items-first 2D decomposition (`decomposeSetsFirst_eq_decomposeItemsFirst`), equivalence of the key pairs `(n, d)`, `(m, d)`, and `(n, m)` (`keyPair_equivalence`, `decryptWith_keyPair_eq`), grid serialization round-trip (`decryptCiphertext_serializeGrid`), plaintext range bounds (`plaintext_range_of_digitGrid`), non-injectivity (`not_injective_commonSubsetSums`, `not_injective_decryptCiphertext`), constructive singular encryption (`isSingular_constructSingularGrid`, `decryptCiphertext_encryptPlaintext`), an instantiation of `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` (`misspEncScheme`), and round-trip correctness of the §4 dictionary protocol (`decryptMessage_encryptMessage`).
- **Worked examples (Table 1, Figs. 1–2, Tables 2–3)**: Formally verifies every numerical example in the paper, including exact uniqueness of solutions for Table 1 (`A`, `B`, `C`), Fig. 1–2 (`112`), Table 2 (`26931`), and Table 3 (`2942`).

The .NET desktop UI and Oracle VirtualBox deployment architecture described qualitatively in §4 (Figs. 3–4) are software-engineering implementation details outside the scope of mathematical formalization.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2401_09221/Defs.lean` | Upstream SSP recall, ESS bridge, MISSP definitions, singularity, verified range-pruned solver `solveMISSP`, Horowitz–Sahni MITM solver, and `NatTrie` verifier |
| `Papers/arxiv_2401_09221/NPCompleteness.lean` | Binary encoding `encMISSP`, polynomial-time verifiers, reductions from `SubsetSum`, `NP`-completeness of `MISSP` and `EqualSizePositiveMISSP` |
| `Papers/arxiv_2401_09221/Monotonicity.lean` | `iidGridPMF`, `misspExistenceProb`, antitonicity in `n ≥ 1`, monotonicity in `m`, strict decrease on `uniformDigitPMF` |
| `Papers/arxiv_2401_09221/Encryption.lean` | Base-`b` digits, chunking associativity, decomposition order-invariance, key-pair equivalence, constructive singular encryption, `Cslib` `EncScheme`, §4 `Dictionary` protocol |
| `Papers/arxiv_2401_09221/Examples.lean` | Full verification of Table 1 (`A`, `B`, `C`), Figs. 1–2, Table 2, and Table 3 |
| `Papers/arxiv_2401_09221.lean` | Public re-export umbrella for the package |

## Source-to-Lean Correspondence

| Paper Location | Mathematical Claim / Construction | Lean Declaration(s) |
| :--- | :--- | :--- |
| §1 (`paper.md:19`) | Classic SSP and its NP-completeness | `SSPInstance`, `SSP`, `ssp_npComplete` |
| §1 (`paper.md:21`) | Horowitz–Sahni meet-in-the-middle subset-sum solver [4] | `sortedSums`, `twoPointerSum`, `twoPointerSum_sortedSums_iff`, `isSingular_of_mitm` |
| §1 (`paper.md:23`) | Equal Subset Sum (ESS) and relation to MISSP | `IsEqualSubsetSum`, `IsEqualSubsetSumFinset`, `isEqualSubsetSum_iff_exists_split_missp` |
| Abstract, §2 (`paper.md:10,39`) | MISSP definition, range-pruned solver & trie verifier | `MISSPInstance`, `IsCommonSubsetSum`, `MISSP`, `solveMISSP`, `mem_solveMISSP_iff`, `isSingular_of_natTrie` |
| Abstract, §2 (`paper.md:10`) | MISSP is NP-complete (general & equal-size positive) | `missp_npComplete`, `equalSizePositiveMISSP_npComplete` |
| §2 (`paper.md:44`), Table 1 (`paper.md:54–71`) | Non-injectivity; Table 1 Sets `A` (`49`), `B` (`None`), `C` (`10; 21`) | `not_injective_commonSubsetSums`, `table1A_isSingular`, `table1B_not_mem_MISSP`, `table1C_commonSubsetSums` |
| §2 (`paper.md:46`) | Probability of a solution decreases in `n` and increases in `m` | `misspExistenceProb_antitone_sets`, `misspExistenceProb_monotone_items`, `misspExistenceProb_uniformDigit_strict_sets` |
| §3 (`paper.md:75,82`), Figs. 1–2 | 3-stage decryption & reverse serialization for `C = 5549...1565` (`112`) | `fig1_stage1`, `fig1_decompose`, `fig1_isSingular`, `fig1_decrypt`, `fig2_serialize` |
| §3 (`paper.md:78`) | Key-pair equivalence across `(n, d)`, `(m, d)`, `(n, m)` from `\|C\| = n m d` | `MISSPKey`, `keyPair_equivalence`, `decryptWith_keyPair_eq` |
| §3 (`paper.md:78`) | Order-invariance of sets-first vs. items-first decomposition | `decomposeSetsFirst_eq_decomposeItemsFirst` |
| §3 (`paper.md:73–82`) | Singularity constraint, plaintext bounds, constructive encryption & `EncScheme` | `IsSingular`, `decryptCiphertext_serializeGrid`, `plaintext_range_of_digitGrid`, `isSingular_constructSingularGrid`, `decryptCiphertext_encryptPlaintext`, `misspEncScheme` |
| §4 (`paper.md:106–116`), Fig. 4 | Dictionary-based sign/message encryption & decryption protocol | `Sign`, `Dictionary`, `Dictionary.decodeSign_encodeSign`, `encryptMessage`, `decryptMessage`, `decryptMessage_encryptMessage` |
| §4 Table 2 (`paper.md:130–141`) | 176-digit ciphertext `(n=4, m=11, d=4)` decrypting uniquely to `26931` | `table2_decompose`, `table2_witness_26931`, `table2_isSingular`, `table2_decrypt`, `table2_dedup_no_26931` |
| §4 Table 3 (`paper.md:143–154`) | 108-digit ciphertext `(n=4, m=9, d=3)` decrypting uniquely to `2942` | `table3_decompose`, `table3_witness_2942`, `table3_isSingular`, `table3_decrypt` |

## Formalization Notes

1. **Multiset/list multiplicity in Table 2 (`paper.md:137`, `arXiv:2401.09221`)**: Row `A₃` lists `3931` twice and the printed summation `2218 + 1685 + 2583 + 6929 + 5654 + 3931 + 3931 = 26931` uses both occurrences. As proved under standard Lean axioms in `Papers.arxiv_2401_09221.table2_dedup_no_26931`, deduplicating `3931` eliminates `26931` from the subset sums of `A₃`. Each row is therefore formalized as a `List ℕ` with sub-multiset semantics (matching `Cslib.Complexity.SubsetSumInstance.numbers`).
2. **Parameter convention in §3 (`paper.md:78`, `arXiv:2401.09221`)**: Throughout §2 (`paper.md:46`), §3 (`paper.md:73–75`), Fig. 1, and Tables 2–3, `n` is the number of sets, `m` is the number of items per set, and `d` is the number of digits per item. A trailing clause in §3 (`paper.md:78`) swaps these three verbal labels while quoting the symmetric product `|C| = m n d`; the formalization follows the paper's primary `(n, m, d)` convention throughout (verified across Fig. 1, Table 2, and Table 3).
3. **Table 3 row `A₄` (`paper.md:145–151`, `arXiv:2401.09221`)**: The extracted table body omits the cells of row `A₄`, while the 108-digit ciphertext string `C` in the caption is complete (`4 × 9 × 3 = 108` digits). Decoding `C` directly produces `A₄ = [711, 109, 183, 474, 250, 893, 534, 771, 926]`, which has the subset `711 + 534 + 771 + 926 = 2942` and yields `2942` as the unique common nonempty subset sum across all four rows (`Papers.arxiv_2401_09221.table3_decompose`, `table3_witness_2942`, `table3_isSingular`).
