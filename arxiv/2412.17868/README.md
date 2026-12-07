# Monochromatic Translated Product and Answering Sahasrabudhe's Conjecture (`arXiv:2412.17868v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sayan Goswami, *Monochromatic Translated Product and Answering Sahasrabudhe's Conjecture* (`Sayan__1_.tex`, `arXiv:2412.17868v3`, published in *Advances in Combinatorics*, 2026:2, 6 pp., DOI `10.19086/aic.2026.2`).

## Formalization Notes

- **Positive integers (`ℕ+`)**: Throughout the source paper, $\mathbb{N}$ denotes the positive integers $\{1, 2, 3, \dots\}$ (as seen in $n \mapsto 2^n$, $a \bmod y$ over $\{0, 1, \dots, y - 1\}$, $F \subseteq \{2, 3, \dots\}$ with $y = x_1$, $y_n = y z_n$ with $y^{-1} A' \subseteq \mathbb{N}$, and the nontriviality of $\{a, b, ab, a(b+1)\}$). The formalization uses Lean's canonical positive-integer type `ℕ+` and also provides `ℕ`-indexed corollaries (`exists_mono_translatedProduct_nat`, `exists_mono_hindmanQuotient_nat`, `exists_mono_sahasrabudheTriple_nat`) with explicit positivity hypotheses `0 < a ∧ 0 < b` (paired with `isMonochromatic_translatedProduct_zero` showing why $0$ must be excluded).
- **Clarification of Lemma 2 (`\label{2}`, `Sayan__1_.tex:166-194`)**: The compiled statement in `Sayan__1_.tex:166-168` prints $y^{-1}A' \subseteq \mathbb{N}$, whereas its proof (`Sayan__1_.tex:170-194`) constructs a monochromatic-residue subsequence modulo $y$ and disjoint $y$-term block sums $A' = FS(\langle y_n \rangle) \subseteq A$ with $y_n = y z_n$ and $FS(\langle z_n \rangle) = y^{-1}A'$, and Theorem 1 (`Sayan__1_.tex:228-255`) applies Lemma 2 to obtain an $IP$-subset $C_k \subseteq y_k^{-1}((-y_k + D_{k-1}) \cap D_{k-1})$ (and writes $D_n = y_n^{-1}((-y_n + D_{n-1}) \cap D_{n-1}) \cap A_{i_n}$ at `Sayan__1_.tex:236, 253`). `exists_isIPSet_subset_fs_mul`, `exists_isIPSet_subset_dvd`, and `isIPSet_leftPreimageSet` formalize this full conclusion.
- **Canonical carriers reused**: `ℕ+`, `Hindman.FS`, `Hindman.FS_partition_regular` (`Mathlib`), `Set.IsIPSet`, `Set.IsIPrSet` (`PaperLib.Combinatorics.IPSet.Basic`), `Set.leftPreimageSet`, and `Set.leftAddPreimageSet` (`PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet`).

## Source & Attribution

- **Title**: *Monochromatic Translated Product and Answering Sahasrabudhe's Conjecture*
- **Author(s)**: Sayan Goswami
- **Copyright**: Copyright © 2026 Sayan Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17868 (`arXiv:2412.17868v3`); Advances in Combinatorics, 2026:2, 6pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2412_17868.lean` — Top-level export of all modules in `Papers.arxiv_2412_17868`.
- `Papers/arxiv_2412_17868/Defs.lean` — Monochromaticity (`IsMonochromatic`), weak partition regularity (`IsWeaklyPartitionRegular`, finite-cover and finite-partition characterizations), translated-product configurations `{a, b, a * b, a * (b + 1)}`, Hindman quotient configurations `{x, y, x + y, y / x}` for `x ∣ y`, Sahasrabudhe triples `{a, b, a * (b + 1)}`, `SahasrabudheConjecture`, and carrier bridges linking `ℕ+` operations to `Set.IsIPSet`, `Set.IsIPrSet`, `Set.leftAddPreimageSet`, and `Set.leftPreimageSet` (`Definition 1`).
- `Papers/arxiv_2412_17868/IPLemmas.lean` — Section 2 technical lemmas: Hindman's partition regularity on `IP`-sets (Lemma 1), modular subsequence and `y`-term block-sum divisibility extraction yielding `A' = FS(y * z) ⊆ A` with `y⁻¹ A' = FS(z)` (Lemma 2), and additive shift intersection `(-y + A) ∩ A` (Lemma 3).
- `Papers/arxiv_2412_17868/TranslatedProduct.lean` — Iterative `IP`-chain descent and Theorem 1 in `ℕ+`, positive `ℕ`, finite-cover, finite-partition, and symmetric `{a, b, a * b, (a + 1) * b}` forms; quotient-Hindman `{x, y, x + y, y / x}` theorems on `ℕ+`, `ℕ`, and `ℚ`; disproof of Sahasrabudhe's 2017 conjecture (`not_sahasrabudheConjecture`); multiplicative and additive Schur corollaries; and intended-domain non-vacuity and sharpness witnesses.
