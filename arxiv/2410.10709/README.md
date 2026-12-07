# Finding an Isomorphism between the Riordan Group and a Subgroup of the Double Riordan Group

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All definitions, lemmas, theorems, and corollaries in Sections 1 and 2 of `arXiv:2410.10709v1` are formalized without substantive mathematical divergence. Two minor implicit conventions are made explicit in the Lean statements:

- **Theorem 7 (Generalized Monomorphism Theorem)**: The formalization takes `k` to be a positive integer (`[NeZero k]`, i.e., `k ≥ 1`), matching the paper's proof using `k` multiplier functions, `z^(k-1)`, and `k`-th roots (where the prose statement writes "nonnegative integer").
- **Commutative-ring generalization**: Results are stated over arbitrary commutative rings `R` rather than restricted to fields, adding `[Nontrivial R]` where distinctness of subgroup copies is established and `[Invertible (2 : R)]` or `[Invertible (k : R)]` where formal power-series root extraction is invoked (all automatic over fields of appropriate characteristic).

## Source & Attribution

- **Title**: *Finding an Isomorphism between the Riordan Group and a Subgroup of the Double Riordan Group*
- **Author(s)**: Shakuan Frankson
- **Copyright**: Copyright © 2024 Shakuan Frankson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10709 (`arXiv:2410.10709v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization targets `arXiv:2410.10709v1` (`main.tex`) and is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) via the root export module `Papers.arxiv_2410_10709` ([`Papers/arxiv_2410_10709.lean`](Papers/arxiv_2410_10709/)).

- **Formalized**: All mathematical definitions, constructions, intermediate lemmas, propositions, theorems, and corollaries in Sections 1 and 2 (`Definitions 1–6`, `Lemmas 1–2`, `Theorems 1–7`, `Corollary 1`, unnumbered identity/inverse/checkerboard/type-2 statements, formal-root correspondences, and concrete witnesses over `ℤ` and `ℚ`). Every result is stated over arbitrary commutative rings `R` (with `[Nontrivial R]` for distinctness of subgroup copies, `[Field F]` specializations where relevant, `[Invertible (2 : R)]` / `[Invertible (k : R)]` for formal power-series root extraction, and positive integer `[NeZero k]` matching the paper's `k`-Riordan group definition with `k` multiplier functions).
- **Reusable mathematical infrastructure**: Paper-independent carriers and textbook prerequisites for aerated formal power series (`contract`, `slice`, `IsModSupported`, `aeratedShift`), formal `k`-th roots (`posNthRoot`), `k`-multiple Riordan arrays, and their root-free group structure (`MultipleRiordanArray`, `DoubleRiordanArray`, `TripleRiordanArray`, `checkerboardEmb`, `appellSubgroup`) are placed in `PaperLib`.
- **Remaining sections**: Section 3 (*Conclusion*) states two informal open directions for future work and contains no formal definitions or claims.

## Module Mapping

| Source Section / Scope | Lean Module | Key Formalized Contents |
|:--- |:--- |:--- |
| Aerated formal power series, contractions & slices | `PaperLib.RingTheory.PowerSeries.Aerated` | `PowerSeries.contract`, `PowerSeries.slice`, `PowerSeries.IsModSupported`, `PowerSeries.aeratedShift`, expansion/contraction & substitution laws |
| Formal `k`-th roots of power series | `PaperLib.RingTheory.PowerSeries.NthRoot` | `PowerSeries.eq_of_pow_eq_of_constantCoeff`, `PowerSeries.posNthRoot`, `posNthRoot_pow`, `posNthRoot_two_eq_posSqrt`, `expand_posNthRoot` |
| Multiple, double & triple Riordan arrays | `PaperLib.Combinatorics.Riordan.MultipleArray` | `Combinatorics.MultipleRiordanArray`, `DoubleRiordanArray`, `TripleRiordanArray`, `colGen`, `toMatrix`, FTMRA/FTDRA (`ltMulVec_toMatrix*`, `sqrtRatio`), `exists_root_prodF` |
| Multiple Riordan group & subgroups | `PaperLib.Combinatorics.Riordan.MultipleGroup` | `MultipleRiordanArray.{instOne, instMul, instInv, instGroup}`, formal-root mul/inv rules, `oneEquivRiordan`, `checkerboardEmb`, `DoubleRiordanArray.appellSubgroup` (`appellSubgroup_normal`) |
| Section 1 (Defs 1–4, Thms 1–4) & Section 2 intro | `Papers.arxiv_2410_10709.DoubleRiordan` | `ogf`, `coeffExtract`, `IsRiordanMatrix`, `ftra_iff`, `riordan_mul_eq`, `riordan_inv_eq`, `doubleRiordan_col_even`, `doubleRiordan_col_odd`, `doubleRiordan_eq_aerated_checkerboard_of_f_eq`, `ftdra_even_iff`, `ftdra_odd_iff`, `doubleRiordan_exists_sqrt_prodF`, `doubleRiordan_mul_root_eq`, `doubleRiordan_inv_root_eq`, `checkerboardPsi`, `checkerboardEquivRange` |
| Section 2.1 (Lemma 1, Def 5, Thm 5, type-2 `ψ`, Cor 1) | `Papers.arxiv_2410_10709.DoubleRiordanMonomorphism` | `aeratedLiftG`, `aeratedLiftF`, `type1AlmostAppellSubgroup`, `not_normal_type1AlmostAppellSubgroup`, `doubleAppellSubgroup_le_type1AlmostAppellSubgroup`, `hbar_sq_eq_expand_inv_f`, `phi`, `riordanEquivType1AlmostAppell`, `psiType2`, `type2AlmostAppellSubgroup`, `riordanEquivType2AlmostAppell`, `at_least_two_copies_of_riordan_in_doubleRiordan`, `phiKAt`, `phiK`, `phiK_rearrange`, `exists_k_copies_of_riordan_in_multipleRiordan` |
| Section 2.1 (Lemma 2, Def 6, Thm 6, Thm 7) | `Papers.arxiv_2410_10709.GeneralizedMonomorphism` | `liftSuccG`, `liftSuccF`, `insertXFin`, `multipleRiordanOfFamily`, `doubleRiordanOfPair`, `almostAppellSubgroup`, `tripleAlmostAppellSubgroup`, `type{1,2,3}TripleAlmostAppellSubgroup`, `chiK`, `multipleRiordanEquivAlmostAppell`, `generalized_monomorphism`, `chiAt`, `chi`, `doubleRiordanEquivTripleAlmostAppell`, `chiK_root_mul_identities`, `exists_chiK_roots_prodF` |
