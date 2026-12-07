# Simultaneous Diophantine Approximation with a Divisibility Condition (`arXiv:2402.08850`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: Simultaneous Diophantine approximation with a divisibility condition
- **Author**: Bernard de Mathan
- **Journal**: Journal de Théorie des Nombres de Bordeaux (2025-03-31)
- **Identifiers**: `arXiv:2402.08850v1` (<https://arxiv.org/abs/2402.08850>), DOI `10.5802/jtnb.1303` (<https://doi.org/10.5802/jtnb.1303>)
- **Source copyright & license**: Original paper copyright (c) 2025 the author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (full legal text: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5 of CC BY 4.0).
- **Adaptation & non-endorsement notice**: This Lean 4 formalization is an AI-generated adaptation translating the paper's definitions, lemmas, propositions, theorems, and proofs into Lean 4. No endorsement by the original author is implied.

## Scope

This formalization covers all definitions, remarks, propositions, lemmas, theorems, and corollaries in `main.tex` (Sections 1–4):

- Littlewood conditions `(L)`, `(LB)`, `(Ldiv)`, `(Ldiv2)`, their implication hierarchy, rational/Markov-constant characterizations, asymmetry of `(Ldiv2)`, simultaneous bad approximability `(Bad2)`, the pair Lagrange constant `c(α, β)`, recurrent infinite words, and almost-sure recurrence under product uniform measure on finite alphabets (Sections 1 & 4).
- Simultaneous approximation sequences `(1.1)–(1.4)` and bounded-height three-term recurrences `(1.5)–(1.7)`: Proposition 1.1 and Lemma 1.2 (Section 1).
- Recurrent-word divisibility approximation: Lemmas 2.1, 2.2, and 2.3, Theorem 1.3 (`(1.8)` and `(Ldiv2)`), equation `(1.9)`, and Corollary 1.4 (`(1.10)` and `lim_{D → ∞} c(D α, D β) = 0`) (Sections 1 & 2).
- Effective cubic-field divisibility approximation via $p$-adic unit congruences and Peck's method: the multiplicative function `ψ(D) = D ∏_{p ∣ D} (p^6 - 1)`, Lemmas 3.1 and 3.2, Theorem 1.5(a) (`(1.13)`), Theorem 1.5(b) (`(1.14)`), and the unified `(Ldiv2)` corollary for every real-embedded cubic basis (Sections 1 & 3).
- $p$-adic liminf consequences of Theorem 1.5: Bugeaud's inequality `(1.7)[4]` in the unique-real-embedding case, the de Mathan–Teulié inequality in the totally real case, Bugeaud's `(1.10)` bound for arbitrary cubic bases, and concrete intended-domain cubic field witnesses `ℚ(∛2)` (with explicit Pisot trace recurrence) and `ℚ[X] / (X^3 - 3 X - 1)`.

All declarations live in `namespace Papers.arxiv_2402_08850` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_08850/Conditions.lean` | Sections 1 & 4 | `SatisfiesLittlewood`, `SatisfiesLittlewoodBounded`, `SatisfiesLittlewoodDiv`, `SatisfiesLittlewoodDiv2`, `satisfiesLittlewoodDiv2_of_coprime_s`, `satisfiesLittlewoodDiv2_of_not_badlyApproximable`, `satisfiesLittlewoodDiv2_ratCast_iff`, `IsSimultaneouslyBadlyApproximable`, `pairLagrangeConstant`, `IsPrefixRecurrent`, `ae_isPrefixRecurrent_uniform` |
| `Papers/arxiv_2402_08850/ApproximationSequences.lean` | Sections 1 & 2 | `HasApproxErrorBound`, `HasBoundedRatio`, `HasGeometricGrowth`, `HasNonzeroTripleDet`, `SatisfiesThreeTermRecurrence`, `exists_bound_abs_tripleDet`, `exists_seq_of_isSimultaneouslyBadlyApproximable` (Prop. 1.1), `isSimultaneouslyBadlyApproximable_of_seq` (Prop. 1.1 converse), `exists_boundedHeight_recurrence_of_seq` (Lemma 1.2) |
| `Papers/arxiv_2402_08850/RecurrentWords.lean` | Sections 1 & 2 | `detX`, `detY`, `detZ`, `lemma_2_1_bounds`, `lemma_2_1_ne_zero`, `lemma_2_2_ratio_eq`, `lemma_2_2_growth`, `lemma_2_3_gcd_dvd`, `theorem_1_3`, `theorem_1_3_exists`, `theorem_1_3_of_isRecurrentOneSided`, `frequently_mul_max_distInt_le_of_recurrent`, `corollary_1_4` |
| `Papers/arxiv_2402_08850/PadicTraces.lean` | Sections 1 & 3 | `psi`, `psi_prime_pow`, `psi_coprime_mul`, `psi_mul_le`, `norm_one_add_pow_prime_sub_one_le`, `norm_one_add_pow_prime_pow_sub_one_le`, `norm_pow_psi_primePow_sub_one_lt` (Lemma 3.1), `dvd_trace_mul_pow_psi` (Lemma 3.2) |
| `Papers/arxiv_2402_08850/CubicBasis.lean` | Section 3 | `exists_cubic_trace_zero_multiplier`, `isSimultaneouslyBadlyApproximable_of_cubic_basis`, `cubic_nrRealPlaces_one_or_three`, `exists_uniqueReal_cubic_unit_and_embedding`, `exists_totallyReal_cubic_units_and_embeddings` |
| `Papers/arxiv_2402_08850/CubicEffective.lean` | Sections 1 & 3 | `theorem_1_5_a`, `theorem_1_5_b`, `satisfiesLittlewoodDiv2_of_cubic_basis` |
| `Papers/arxiv_2402_08850/PadicConsequences.lean` | Section 1 | `frequently_bugeaud_padic_uniqueReal`, `bugeaud_padic_liminf_uniqueReal`, `frequently_demathan_teulie_padic_totallyReal`, `demathan_teulie_padic_liminf_totallyReal`, `corollary_1_4_of_cubic_basis`, `witness_uniqueReal_cubic_and_recurrent`, `witness_totallyReal_cubic` |
| `Papers/arxiv_2402_08850.lean` | All | Public root export module |
