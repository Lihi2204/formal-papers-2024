# Further Investigations on Weighted Value Sharing and Uniqueness of Meromorphic Functions (`arXiv:2403.17033v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Further Investigations on Weighted Value Sharing and Uniqueness of Meromorphic Functions*
- **Author(s)**: Sudip Saha, Amit Kumar Pal, Soumon Roy
- **Copyright**: Copyright © 2024 Sudip Saha, Amit Kumar Pal, Soumon Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.17033 (`arXiv:2403.17033v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory contains a complete, unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of `arXiv:2403.17033v1` by Sudip Saha, Amit Kumar Pal, and Soumon Roy. Zero custom axioms, open conjectures, or external megatheorems are assumed.

All definitions and theorems are formulated directly on genuine complex-analytic meromorphic functions `f, g : ℂ → ℂ` (`Meromorphic`) and Mathlib's Nevanlinna value-distribution theory (`ValueDistribution.characteristic`, `ValueDistribution.proximity`, `ValueDistribution.logCounting`, and `ValueDistribution.truncatedLogCounting`):

- **Meromorphic equality and algebraic identities**: Following Mathlib's representation of meromorphic functions on `ℂ` as functions `ℂ → ℂ` modulo discrete singular sets (`Filter.codiscrete ℂ`), non-constancy is expressed as `¬ ∃ c : ℂ, f =ᶠ[Filter.codiscrete ℂ] fun _ ↦ c` and meromorphic functional identities hold along `Filter.codiscrete ℂ`. Companion specializations in `MainResults.lean` (`theorem_A_meromorphicNF`, `theorem_B_meromorphicNF`, `theorem_C_meromorphicNF`, `theorem_2_1_meromorphicNF`, and `theorem_2_1_entire`) recover literal pointwise equality `f = g` for normal-form meromorphic functions (`MeromorphicNFOn · Set.univ`) and entire functions (`Differentiable ℂ`).
- **Counting-function radii**: Inequalities containing Nevanlinna error terms `S(r, f) + S(r, g)` (`IsSmallQuantity`, holding outside a subset of `(0, ∞)` of finite Lebesgue measure) are proved for all `r : ℝ`. Unshifted counting-function comparisons without error terms (`lemma_3_2`) use Mathlib's standard radius condition `1 ≤ r` (ensuring `0 ≤ Real.log r` on origin-multiplicity terms), accompanied by the exact pointwise divisor bound `valueDivisor_auxH_top_le` on `ℂ` and the filter form `lemma_3_2_eventually`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2403.17033v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Nevanlinna notation, CM/IM sharing, Definitions 1.1–1.6 | `Papers/arxiv-2403.17033/Defs.lean` | `IsSmallQuantity`, `valueDivisor`, `SharesCM`, `SharesIM`, `simpleLogCounting`, `reducedSimpleLogCounting`, `reducedLogCountingGe`, `logCountingWeightTwo`, `maxLogCountingWeightTwo`, `maxCharacteristic`, `reducedLargerLogCounting`, `equalSimpleLogCounting`, `reducedEqualMultLogCounting`, `reducedUnequalLogCounting`, `weightedPointSet`, `SharesWithWeight` |
| Analytic prerequisites: meromorphic rational-transcendental dichotomy & logarithmic derivative smallness | `Papers/arxiv-2403.17033/LogDerivSmall.lean` | `deriv_eventuallyEq_zero_iff_exists_const`, `exists_poly_div_or_isTranscendental`, `exists_volume_lt_top_proximity_logDeriv_sub_const`, `exists_volume_lt_top_proximity_logDeriv`, `exists_volume_lt_top_proximity_deriv_logDeriv` |
| Section 1 (Theorems A, B, C) & Section 2 (Theorem 2.1) | `Papers/arxiv-2403.17033/MainResults.lean` | `theorem_A`, `theorem_B`, `theorem_C`, `theorem_2_1`, `theorem_2_1_sharesCM`, `theorem_2_1_meromorphicNF`, `theorem_2_1_entire` |
| Section 3: Auxiliary function $H$, Lemma 3.1, Lemma 3.2 & Nevanlinna's Second Fundamental Theorem | `Papers/arxiv-2403.17033/Defs.lean`, `Papers/arxiv-2403.17033/Lemmas.lean` | `auxH`, `meromorphic_auxH`, `second_fundamental_theorem_four`, `second_fundamental_theorem_general_four`, `lemma_3_1`, `valueDivisor_auxH_top_le`, `lemma_3_2`, `lemma_3_2_eventually`, `lahiri_lemma_4`, `bound_of_auxH_not_zero` |
| Section 4: Proof of Theorem 2.1 ($H \not\equiv 0$ and $H \equiv 0$ Möbius subcases) | `Papers/arxiv-2403.17033/MoebiusSharing.lean`, `Papers/arxiv-2403.17033/MainResults.lean` | `exists_moebius_of_auxH_eq_zero`, `isBigO_characteristic_sub_of_moebius`, `valueDivisor_one_eq_zero_or_add_eq_of_moebius`, `theorem_2_1` |
| Concrete transcendental witnesses & weighted-sharing hierarchy | `Papers/arxiv-2403.17033/Witnesses.lean` | `witnessF₁`, `witnessF₂`, `witnessF₃`, `witnessG₄`, `witness_nonvanishing_auxH_weight_two`, `witness_reciprocal_branch`, `witness_harmonic_mean_branch`, `witness_linear_combination_branch` |
| Paper umbrella | `Papers/arxiv-2403.17033.lean` | Re-exports all six paper submodules |
