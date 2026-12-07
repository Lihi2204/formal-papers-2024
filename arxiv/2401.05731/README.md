# On Gröbner-Shirshov Bases for Markov Semirings (`arXiv:2401.05731`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Xiaohui Niu,
Wenxi Li, and Zhongzhi Wang, *On Grobner-Shirshov bases for Markov semirings*
(`arXiv:2401.05731`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using canonical Mathlib carriers (`MvPolynomial`, `Finsupp`,
`RingCon`, `Colex`, `Module.Basis`).

## Source & Attribution

- **Title**: *On Grobner-Shirshov bases for Markov semirings*
- **Author(s)**: Xiaohui Niu, Wenxi Li, Zhongzhi Wang
- **Copyright**: Copyright © 2024 Xiaohui Niu, Wenxi Li, Zhongzhi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05731 (`arXiv:2401.05731v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2401_05731` and are re-exported by
[`Papers/arxiv_2401_05731.lean`](Papers/arxiv_2401_05731/):

- [`SemiringAlgebra.lean`](Papers/arxiv_2401_05731/SemiringAlgebra.lean) — Free commutative semiring `Rig[X]`, semiring
  algebra `k Rig[X]`, ideal `Id(R)`, congruence-to-ideal equivalence, and admissible monomial
  orders.
- [`CompositionDiamond.lean`](Papers/arxiv_2401_05731/CompositionDiamond.lean) — Compositions, Gröbner-Shirshov bases,
  reduced bases, Lemma 2.1 (Composition-Diamond lemma for commutative semirings; Bokut–Chen–Mo
  2013), and existence/uniqueness of reduced Gröbner-Shirshov bases.
- [`MonomialOrder.lean`](Papers/arxiv_2401_05731/MonomialOrder.lean) — Generator alphabet `X̃ ∪ Y`, colexicographic
  monomial order `paperMonomialOrder`, all leading-term inequalities, and counterexamples to the
  literal ascending-sequence wording.
- [`IdempotentComplement.lean`](Papers/arxiv_2401_05731/IdempotentComplement.lean) — Definition 3.1, Remark 3.2–3.3,
  Boolean set semiring model, congruences `≡_ρ`, `≡_{ρ₁}`, `≡_{ρ₂}`, and Proposition 3.1.
- [`NormalFormCriteria.lean`](Papers/arxiv_2401_05731/NormalFormCriteria.lean) — Shared normal-form characterization and
  Boolean-evaluation linear-independence criterion for Sections 3 and 4.
- [`IdempotentBasis.lean`](Papers/arxiv_2401_05731/IdempotentBasis.lean) — Theorem 3.1, Remark 3.1, Corollaries 3.1–3.2,
  Remarks 3.4–3.5 (freeness and universal property of `S_c[X]`), and Section 3 non-vacuity
  witness.
- [`MarkovSemiring.lean`](Papers/arxiv_2401_05731/MarkovSemiring.lean) — Section 4 valuation identities, Definition 4.1,
  Theorems 4.1–4.2, Corollaries 4.1–4.2, Remarks 4.1–4.2 (reversibility of Markov chains),
  counterexample witnesses for Notes 2–3, and Section 4 non-vacuity witness.

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2401.05731`) | Lean Declaration(s) (`Papers.arxiv_2401_05731.*`) |
| :--- | :--- |
| Section 2, Def. 2.1 (`k Rig[X]`, `Id(R)`, monomial order) | `SemiringAlgebra`, `semiringIdeal`, `SemiringAlgebraQuot`, `SemiringMonomialOrder` |
| Section 2, Def. 2.2 (Compositions) | `compositionAmbiguity`, `composition`, `composition_mem_semiringIdeal`, `leadingMonomial_composition_lt` |
| Section 2, Def. 2.3 (Trivial mod `(R, w)`, GS basis, `Irr(R)`, reduced GS basis) | `IsTrivialMod`, `IsGroebnerShirshovBasis`, `Irr`, `IsReducedGroebnerShirshovBasis` |
| Section 2, Lemma 2.1 (C-D lemma for commutative semirings) | `lemma2_1_compositionDiamond`, `isGroebnerShirshovBasis_of_linearIndependent_irr`, `irrBasis`, `irr_bijective_to_quotient` |
| Section 2 (Existence/uniqueness of reduced GS basis; [2, Theorem 3.5]) | `IsSemiringIdeal`, `existsUnique_reducedGroebnerShirshovBasis` |
| Section 3, eqs. (3.1)–(3.3) (`yₖ`, `Aᵢ`, `Aᵢᶜ`) | `atomProdX`, `atomProdXY`, `bitSetA`, `bitSetAc`, `mem_bitSetA_iff_binary` |
| Section 3, Prop. 3.1 (`≡_{ρ₁} = ≡_{ρ₂}`) | `proposition3_1_rho1Con_eq_rho2Con`, `scEquivRho1` |
| Section 3 (Monomial order on `Rig[X̃ ∪ Y]`, `wt(w)`) | `paperMonomialOrder`, `colexSemiringMonomialOrder` (see Note 1) |
| Section 3, Theorem 3.1 (GS basis `R₁` for `k S_c[X]`) | `theorem3_1_ideal_eq`, `theorem3_1_isGroebnerShirshovBasis` |
| Section 3, Remark 3.1 (Reduced GS basis `R₁^comp`) | `remark3_1_ideal_eq`, `remark3_1_isReducedGroebnerShirshovBasis` |
| Section 3, Corollary 3.1 (Normal forms of `S_c[X]`) | `corollary3_1_normalForm`, `corollary3_1_normalForm_bijective` |
| Section 3, Corollary 3.2 (Unique complement in `S_c[X]`) | `corollary3_2_existsUnique_complement`, `scSemiringEquivBoolSet` |
| Section 3, Definition 3.1 & Remark 3.3 (Idempotent complement semiring) | `IsIdempotentComplementSemiring`, `remark3_3_unique_complement`, `semiringCompl` |
| Section 3, Remark 3.2 (`S_c[X] := Rig[X̃]/≡_ρ`) | `ScSemiring`, `rhoCon` |
| Section 3, Remark 3.4 (`S_c[X]` is idempotent complement) | `remark3_4_scSemiring_isIdempotentComplement` |
| Section 3, Remark 3.5 (`S_c[X]` is free on `X`) | `scEta`, `remark3_5_eta_injective`, `remark3_5_universal` |
| Section 4 (Valuation identities for `H(xᵢ∣xⱼ)`, `I(xᵢ;xₖ∣xⱼ)`) | `valuation_cond_entropy`, `valuation_cond_mutual_info` |
| Section 4, Definition 4.1 (Markov chain & Markov semiring `Mₙ[X]`) | `IsMarkovChain`, `MarkovRelSc`, `markovCon`, `MarkovSemiring`, `markovEta` |
| Section 4, Theorem 4.1 (GS basis for `k M₅[X]`) | `markovBadSet_five_eq`, `theorem4_1_markov5_isGroebnerShirshovBasis` (see Note 2) |
| Section 4, Corollary 4.1 (Normal forms of `M₅[X]`) | `markovGoodSet_five_eq`, `corollary4_1_normalForm` |
| Section 4, Theorem 4.2 (GS basis for `k Mₙ[X]`) | `theorem4_2_ideal_eq`, `theorem4_2_isGroebnerShirshovBasis`, `theorem4_2_algebraEquiv`, `markovSemiringEquivBoolSet` |
| Section 4, Corollary 4.2 (Normal forms of `Mₙ[X]`) | `corollary4_2_normalForm`, `corollary4_2_normalForm_bijective` (see Note 3) |
| Section 4, Remark 4.1 (Cases `n = 3, 4`) | `markovGoodSet_three_eq`, `markovGoodSet_four_eq`, `remark4_1_normalForm_three`, `remark4_1_normalForm_four` |
| Section 4, Remark 4.2 (Reversibility of Markov chains) | `remark4_2_markovBadSet_eq_rev`, `remark4_2_markovCon_eq_rev`, `remark4_2_isMarkovChain_iff_rev` |

## Formalization Notes

Three minor wording discrepancies in the source preprint (`arXiv:2401.05731`) were identified
during formalization. In each case, the literal wording is disproved by a compiling theorem under
standard Lean axioms and the intended statement is formalized and proved in full:

1. **Monomial order direction on `[X̃ ∪ Y]` (Section 3, `arXiv:2401.05731`)**: The preprint
   writes words in ascending generator order `a₁ ≤ ⋯ ≤ aₖ` and compares words lexicographically
   with prefixes smaller. Literally taken, that order is neither multiplicatively compatible
   (`1 < y₁` while `y₀ · y₁ < y₀ · 1`) nor well-founded (`y₀ > y₁ y₀ > y₁² y₀ > ⋯`) for any
   `n ≥ 1`; see `Papers.arxiv_2401_05731.ascendingLexLt_not_mul_compat` and
   `Papers.arxiv_2401_05731.ascendingLexLt_not_wellFounded`. Comparing descending generator
   sequences (equivalently colexicographic order on exponent vectors, matching `wt(w) = (uₙ, …, u₁)`
   in Section 3) yields a valid admissible monomial order
   `Papers.arxiv_2401_05731.paperMonomialOrder` satisfying all leading-term inequalities used in
   Sections 3 and 4.
2. **Element `24` versus `27` in `K₅` in Theorem 4.1 (Section 4, `arXiv:2401.05731`)**: The
   explicit listing of `K₅` in Section 4 includes `24` (`11000₂`, which has contiguous `1`-bits
   and is not in any `(A₁ ∪ ⋯ ∪ Aᵢ) ∩ A_{i+1}^c ∩ A_{i+2}`) and omits `27` (`11011₂`, which
   belongs to `(A₁ ∪ A₂) ∩ A₃^c ∩ A₄`). Using the literal printed list
   `Papers.arxiv_2401_05731.literalK5` changes the defining ideal in `k Rig[X̃ ∪ Y]`; see
   `Papers.arxiv_2401_05731.literalK5_discrepancy` and
   `Papers.arxiv_2401_05731.literalK5_ideal_ne_markov5_ideal`. With the formula-defined set
   `K₅ = Papers.arxiv_2401_05731.markovBadSet 5` (`markovBadSet_five_eq`), Theorem 4.1
   (`Papers.arxiv_2401_05731.theorem4_1_markov5_isGroebnerShirshovBasis`) holds and its
   complement `D \ K₅` (`Papers.arxiv_2401_05731.markovGoodSet_five_eq`) matches Corollary 4.1
   (Section 4) verbatim.
3. **Strict versus non-strict subset in Corollary 4.2 (Section 4, `arXiv:2401.05731`)**:
   Corollary 4.2 writes `B ⊆ {0, …, 2ⁿ - 1} \ Kₙ` rather than strict `B ⊊ {0, …, 2ⁿ - 1} \ Kₙ`
   (as written in Corollaries 3.1 and 4.1). For `B = D \ Kₙ`, the full sum `∑_{k ∈ D \ Kₙ} yₖ`
   is the leading term of `(r₅)`, hence is reducible
   (`Papers.arxiv_2401_05731.markovFullSum_not_mem_irr`), equals `1` in `Mₙ[X]`
   (`Papers.arxiv_2401_05731.markovFullSum_eq_one_in_markovSemiring`), and breaks uniqueness of
   normal forms (`Papers.arxiv_2401_05731.markovNonStrict_not_injective`). Replacing `⊆` with
   strict `⊊` restores the exact irreducible normal-form bijection
   `Papers.arxiv_2401_05731.corollary4_2_normalForm` and
   `Papers.arxiv_2401_05731.corollary4_2_normalForm_bijective`.
