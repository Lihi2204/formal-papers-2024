# Towards an Independent Version of Tarski's System of Geometry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pierre Boutry, Stéphane Kastenbaum, and Clément Saintier,
*"Towards an Independent Version of Tarski's System of Geometry"* (`arXiv:2401.11904`),
proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Towards an Independent Version of Tarski's System of Geometry*
- **Author(s)**: Pierre Boutry, Stéphane Kastenbaum, Clément Saintier
- **Copyright**: Copyright © 2024 Pierre Boutry, Stéphane Kastenbaum, Clément Saintier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.11904 (`arXiv:2401.11904v1`); DOI: https://doi.org/10.4204/EPTCS.398.11
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the axiom systems, Cartesian coordinate models, Klein disk counter-model,
parallel-postulate independence proofs, and $n$-dimensional upper-dimension analysis presented in
Sections 2–5 of `arXiv:2401.11904`.

All declarations live in `namespace Papers.arxiv_2401_11904`, building on Mathlib's ordered
fields, real closed fields (`IsRealClosed`), and `dotProduct` algebra together with TauCeti's
`TauCeti.RealClosure.nonnegSqrt` for real closed field square roots.

## Module Structure

- [`Papers/arxiv_2401_11904.lean`](Papers/arxiv_2401_11904/): Umbrella module re-exporting all
  submodules.
- [`Papers/arxiv_2401_11904/Axioms.lean`](Papers/arxiv_2401_11904/Axioms.lean): Tarski's planar axioms (Table 1, `A1`–`A11`),
  Gupta's and Boutry–Kastenbaum–Saintier's variants (Table 2, `A0`, `A2'`, `A7'`, `A9'`, `A10'`,
  `A11'`, `A14`, `A15`), SST `Col`/`Coplanar`/`ParStrict`/`Par`, Givant's $A9^{(n)}$ (`UpperDimN`),
  synthetic derivations between the systems (including deriving `A6` from `{A1, A2', A3–A5, A8, A14, A15}`
  and `A14`, `A15` from `{A3, A4, A6, A7}`), Table 3 ordered-field axioms (`orderedField_realFieldAxioms`),
  and `IsPythagorean` (implied by `IsRealClosed`, refuted on `ℚ`).
- [`Papers/arxiv_2401_11904/CartesianModel.lean`](Papers/arxiv_2401_11904/CartesianModel.lean): The `(n + 1)`-dimensional
  Cartesian model (`cartCong`, `cartBetE`, `cartRatio`, `cartBetR`, `cartBetS`, `cartBet`),
  equivalence with Gupta's existential betweenness (`cartBet_iff_exists`), `ratio_bet`,
  `cosine_rule`, arbitrary-dimension verifications of `A0`–`A7'`, `A10`, `A14`, `A15` (requiring
  `IsPythagorean R` only for `A4`), and second-order continuity `A11`/`A11'` over `ℝ`.
- [`Papers/arxiv_2401_11904/CartesianPlane.lean`](Papers/arxiv_2401_11904/CartesianPlane.lean): The 2D specialization
  (`sqrL2Norm2D`, `cartCong_iff_sqrL2Norm2D`, `cartBetS_iff_2D`, `row2`, `witnessA`/`B`/`C`,
  `cong_perp`, `col_2D`, `col_2D_iff`), 2D axioms `A8`, `A9`, `A9'`, `A10'` (Proclus), and bundled
  model theorems over Pythagorean ordered fields, real closed fields (`rcf_tarskiNeutral`,
  `rcf_tarskiEuclidean`, `rcf_variantEuclidean`), and `ℝ` (`real_tarskiSystem`, `real_variantSystem`,
  `real_guptaSystem`).
- [`Papers/arxiv_2401_11904/KleinModel.lean`](Papers/arxiv_2401_11904/KleinModel.lean): Klein's open unit ball model
  (`KleinPoint`, `kleinBet`, `omdV`, `congV`, `kleinCong`), full verification of 2D neutral
  geometry (`klein_tarskiNeutral`, `klein_variantNeutral`) over any real closed field plus
  second-order continuity (`klein_continuity_real`, `klein_continuity'_real`) over `ℝ`,
  refutations of both `A10` (`klein_not_euclid`) and `A10'` (**Theorem 1**, `klein_not_proclus`),
  and formal independence theorems (`euclid_independent_of_tarskiNeutral`,
  `proclus_independent_of_variantNeutral`).
- [`Papers/arxiv_2401_11904/UpperDimension.lean`](Papers/arxiv_2401_11904/UpperDimension.lean): Verification of Givant's
  $A9^{(n)}$ in dimensions $n = 2$ (`cart_upperDimN_two`) and $n = 3$ (`cart_upperDimN_three`),
  and its refutation for every $n \ge 4$ (`not_cart_upperDimN_of_four_le`) via the regular $n$-gon
  counterexample in $\mathbb{R}^n$.

## Main Formalized Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2401_11904.*`) | Summary |
| :--- | :--- | :--- |
| Table 1 (`L120–143`), Table 2 (`L159–182`) | `TarskiNeutral`, `TarskiEuclidean`, `TarskiSystem`, `GuptaSystem`, `VariantNeutral`, `VariantEuclidean`, `VariantSystem` | Axiom predicates and bundled planar geometry systems |
| §2.2–2.3 (`L151–196`) | `betId_of_variant_axioms`, `betSymm_of_tarski_axioms`, `betInnerTrans_of_tarski_axioms`, `tarskiSystem_to_guptaSystem`, `tarskiNeutral_to_variantNeutral` | Synthetic axiom derivations and reductions |
| Table 3 (`L222–237`), §3.1 (`L212–218`) | `orderedField_realFieldAxioms`, `IsPythagorean`, `isPythagorean_of_isRealClosed`, `not_isPythagorean_rat` | Ordered/real-closed/Pythagorean field hierarchy |
| §3.2 (`L250–279`) | `cartCong`, `cartBetE`, `cartRatio`, `cartBetR`, `cartBetS`, `cartBet`, `cartBet_iff_exists` | `(n + 1)`-dimensional Cartesian model and Gupta equivalence |
| §3.3 (`L297–321`) | `ratio_bet`, `cart_betInnerTrans`, `cart_innerPasch`, `cart_segmentConstruction`, `cosine_rule`, `cart_fiveSegment`, `cart_euclid` | Arbitrary-dimension Cartesian axioms |
| §3.3 (`L329–385`) | `cartCong_iff_sqrL2Norm2D`, `cartBetS_iff_2D`, `cart_lowerDim_2D`, `cong_perp`, `col_2D`, `col_2D_iff`, `cart_upperDim_2D`, `cart_proclus_2D`, `rcf_tarskiNeutral`, `rcf_tarskiEuclidean`, `rcf_variantEuclidean`, `real_tarskiSystem`, `real_variantSystem` | 2D Cartesian plane model and full satisfiability |
| §4.1 (`L397–415`) | `KleinPoint`, `kleinBet`, `omdV`, `congV`, `kleinCong`, `klein_tarskiNeutral`, `klein_variantNeutral`, `klein_continuity_real` | Klein's model and full verification of neutral geometry + continuity |
| §4.2 `Lemma euclid` (`L430`, `L441–453`) | `klein_not_euclid`, `euclid_independent_of_tarskiNeutral` | Failure and independence of Euclid's postulate `A10` |
| §4.2 **Theorem 1** (`\label{klein-parallel}`, `L435–437`) | `klein_not_proclus`, `proclus_independent_of_variantNeutral` | Failure and independence of Proclus' postulate `A10'` |
| §5 (`L467–471`) | `cart_upperDimN_two`, `cart_upperDimN_three`, `not_cart_upperDimN_of_four_le` | Validity of $A9^{(n)}$ for $n \in \{2, 3\}$ and failure for all $n \ge 4$ |

## Formalization Notes

- **Index typography in $A9^{(n)}$ (`main.tex:470`, `arXiv:2401.11904`):** The displayed formula
  for Givant's $n$-dimensional upper dimension axiom $A9^{(n)}$ prints the pairwise-distinctness
  conjunction as $\bigwedge_{1 \le i \le j \le n} P_i \neq P_j$. Under a literal reading allowing
  $i = j$, the premise is unsatisfiable via $P_1 \neq P_1$, so the implication holds vacuously for
  every $n \ge 1$ (recorded in `Papers.arxiv_2401_11904.literal_upperDimN_vacuous`). The paper's
  regular $n$-gon counterexample (`main.tex:471`) and Givant (1999) intend strict indexing
  $1 \le i < j \le n$ (pairwise distinct points), which is the definition used in `UpperDimN` and
  refuted for all $n \ge 4$ in `not_cart_upperDimN_of_four_le`.
- **Segment-construction formula in Section 3.3 prose (`main.tex:303`, `arXiv:2401.11904`):** The
  informal proof sketch for axiom `A4` writes the constructed point as
  $\frac{\|D - C\|}{\|B - A\|}(B - A) + A$ rather than $\frac{\|D - C\|}{\|B - A\|}(B - A) + B$
  (with a separate case when $A = B$). The proof of `cart_segmentConstruction` uses the intended
  expression centered at $B$, handling $A = B$ along the first coordinate basis vector.
- **Direct proofs of `A10` and `A10'` in both models:** In Sections 2.2–2.3 (`main.tex:153,191,196`),
  the paper explicitly omits the synthetic equivalence proofs between Tarski's system and the
  variant systems, citing Boutry et al. (2017) for the equivalence of `A10` and `A10'` in neutral
  geometry. Rather than assuming that external equivalence, this formalization proves both `A10`
  (`cart_euclid`) and `A10'` (`cart_proclus_2D`) directly in the 2D Cartesian plane model, and
  proves both `¬ A10` (`klein_not_euclid`, following the paper's exact witness) and `¬ A10'`
  (`klein_not_proclus`, Theorem 1) directly in Klein's disk model, alongside verifying all neutral
  geometry axioms (`A0`–`A9` and the Section 2.3 neutral variant) and second-order continuity over
  `ℝ`.
- **Sharper hypothesis set for `ratio_bet` (`main.tex:297-299`):** In `CartesianModel.ratio_bet`,
  the hypotheses `0 < k₁`, `0 < k₂`, and `k₁ < 1` from the Coq listing are omitted because
  `0 < k₃ < k₁ + k₂ - k₁ * k₂` already implies `0 < k₁ + k₂ - k₁ * k₂`, strictly generalizing the
  source lemma.
