# On Widmer’s Criteria for the Northcott Property (`arXiv:2401.03730v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sara Checcoli and Arno Fehm, *"On Widmer’s criteria for the Northcott
property"*, `arXiv:2401.03730v2` (*Proceedings of the American Mathematical Society* 152 (2024),
DOI: https://doi.org/10.1090/proc/16926).

## Scope

All paper-specific definitions, constructions, lemmas, propositions, corollaries, and theorems across
Sections 1–4 are formalized inside `namespace Papers.arxiv_2401_03730` across the modules in
`Papers/arxiv_2401_03730/`, covering Widmer's relative-discriminant criterion (Theorem 1),
Tôyama's divisibility lemma (Lemma 3), the linear-disjointness and Galois simplifications
(Proposition 4 and Corollary 5), the cyclic prime-degree compositum bound (Proposition 6), the
Checcoli–Fehm prime-splitting Northcott tower and Theorem 2 (an infinite abelian Galois extension of
$\mathbb{Q}$ with the Northcott property resisting Widmer's criterion over every number field
subfield), height divergence along pairwise linearly disjoint extensions of equal degree (Lemma 7),
and the pseudo-algebraically closed Northcott construction (Proposition 8, building on Fried and
Jarden, *Field Arithmetic*, 3rd ed., Springer, 2008).

## Module Structure

### Paper Modules (`Papers/arxiv_2401_03730/`)

- `Papers/arxiv_2401_03730/Defs.lean`: defines `HasNorthcottProperty` (and its equivalence with
  `Northcott` for `NumberField.absLogHeight₁`), Widmer's normalized relative discriminant quantity
  $\gamma_M(F)$ (`widmerGammaAux`), the suprema $\gamma(M / K)$ (`widmerGamma`) and
  $\gamma'(M / K)$ (`widmerGammaSub`), the cofinite lower limits `widmerLiminf` and
  `widmerSubLiminf` over `FiniteSubextension K L`, and proves Lemma 3
  (`differentIdeal_compositum_dvd_map`, `relDiscr_compositum_dvd_mul_pow`,
  `absNorm_relDiscr_compositum_le`).
- `Papers/arxiv_2401_03730/GaloisCriterion.lean`: proves Widmer's height-discriminant inequality
  $\gamma(K(\alpha) / K) \le 2 \exp(2 h(\alpha))$ (`widmerGamma_sup_adjoin_le_two_mul_exp`),
  Theorem 1 (`hasNorthcottProperty_of_widmerLiminf_eq_top`,
  `hasNorthcottProperty_of_liminf_strictSubextension_eq_top`), Proposition 4
  (`widmerGammaAux_le_widmerGammaAux_inf_of_linearDisjoint`), and Corollary 5
  (`widmerGammaSub_eq_widmerGamma`, `widmerLiminf_eq_widmerSubLiminf_of_forall_isGalois`,
  `widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois`).
- `Papers/arxiv_2401_03730/CompositumBound.lean`: classifies finite subfields of infinite
  composita of cyclic prime-degree extensions of $\mathbb{Q}$ with pairwise coprime discriminants
  and proves Proposition 6 (`ofReal_widmerGammaSub_le_iSup_of_cyclic_coprime`,
  `coe_widmerGammaSub_le_iSup_ereal_of_cyclic_coprime`,
  `widmerGammaSub_le_ciSup_of_cyclic_coprime`,
  `widmerGammaSub_le_of_forall_le_of_cyclic_coprime`).
- `Papers/arxiv_2401_03730/PrimeSplittingTower.lean`: constructs the Checcoli–Fehm sequence of
  primes `cyclicTowerPrime` and cyclic prime-degree Galois extensions `cyclicTowerField` inside
  `AlgebraicClosure ℚ` with pairwise coprime discriminants,
  $|\Delta_{F_i}|^{1 / p_i^2} \le 3$, and Northcott compositum (`northcott_iSup_cyclicTowerField`)
  via the Bombieri–Zannier prime-splitting criterion.
- `Papers/arxiv_2401_03730/Counterexample.lean`: defines `counterexampleField` as the compositum
  $\bigsqcup_{i \in \mathbb{N}} F_i$, proves $\liminf_{K \subseteq M \subset L} \gamma(M / K) =
  \liminf_{K \subseteq M \subset L} \gamma'(M / K) \le 3 < \infty$ for every number field
  $K \subseteq L$, and establishes Theorem 2 (`exists_infinite_galois_northcott_not_widmerLiminf`,
  `exists_infinite_galois_northcott_not_liminf_strictSubextension`,
  `exists_infinite_abelian_galois_northcott_widmerLiminf_le_three`).
- `Papers/arxiv_2401_03730/PACNorthcott.lean`: proves Lemma 7
  (`eventually_lt_absLogHeight₁_of_pairwise_linearDisjoint`, `liminf_sInf_absLogHeight₁_eq_top`)
  and Proposition 8 (`exists_intermediateField_isPACField_and_northcott`,
  `exists_intermediateField_isPACField_and_hasNorthcottProperty`,
  `exists_algebraic_isPACField_and_northcott`,
  `exists_algebraic_isPACField_and_hasNorthcottProperty`).

### Shared `PaperLib` Prerequisite Modules

- `PaperLib/NumberTheory/Height/SilvermanDiscriminant.lean`: Silverman's relative discriminant
  bound via Mahler measure and Weil height (`NumberField.rpow_absNorm_relDiscr_le_exp_absLogHeight₁`),
  proved under standard Lean axioms.
- `PaperLib/NumberTheory/Height/LocalDegreeNorthcott.lean`: the Bombieri–Zannier local-degree
  and prime-splitting sufficient criterion for the Northcott property
  (`NumberField.northcott_absLogHeight₁_iSup_of_not_summable_totallySplit`), proved under standard
  Lean axioms.
- `PaperLib/AlgebraicGeometry/RationalPoint/PseudoAlgebraicallyClosed.lean`: canonical
  definition `AlgebraicGeometry.IsPACField` on geometrically integral varieties over a field and
  base-field API, proved under standard Lean axioms.
- `PaperLib/AlgebraicGeometry/RationalPoint/PACCurveCriterion.lean`: curve reduction for PAC
  algebraic extensions (`AlgebraicGeometry.isPACField_of_isAlgebraic_of_forall_curve`).
- `PaperLib/FieldTheory/Galois/CurveDomination.lean`: Galois covers of regular proper curves
  (`TauCeti.AlgebraicGeometry.RegularProperCurveCat.Hom.IsGaloisCover`), curve domination, and
  countable enumeration over countable characteristic-zero fields
  (`AlgebraicGeometry.exists_nat_dominating_of_countable`).
- `PaperLib/FieldTheory/Galois/HilbertIrreducibility.lean`: linearly disjoint specializations
  of Galois covers of $\mathbb{P}^1_K$ over number fields
  (`AlgebraicGeometry.exists_linearDisjoint_specializations_of_galoisCover`).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2401_03730` |
|:--- |:--- |
| Northcott property (§1, lines 73–75) | `HasNorthcottProperty`, `hasNorthcottProperty_iff_northcott`, `hasNorthcottProperty_numberField` |
| Widmer's invariants $\gamma_M(F)$, $\gamma(M / K)$, $\gamma'(M / K)$ (§1, line 100; §2, lines 148–156) | `widmerGammaAux`, `widmerGamma`, `widmerGammaSub`, `widmerLiminf`, `widmerSubLiminf` |
| Theorem 1 (§1, lines 105–112) | `hasNorthcottProperty_of_widmerLiminf_eq_top`, `hasNorthcottProperty_of_liminf_strictSubextension_eq_top` |
| Theorem 2 (§1, lines 122–126 & §3, lines 305–329) | `exists_infinite_galois_northcott_not_widmerLiminf`, `exists_infinite_galois_northcott_not_liminf_strictSubextension`, `exists_infinite_abelian_galois_northcott_widmerLiminf_le_three` |
| Lemma 3 (§2, lines 160–185) | `differentIdeal_compositum_dvd_map`, `relDiscr_compositum_dvd_mul_pow`, `absNorm_relDiscr_compositum_le` |
| Proposition 4 (§2, lines 187–225) | `widmerGammaAux_le_widmerGammaAux_inf_of_linearDisjoint` |
| Corollary 5 (§2, lines 227–239) | `widmerGammaSub_eq_widmerGamma`, `widmerLiminf_eq_widmerSubLiminf_of_forall_isGalois`, `widmerLiminf_eq_widmerSubLiminf_of_isAbelianGalois` |
| Proposition 6 (§3, lines 251–301) | `ofReal_widmerGammaSub_le_iSup_of_cyclic_coprime`, `coe_widmerGammaSub_le_iSup_ereal_of_cyclic_coprime`, `widmerGammaSub_le_ciSup_of_cyclic_coprime`, `widmerGammaSub_le_of_forall_le_of_cyclic_coprime` |
| Lemma 7 (§4, lines 340–355) | `eventually_lt_absLogHeight₁_of_pairwise_linearDisjoint`, `tendsto_sInf_absLogHeight₁_atTop`, `liminf_iInf_absLogHeight₁_eq_top`, `liminf_sInf_absLogHeight₁_eq_top` |
| Proposition 8 (§4, lines 357–389) | `exists_intermediateField_isPACField_and_northcott`, `exists_intermediateField_isPACField_and_hasNorthcottProperty`, `exists_algebraic_isPACField_and_northcott`, `exists_algebraic_isPACField_and_hasNorthcottProperty` |

## Formalization Notes

Source paper: Sara Checcoli and Arno Fehm, *"On Widmer’s criteria for the Northcott property"*,
`arXiv:2401.03730v2` (*Proceedings of the American Mathematical Society* 152 (2024),
DOI: https://doi.org/10.1090/proc/16926).

None.

## Source & Attribution

- **Title**: *On Widmer’s criteria for the Northcott property*
- **Author(s)**: Sara Checcoli, Arno Fehm
- **Copyright**: Copyright © 2024 Sara Checcoli, Arno Fehm (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03730v2 (`arXiv:2401.03730v2`); DOI: https://doi.org/10.1090/proc/16926; *Proceedings of the American Mathematical Society* 152 (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
