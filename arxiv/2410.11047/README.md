# Principal ideals in a plactic monoid always intersect (`arXiv:2410.11047`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Daniel Turaev, *"Principal ideals in a plactic monoid always intersect"* (`arXiv:2410.11047`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Results Formalized

- **Section 4, Proposition 4.1 (`\label{mainprop}`, `Papers.arxiv_2410_11047.placticFin_principalIdeals_intersect`)**: In the finite-rank plactic monoid `FreeMonoid.Plactic (Fin n)` of any rank `n : ℕ`, any two principal ideals (left–left, right–right, right–left, or left–right) have nonempty intersection. Consequently, `FreeMonoid.Plactic (Fin n)` is both right reversible (`placticFin_isRightReversible`) and left reversible (`placticFin_isLeftReversible`).
- **Section 4, Corollary (`Papers.arxiv_2410_11047.placticNat_isLeftReversible`, `placticNat_isRightReversible`, `placticNat_principalIdeals_intersect`, `placticNatUnion_isLeftReversible`, `placticNatUnion_isRightReversible`)**: The infinite-rank plactic monoid `FreeMonoid.Plactic ℕ` (and its union-presentation model `PresentedMonoid FreeMonoid.Plactic.KnuthUnionRel`) is both left reversible and right reversible, and any two of its principal ideals intersect.
- **Section 3, Proposition 3.1 (`\label{prop:lefteqnisgood}`, `Papers.arxiv_2410_11047.exists_mul_left_eq_of_content_eq`, `mul_left_eq_iff_exists_of_content_eq`)**: For any `n : ℕ` and `u, v : FreeMonoid.Plactic (Fin n)`, there exists `X : FreeMonoid.Plactic (Fin n)` with `X * u = X * v` if and only if `FreeMonoid.Plactic.content u = FreeMonoid.Plactic.content v`.
- **Section 2, Corollary 2.2 (`\label{cor:leftiffright}`, `Papers.arxiv_2410_11047.placticFin_isLeftReversible_iff_isRightReversible`)**: Using the Schützenberger involution (`FreeMonoid.Plactic.instStarMulFin`), every finite-rank plactic monoid `FreeMonoid.Plactic (Fin n)` is left reversible if and only if it is right reversible.

## Module Structure & Source Correspondence

All paper-specific declarations are isolated inside `namespace Papers.arxiv_2410_11047` and re-exported by `Papers/arxiv_2410_11047.lean`, built directly over canonical `Mathlib`, `TauCeti`, and `PaperLib.Combinatorics.Young.*` modules (`KnuthEquivalence`, `TableauReading`, `SemistandardRows`, `Plactic`, `PlacticInvolution`).

| Source (`main.tex`) | Lean 4 Module & Declaration(s) |
|:--- |:--- |
| Introduction, lines 50–52 (generated & principal ideals) | `Papers.arxiv_2410_11047.Reversibility`: `leftIdealGen`, `rightIdealGen`, `principalLeftIdeal`, `principalRightIdeal` |
| Introduction, lines 54–56 (right & left reversibility) | `Papers.arxiv_2410_11047.Reversibility`: `IsRightReversible`, `IsLeftReversible` |
| Introduction, lines 59–61 (unnumbered Lemma: principal reduction) | `Papers.arxiv_2410_11047.Reversibility`: `isRightReversible_of_principal`, `isLeftReversible_of_principal`, `isRightReversible_iff_principal`, `isLeftReversible_iff_principal` |
| Introduction, lines 69–72 (Equations `(1)` and `(2)`) | `Papers.arxiv_2410_11047.Reversibility`: `rightIdealWordEq_iff`, `leftIdealWordEq_iff`, `isLeftReversible_iff_wordEq`, `isRightReversible_iff_wordEq` |
| Section 1, lines 95–99 (Definition 1.1: $P_n$ and $P_\mathbb{N}$) | `PaperLib.Combinatorics.Young.Plactic`: `FreeMonoid.Plactic`, `FreeMonoid.Plactic.KnuthUnionRel`, `FreeMonoid.Plactic.natUnionPresentationEquiv` |
| Section 1, lines 104–106 (Definition 1.2: content) | `PaperLib.Combinatorics.Young.Plactic`: `FreeMonoid.Plactic.content`, `FreeMonoid.Plactic.contentHom` |
| Section 1, lines 119–125 (Definition 1.3: Semistandard Young Tableau) | `PaperLib.Combinatorics.Young.SemistandardRows`: `List.IsTableauRows` |
| Section 1, lines 127–130 (First tableau example) | `Papers.arxiv_2410_11047.PrincipalIdeals`: `tableau_example1` |
| Section 1, lines 134–138 (Definition 1.4: row and column readings) | `PaperLib.Combinatorics.Young.TableauReading`: `List.rowReading`, `List.colReading` |
| Section 1, lines 140–144 (Second tableau example & readings) | `Papers.arxiv_2410_11047.PrincipalIdeals`: `tableau_example2` |
| Section 1, lines 148–150 (Lemma 1.5: normal forms) | `PaperLib.Combinatorics.Young.Plactic`: `FreeMonoid.Plactic.tableauEquiv`, `FreeMonoid.Plactic.existsUnique_rowReading`, `FreeMonoid.Plactic.existsUnique_colReading` |
| Section 1, lines 162–168 (Definition 1.6: Schensted's algorithm) | `PaperLib.Combinatorics.Young.Plactic`: `FreeMonoid.Plactic.tableauOf` |
| Section 2, lines 176–180 (Involution monoid Lemma) | `Papers.arxiv_2410_11047.Reversibility`: `isLeftReversible_iff_isRightReversible_of_starMul` |
| Section 2, lines 190–196 (Schützenberger involution & `Fin 4` examples) | `PaperLib.Combinatorics.Young.PlacticInvolution`: `FreeMonoid.Plactic.schutzenbergerInvolution`, `FreeMonoid.Plactic.instStarMulFin`; `Reversibility`: `schutzenberger_fin4_example1`, `schutzenberger_fin4_example2` |
| Section 2, lines 198–200 (Corollary 2.2 `\label{cor:leftiffright}`) | `Papers.arxiv_2410_11047.Reversibility`: `placticFin_isLeftReversible_iff_isRightReversible` |
| Section 3, lines 205–211 (Equation `\eqref{lefteqn}` & content necessity) | `Papers.arxiv_2410_11047.EqualContent`: `content_eq_of_mul_left_eq` |
| Section 3, lines 217–231 (Column generators $f_i$, product $X$, and $X \cdot i$) | `Papers.arxiv_2410_11047.ColumnProducts`: `colList`, `colWord`, `colElem`, `colProd`, `colProdRows`, `tableauOf_colProd`, `colProd_mul_of_lt`, `colProd_mul_of_last` |
| Section 3, lines 213–215 & 232–237 (Proposition 3.1 `\label{prop:lefteqnisgood}` & exponent formula) | `Papers.arxiv_2410_11047.EqualContent`: `colProd_mul_of_le`, `exists_mul_left_eq_of_content_eq`, `mul_left_eq_iff_exists_of_content_eq` |
| Section 4, lines 246–256 (Proposition 4.1 `\label{mainprop}`) | `Papers.arxiv_2410_11047.PrincipalIdeals`: `placticFin_principalLeftIdeal_inter_nonempty`, `placticFin_principalRightIdeal_inter_nonempty`, `placticFin_principalRight_left_inter_nonempty`, `placticFin_principalIdeals_intersect`, `placticFin_isRightReversible`, `placticFin_isLeftReversible` |
| Section 4, lines 259–264 (Infinite-rank Corollary on $P_\mathbb{N}$) | `Papers.arxiv_2410_11047.PrincipalIdeals`: `placticNat_principalRightIdeal_inter_nonempty`, `placticNat_principalLeftIdeal_inter_nonempty`, `placticNat_principalIdeals_intersect`, `placticNat_isLeftReversible`, `placticNat_isRightReversible`, `placticNatUnion_isLeftReversible`, `placticNatUnion_isRightReversible` |

## Source & Attribution

- **Title**: *Principal ideals in a plactic monoid always intersect*
- **Author(s)**: Daniel Turaev
- **Copyright**: Copyright © 2024 Daniel Turaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.11047 (`arXiv:2410.11047v2`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
