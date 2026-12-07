# Elementary Characterization of the Galois Groups of $x^{12}+ax^6+b$

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Malcolm Hoong Wai Chen**, *Elementary characterization of the Galois groups of $x^{12}+ax^6+b$*, `arXiv:2410.00870v3` (`main.tex`).

## Formalization Notes

**Source**: Malcolm Hoong Wai Chen, *Elementary characterization of the Galois groups of $x^{12}+ax^6+b$*, `arXiv:2410.00870v3` (`main.tex`).

All numbered definitions, lemmas, propositions, theorems, and concrete rational realizations in `arXiv:2410.00870v3` (`main.tex`) are formalized faithfully as stated, with no substantive mathematical divergences.

- **Necessity of irreducibility in Lemma 3.2**: In `arXiv:2410.00870v3`, Lemma 3.2 explicitly assumes that $f(x) = x^4 + ax^2 + b \in \mathbb{Q}[x]$ is irreducible and that $\theta$ is a root of $f(x)$, matching `Papers.arxiv_2410_00870.isSquare_adjoin_quartic_iff` (`Papers/arxiv_2410_00870/DegreeAndSquares.lean`). For completeness, `Papers.arxiv_2410_00870.quarticBiquad_reducible_counterexample` (`Papers/arxiv_2410_00870/IrreducibilityTests.lean`) verifies under standard Lean axioms that irreducibility is essential: for the separable reducible polynomial $f(x) = x^4 - 5x^2 + 6 = (x^2 - 2)(x^2 - 3)$ with root $\theta = \sqrt{2}$ and $r = 2 \in \mathbb{Q} \setminus \mathbb{Q}^2$, we have $r = \theta^2 \in \mathbb{Q}(\theta)^2$ while none of $r(a^2 - 4b)$ or $r(-a \pm 2\sqrt{b})$ is a rational square.

## Source & Attribution

- **Title**: *Elementary characterization of the Galois groups of $x^{12}+ax^6+b$*
- **Author(s)**: Malcolm Hoong Wai Chen
- **Copyright**: Copyright © 2024 Malcolm Hoong Wai Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00870 (`arXiv:2410.00870v3`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2410.00870v3`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, lemma, proposition, theorem, table realization, and proof in `arXiv:2410.00870v3` (`main.tex`) is formalized inside `namespace Papers.arxiv_2410_00870` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external megatheorems, and zero conditional conjecture hypotheses.

General reusable Galois-theoretic prerequisites recalled in Section 2 of the paper are developed in `PaperLib/FieldTheory/GaloisGroups/`:

- `PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.PermGroup`: permutation Galois group predicate `Polynomial.HasPermGaloisGroup` up to conjugacy in `Equiv.Perm (Fin n)` and compatibility with `TauCeti.referenceSubgroup`.
- `PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.SoicherTheorem`: multivariable Galois resolvent `Polynomial.galoisResolvent` and Soicher's multiplicity-one orbit correspondence theorem (Proposition 2.1).
- `PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.PairResultants`: bivariate resultant square formulas for pair-sum ($x_1 + x_2$) and pair-product ($x_1 x_2$) linear resolvents (Equations (2.1)–(2.2)).
- `PaperLib.FieldTheory.GaloisGroups.CompositionNorm`: algebraic norm of polynomials over simple extensions and Schinzel/Capelli irreducibility and prime-power factorization transfer for $f(g(x))$ (Proposition 2.2).

## Module Map

| Module | Contents & Source Correspondence (`main.tex`) |
|:--- |:--- |
| `Papers/arxiv_2410_00870/TransitiveGroups.lean` | Reference transitive subgroups `group4T1`–`group4T3 ≤ Equiv.Perm (Fin 4)` and `group6T1`, `group6T2`, `group6T3`, `group6T5`, `group6T9 ≤ wreathGroup6 ≤ Equiv.Perm (Fin 6)`, orders, transitivity, branch conjugacies, and pairwise non-conjugacy. |
| `Papers/arxiv_2410_00870/TransitiveGroups12.lean` | Wreath product `wreathGroup12` ($C_6 \wr C_2 \le S_{12}$), projections `proj4OfWreath12` and `proj6OfWreath12`, all sixteen canonical degree-$12$ transitive subgroups (`group12T2` through `group12T81`), orders, parity in $A_{12}$, conjugacies, pairwise non-conjugacy, and $2$-set orbit cardinalities (`twoSetOrbitSizes12_group12T12`, `twoSetOrbitSizes12_group12T13`). |
| `Papers/arxiv_2410_00870/DegreeAndSquares.lean` | Polynomial families `quarticBiquad`, `sexticTrinomial`, `dodecicTrinomial`, and `cavalloCubic`; irreducibility transfer; discriminant formula and Galois order bounds (Lemma 3.1); rational squareness criteria in $\mathbb{Q}(\theta)$ (Lemma 3.2 and Proposition 3.3); and mutual exclusion of $b(a^2-4b) \in \mathbb{Q}^2$ and $3(4b-a^2) \in \mathbb{Q}^2$ (Lemma 3.4). |
| `Papers/arxiv_2410_00870/QuarticSextic.lean` | Kappe–Warren classification for $x^4 + ax^2 + b$ (Proposition 2.3), sextic discriminant formula, `cavalloDiscr`, `IsCube`, and splitting factorization of $r(x) = x^3 - 3bx + ab$. |
| `Papers/arxiv_2410_00870/SexticSubgroups.lean` | Complete classification of transitive subgroups of $C_3 \wr C_2 \le S_6$ containing complex conjugation by wreath invariants (`subgroup_wreathGroup6_classification`). |
| `Papers/arxiv_2410_00870/SexticCavallo.lean` | Proposition 2.4 (Cavallo's five-way Galois group characterization for $x^6 + ax^3 + b$); Lemma 3.1 (permutation-group statements `isSquare_discr_dodecicTrinomial_iff_hasPermGaloisGroup_4T2` and `natCard_gal_dodecicTrinomial_le_min`); and Lemma 3.4 (`not_hasPermGaloisGroup_4T1_and_6T1_6T2_6T5`). |
| `Papers/arxiv_2410_00870/ResolventPolys.lean` | Auxiliary resolvent polynomials $S(x)$, $S_1(x)$, $S_0(t)$, $\widetilde{R}_1(x)$, $\widetilde{R}_2(x)$, $\widetilde{R}_0(t)$, algebraic factorizations, cube-root identity in $\mathbb{Q}(\theta)$, and specializations of Equations (2.1)–(2.2). |
| `Papers/arxiv_2410_00870/DodecicGalois.lean` | Wreath embedding `dodecicTrinomial_hasPermGaloisGroup_subgroup_wreathGroup12` of $\mathrm{Gal}(x^{12}+ax^6+b)$ into $C_6 \wr C_2 \le S_{12}$, coordinate equivalences for all radical invariants, and splitting field degree formula $[L : \mathbb{Q}] = 12 [L : K'] [K' : K]$. |
| `Papers/arxiv_2410_00870/IrreducibilityTests.lean` | Exact rational irreducibility criterion `irreducible_dodecicTrinomial_iff`, irreducibility and Cavallo-cubic proofs for all seventeen polynomials in Table 2, field-extension $\sqrt{b}$ equivalence, and `quarticBiquad_reducible_counterexample`. |
| `Papers/arxiv_2410_00870/PossibleGaloisGroups.lean` | Proposition 3.5 (all twelve $(G_4, G_6)$ candidate Galois group theorems) and Proposition 3.6 (all eight order-based biquadratic distinction `iff` theorems). |
| `Papers/arxiv_2410_00870/ResolventDistinction.lean` | Rational specializations of Proposition 2.1 (`soicher_simple_resolvent_rat`) and Proposition 2.2 (`capelli_composition_rat`), Proposition 3.7 (distinguishing `12T12` and `12T13`), and resolvent reducibility corollaries. |
| `Papers/arxiv_2410_00870/Classification.lean` | Theorem 3.8: decision-tree algorithm `dodecicGaloisGroup`, correctness (`hasPermGaloisGroup_dodecicTrinomial_dodecicGaloisGroup`), canonical uniqueness, and all sixteen explicit group characterization `iff` theorems. |
| `Papers/arxiv_2410_00870/Realizations.lean` | Verification of all seventeen concrete rational polynomials in Table 2, establishing realizability of every entry in Table 1 (Proposition 3.5) and all sixteen transitive groups in `canonicalDegree12Groups`. |
| `Papers/arxiv_2410_00870.lean` | Top-level umbrella module exporting the complete formalization. |
