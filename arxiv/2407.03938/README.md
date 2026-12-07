# Monochromatic Sumsets in Countable Colourings of Abelian Groups (`arXiv:2407.03938`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Monochromatic Sumsets in Countable Colourings of Abelian Groups*
- **Author(s)**: Imre Leader, Kada Williams
- **Copyright**: Copyright © 2024 Imre Leader, Kada Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03938 (`arXiv:2407.03938v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, and the main theorem (Theorem 1) of `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Main Theorem** ([`no_monochromatic_two_sumset`](Papers/arxiv_2407_03938/Main.lean)): For every additive abelian group `G` containing no elements of additive order `4` (`∀ g : G, addOrderOf g ≠ 4`), there exists a countable colouring `c : G → ℕ` such that there do not exist distinct `x, y : G` with `c (2 • x) = c (2 • y) = c (x + y)`.
- **Sumset Corollary** ([`no_monochromatic_card_two_sumset`](Papers/arxiv_2407_03938/Main.lean)): Equivalent formulation asserting no two-element subset `S : Finset G` (`S.card = 2`) has monochromatic sumset `S + S`.

## Module Structure

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Direct-sum profiles & countability (`main.tex:162–168`, `198–209`) | [`Profiles.lean`](Papers/arxiv_2407_03938/Profiles.lean) | `directSumProfile`, `eq_of_directSumProfile_two_nsmul_add_eq`, `exists_directSumProfile_coloring`, `countable_pruferGroup` |
| §2 Odd-order divisible extension (`main.tex:176–190`) | [`OddDivisibleExtension.lean`](Papers/arxiv_2407_03938/OddDivisibleExtension.lean) | `NoOrderFour`, `oddTorsion`, `OddPrimeStep`, `OddDivisibleStep`, `OddDivisibleClosure`, `toOddDivisibleClosure`, `noOrderFour_oddDivisibleClosure`, `instIsDivisibleOddTorsionClosure` |
| §2 Baer splitting, Prüfer & rational colourings, halving parity, Theorem 1 (`main.tex:115–119`, `192–231`) | [`Main.lean`](Papers/arxiv_2407_03938/Main.lean) | `no_monochromatic_two_sumset`, `no_monochromatic_card_two_sumset`, `noOrderFour_int_prod_zmod_two`, `zmod_four_has_order_four` |
| Package root | [`../arxiv-2407.03938.lean`](Papers/arxiv_2407_03938/) | Re-exports `Profiles`, `OddDivisibleExtension`, and `Main` |
