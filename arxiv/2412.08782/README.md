# Finite Groups with Dense Solitary Subgroups (`arXiv:2412.08782v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Tărnăuceanu, *"Finite groups with dense solitary subgroups"* (`arXiv:2412.08782v1`).

## Formalization Notes

1. **Parameter typo in Section 1 example $\mathrm{ZM}(13, 6, 2)$ (`main.tex`, Section 1, line 87)**
   - **Compiled claim**: In Section 1 (line 87 of `arXiv:2412.08782v1`), the paper writes that $\mathrm{ZM}(13, 6, 2) = \mathrm{SmallGroup}(78, 4)$ is an example of a ZM-group with dense solitary subgroups having parameters $m = 13$, $n = 6$, $d = 2$, $\alpha = 1$, $p = 3$, and $\beta = 1$.
   - **Note**: For $(m, n, r) = (13, 6, 2)$, the defining ZM-group congruence $r^n \equiv 1 \pmod m$ fails because $2^6 = 64 \equiv 12 \not\equiv 1 \pmod{13}$ (the multiplicative order of $2$ modulo $13$ is $o_{13}(2) = 12$, not $2$). In the presentation $\langle a, b \mid a^{13} = b^6 = 1, b^{-1} a b = a^2 \rangle$, conjugating $a$ by $b^6 = 1$ forces $a^{2^6 - 1} = a^{63} = 1$, and since $\gcd(13, 63) = 1$ this collapses $a = 1$, yielding a cyclic group of order $6$ rather than a non-abelian group of order $78$.
   - **Formalized counterexample**:
     - `Papers.arxiv_2412_08782.ZMGroup.not_validParams_13_6_2`: proves `¬ ZMGroup.ValidParams 13 6 2`.
     - `Papers.arxiv_2412_08782.ZMGroup.multOrder_13_2`: proves `ZMGroup.multOrder 13 2 = 12`.
     - `Papers.arxiv_2412_08782.ZMGroup.natCard_zmGroup_13_6_2`: proves `Nat.card (ZMGroup 13 6 2) = 6`.
   - **Formalization**: Replacing $r = 2$ by $r = 12$ (the same primitive-root involution $12 \equiv -1 \pmod{13}$ used in the companion example $\mathrm{ZM}(13, 12, 12)$ on the next line) gives $o_{13}(12) = 2$ and $12^6 \equiv 1 \pmod{13}$. The resulting group `ZMGroup 13 6 12` is a genuine non-abelian ZM-group of order $78$ satisfying all conditions of Theorem 1.1 with $m = 13$, $d = 2$, $\alpha = 1$, $p = 3$, and $\beta = 1$:
     - `Papers.arxiv_2412_08782.ZMGroup.validParams_13_6_12`
     - `Papers.arxiv_2412_08782.ZMGroup.multOrder_13_12`
     - `Papers.arxiv_2412_08782.hasDenseSolitarySubgroups_zmGroup_13_6_12`

## Source & Attribution

- **Title**: *Finite groups with dense solitary subgroups*
- **Author(s)**: Marius Tărnăuceanu
- **Copyright**: Copyright © 2024 Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.08782 (`arXiv:2412.08782v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate structural theorems, lemmas, and main results of `arXiv:2412.08782v1` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). One parameter typo in an illustrative example in Section 1 (`ZM(13, 6, 2)` instead of `ZM(13, 6, 12)`) is documented with a disproof and repaired witness in `## Formalization Notes`.

## Module Map

### Paper Formalization (`Papers/arxiv_2412_08782/`)

- [`Papers/arxiv_2412_08782.lean`](Papers/arxiv_2412_08782/): Public root module re-exporting all declarations in `namespace Papers.arxiv_2412_08782`.
- [`Papers/arxiv_2412_08782/DenseSolitary.lean`](Papers/arxiv_2412_08782/DenseSolitary.lean): Groups with dense solitary subgroups (`HasDenseSolitarySubgroups`), open-interval and non-coatom characterizations, isomorphism and subgroup permanence, Theorem A (Burnside–Roquette unique prime-order subgroup theorem), Lemma 2.1 (cyclicity of finite $p$-groups with dense solitary subgroups), Sylow cyclicity (`IsZGroup`), and dihedral separation witnesses.
- [`Papers/arxiv_2412_08782/ZMGroup.lean`](Papers/arxiv_2412_08782/ZMGroup.lean): Presented group $\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1, b^{-1} a b = a^r \rangle$, valid parameter triples (`ValidParams`), multiplicative order $d = o_m(r)$, center $Z(\mathrm{ZM}(m, n, r)) = \langle b^d \rangle$, and parameter verification for concrete examples.
- [`Papers/arxiv_2412_08782/Zassenhaus.lean`](Papers/arxiv_2412_08782/Zassenhaus.lean): Zassenhaus classification showing that a finite group is a non-cyclic Z-group if and only if it is isomorphic to $\mathrm{ZM}(m, n, r)$ for a valid parameter triple $(m, n, r)$.
- [`Papers/arxiv_2412_08782/ZMSubgroups.lean`](Papers/arxiv_2412_08782/ZMSubgroups.lean): Calhoun's bijection $L \simeq L(\mathrm{ZM}(m, n, r))$ mapping $(m_1, n_1, s)$ to $H_{(m_1, n_1, s)} = \langle a^{m_1}, b^{n_1} a^s \rangle$ and cardinality formula $|H_{(m_1, n_1, s)}| = (m / m_1)(n / n_1)$.
- [`Papers/arxiv_2412_08782/ZMConjugacy.lean`](Papers/arxiv_2412_08782/ZMConjugacy.lean): Conjugacy and isomorphism criteria in $\mathrm{ZM}(m, n, r)$ showing that two subgroups are isomorphic if and only if they have the same order, hence if and only if they are conjugate, and characterizing normal and solitary subgroups.
- [`Papers/arxiv_2412_08782/MainTheorem.lean`](Papers/arxiv_2412_08782/MainTheorem.lean): Lemma 2.2, Theorem 1.1, explicit group isomorphisms $S_3 \simeq^* \mathrm{ZM}(3, 2, 2)$ and $\mathrm{Dic}_3 \simeq^* \mathrm{ZM}(3, 4, 2)$, concrete examples ($\mathrm{ZM}(3, 2, 2)$, $\mathrm{ZM}(3, 4, 2)$, $\mathrm{ZM}(13, 6, 12)$, $\mathrm{ZM}(13, 12, 12)$), and joint non-vacuity verification.

### Shared Library Modules (`PaperLib/`)

- [`PaperLib/GroupTheory/Subgroup/Solitary.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Subgroup/Solitary.lean): Solitary subgroups (`Subgroup.IsSolitary`), invariance under group isomorphisms, lattice closure under arbitrary suprema (`Subgroup.SolitarySubgroup`), solitary property for cyclic groups, and failure of infimum closure in semidihedral $2$-groups.
- [`PaperLib/GroupTheory/Subgroup/Density.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/GroupTheory/Subgroup/Density.lean): General subgroup-lattice density (`Group.HasDenseSubgroups`), open-interval and non-coatom equivalences, monotonicity, isomorphism and subgroup transport, normal-subgroup density witnesses, and the Burnside–Roquette unique prime-order subgroup theorem (`IsPGroup.existsUnique_natCard_subgroup_eq_prime_iff`).

## Source Correspondence

| Source Location (`arXiv:2412.08782v1`) | Lean Declaration(s) |
|:--- |:--- |
| Abstract & Sec. 1, Def. of dense solitary subgroups (lines 42, 54–56) | `HasDenseSolitarySubgroups`, `hasDenseSolitarySubgroups_iff_ioo_nonempty`, `hasDenseSolitarySubgroups_iff_not_isCoatom_subgroupOf` |
| Section 1, eq. (1) & valid triples (lines 58–69) | `ZMGroup`, `ZMGroup.ValidParams`, `ZMGroup.multOrder`, `ZMGroup.center_eq` |
| Section 1, Zassenhaus classification (lines 58–62) | `Group.IsZMGroup`, `Group.isZMGroup_iff_exists_zmGroup` |
| Section 1, Calhoun subgroup lattice (lines 69–78) | `ZMGroup.calhounSet`, `ZMGroup.calhounSubgroup`, `ZMGroup.calhounEquiv`, `ZMGroup.natCard_calhounSubgroup` |
| Section 1, Theorem 1.1 (lines 83–85) | `hasDenseSolitarySubgroups_iff_isCyclic_or_zmGroup`, `ZMGroup.hasDenseSolitarySubgroups_iff` |
| Section 1, concrete examples (line 87) | `permFinThreeMulEquivZMGroup`, `hasDenseSolitarySubgroups_perm_fin_three`, `quaternionGroupThreeMulEquivZMGroup`, `hasDenseSolitarySubgroups_quaternionGroup_three`, `hasDenseSolitarySubgroups_zmGroup_3_2_2`, `hasDenseSolitarySubgroups_zmGroup_3_4_2`, `hasDenseSolitarySubgroups_zmGroup_13_6_12`, `hasDenseSolitarySubgroups_zmGroup_13_12_12` |
| Section 1, Theorem A (lines 91–98) | `burnside_roquette_unique_prime_subgroup` |
| Section 2, Lemma 2.1 (lines 106–112) | `isCyclic_of_isPGroup_of_hasDenseSolitarySubgroups`, `hasDenseSolitarySubgroups_isPGroup_iff_isCyclic` |
| Section 2, Lemma 2.2 (lines 116–124) | `ZMGroup.isSolitary_iff`, `ZMGroup.solitarySet_eq`, `ZMGroup.isSolitary_iff_dvd` |
| Section 2, Proof of Theorem 1.1 (lines 128–155) | `HasDenseSolitarySubgroups.isZGroup`, `ZMGroup.isSolitary_iff_of_prime_m`, `ZMGroup.hasDenseSolitarySubgroups_imp`, `ZMGroup.hasDenseSolitarySubgroups_of_prime_params` |
