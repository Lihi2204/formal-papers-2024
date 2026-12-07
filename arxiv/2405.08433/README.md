# On Finite Groups in Which the Twisted Conjugacy Classes of the Unit Element Are Subgroups (`arXiv:2405.08433`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Chiara Nicotera, *"On finite groups in which the twisted conjugacy classes of the unit element are subgroups"* (`arXiv:2405.08433`, DOI `10.1007/s00013-024-02025-6`, *Archiv der Mathematik*).

## Source & Attribution

- **Title**: *On finite groups in which the twisted conjugacy classes of the unit element are subgroups*
- **Author(s)**: Chiara Nicotera
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.08433 (`arXiv:2405.08433v1`); DOI: https://doi.org/10.1007/s00013-024-02025-6; Archiv der Mathematik (Rank #192)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, constructions, lemmas, propositions, Theorem A, and its corollary in `main.tex` (compiled lines 1–284 up to `\end{document}`) are formalized completely inside `namespace Papers.arxiv_2405_08433` strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and full reuse of canonical group-theoretic foundations from `Mathlib`, `TauCeti`, and `PaperLib` (including `MonoidHom.twistedConj`, `MonoidHom.IsTwistedConj`, `MonoidHom.reidemeisterNumber`, `TauCeti.fixedSubgroup`, `TauCeti.RestrictedProductGroup`, `RestrictedProduct`, `MulAut.centralAut`, `Subgroup.IsInternalCentralProduct`, `IsExtraspecialPGroup`, `Group.CentralProduct`, `TauCeti.HeisenbergGroup`, `ModularMaximalCyclicGroup`, and `Group.ExtraspecialPlus` / `Group.ExtraspecialMinus`).

## Module Map

- `Papers/arxiv_2405_08433.lean`: Umbrella module importing and re-exporting all six formalization modules.
- [Basic.lean](Papers/arxiv_2405_08433/Basic.lean): Section 1 bridges (`twistedUnitClass`, `IsTwistedUnitSubgroup`, `HasTwistedUnitSubgroupProperty`, `IsTwistedConjCongruence`), index cardinality (`|G : C_G(φ)|`), Reidemeister number `1` characterization, basic examples ($S_3$, central automorphisms, class $\le 2$, abelian groups), and the congruence characterization of abelian groups.
- [OddPGroupDef.lean](Papers/arxiv_2405_08433/OddPGroupDef.lean): Construction of the odd-prime groups `NicoteraGroup p n` ($n \ge 2$) of order $p^{3n-1}$ and nilpotency class $n$, odd-prime $(1+p)$-adic lifting arithmetic, power identities, and centralizer bounds.
- [TheoremA.lean](Papers/arxiv_2405_08433/TheoremA.lean): Full proof of Theorem A (`theorem_A_odd_prime`, `theorem_A`), the $n = 2$ Problem 3 counterexample (`nicoteraGroup_two_problem3_witness`), and the infinite non-nilpotent restricted direct product (`NicoteraInfiniteGroup` via `TauCeti.RestrictedProductGroup`, `corollary_infinite_nonNilpotent`).
- [TwoGroupExamples.lean](Papers/arxiv_2405_08433/TwoGroupExamples.lean): Counterexample automorphisms for the $2$-group analogue `NicoteraTwoGroup n`, dihedral $2$-groups `DihedralGroup (2 ^ (n - 1))` ($n > 2$), and `QuaternionGroup 2`, including center-fixing witnesses on `DihedralGroup 4` and `QuaternionGroup 2`.
- [PrimeCubeAndCentralProduct.lean](Papers/arxiv_2405_08433/PrimeCubeAndCentralProduct.lean): Central-product lifting lemma on `Subgroup.IsInternalCentralProduct` and `Group.CentralProduct`, and center-fixing counterexample automorphisms for every non-abelian group of order $p^3$.
- [Extraspecial.lean](Papers/arxiv_2405_08433/Extraspecial.lean): Symplectic central-product peeling (arbitrary extraspecial $p$-groups and finite iterated peeling), the main Proposition for extraspecial $p$-groups (`proposition_extraspecial`), and intended-domain witnesses.

## Source Correspondence

| Compiled Source (`main.tex`) | Lean 4 Declaration (`Papers.arxiv_2405_08433.*`) |
|:--- |:--- |
| §1 (`L90–96`): `[G, \varphi] = [1]_\varphi`, `|[G, \varphi]| = |G : C_G(\varphi)|`, `R(\varphi)` | `twistedUnitClass`, `natCard_eq_natCard_fixedSubgroup_mul_natCard_twistedUnitClass`, `natCard_twistedUnitClass_eq_index_fixedSubgroup`, `reidemeisterNumber_eq_one_iff_twistedUnitClass_eq_univ` |
| §1 (`L92, L98–102`): `id_G`, `0_G`, `S_3` inner counterexample, `Aut_C G`, class $\le 2$, abelian groups | `isTwistedUnitSubgroup_id`, `isTwistedUnitSubgroup_one`, `isTwistedConj_one`, `not_isTwistedUnitSubgroup_conj_perm_fin_three`, `not_isTwistedUnitSubgroup_conj_inv_perm_fin_three`, `isTwistedUnitSubgroup_of_mem_centralAut`, `isTwistedUnitSubgroup_conj_of_nilpotencyClass_le_two`, `hasTwistedUnitSubgroupProperty_of_isMulCommutative` |
| §1 Proposition (`L108–117`): abelian iff inner congruence | `isMulCommutative_iff_exists_isTwistedConjCongruence_conj`, `isMulCommutative_iff_forall_isTwistedConjCongruence` |
| §2 `G(n, p)` (`L139–143`): construction, `G'`, class `n`, regular/normal cyclic subgroups | `NicoteraGroup`, `NicoteraGroup.nat_card`, `NicoteraGroup.commutator_eq`, `NicoteraGroup.nilpotencyClass_eq`, `NicoteraGroup.zpowers_normal_of_mem_baseSubgroup`, `NicoteraGroup.zpowers_commutatorElement_normal` |
| §1–2 Theorem A (`L128–130, 144–181, 185, 204`) | `NicoteraGroup.hasTwistedUnitSubgroupProperty`, `theorem_A_odd_prime`, `theorem_A`, `nicoteraGroup_two_problem3_witness` |
| §3 Corollary (`L187–202`): infinite non-nilpotent group with `[G, φ] ≤ G` | `NicoteraInfiniteGroup`, `infinite_nicoteraInfiniteGroup`, `not_isNilpotent_nicoteraInfiniteGroup`, `hasTwistedUnitSubgroupProperty_nicoteraInfiniteGroup`, `corollary_infinite_nonNilpotent` |
| §3 $2$-group examples (`L210–224`): `G_2(n)`, `D_{2^n}`, `D_8`, `Q_8` | `NicoteraTwoGroup`, `not_hasTwistedUnitSubgroupProperty_nicoteraTwoGroup`, `not_hasTwistedUnitSubgroupProperty_dihedralTwoPow`, `dihedralFourAut_eqOn_center`, `not_isTwistedUnitSubgroup_dihedralFourAut`, `quaternionTwoAut_eqOn_center`, `not_isTwistedUnitSubgroup_quaternionTwoAut` |
| §3 Lemma (`L232–239`): central product lifting | `centralProductLiftAut`, `twistedUnitClass_centralProductLiftAut`, `exists_aut_not_isTwistedUnitSubgroup_of_centralProduct`, `exists_aut_not_isTwistedUnitSubgroup_centralProduct` |
| §3 Lemma (`L241–258`): non-abelian groups of order $p^3$ | `heisenbergAut_eqOn_center`, `not_isTwistedUnitSubgroup_heisenbergAut`, `modularZeroAut_eqOn_center`, `not_isTwistedUnitSubgroup_modularZeroAut`, `exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_card_eq_prime_cube`, `not_hasTwistedUnitSubgroupProperty_of_card_eq_prime_cube` |
| §3 Proposition (`L227–228, 260`): extraspecial $p$-groups | `exists_centralProduct_order_prime_cube_of_isExtraspecialPGroup`, `exists_extraspecial_factor_peeling`, `proposition_extraspecial`, `proposition_extraspecial'`, `not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup` |

## Verification

Verified on a single frozen commit strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2405_08433'
lake exe axioms --module 'Papers.arxiv_2405_08433'
```
