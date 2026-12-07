# Formalization of *On commutative set-theoretic solutions of the Pentagon Equation* (`arXiv:2404.13758v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sections 1–6 of Marco Castelli's preprint *On commutative set-theoretic solutions of the Pentagon Equation* (`arXiv:2404.13758v1`), verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On commutative set-theoretic solutions of the Pentagon Equation*
- **Author / Creator**: Marco Castelli
- **Copyright**: Copyright © 2024 Marco Castelli (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2404.13758](https://arxiv.org/abs/2404.13758) (`arXiv:2404.13758v1`, 2024-04-21)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2404_13758/` and `Papers/arxiv_2404_13758.lean`) — together with the supporting shared modules `PaperLib.Algebra.YangBaxter.PentagonEquation`, `PaperLib.GroupTheory.SpecificGroups.SmallOrder`, and `PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle` — constitutes an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by the original author (Marco Castelli) of this formalization or its adaptations is implied.

## Formalization Notes

- **Compiled TeX scope**: Formalizes all formalizable definitions, examples, lemmas, propositions, theorems, and corollaries in the compiled TeX body (`main_ArXiv.tex`, lines 70–684, `arXiv:2404.13758v1`). Text after `\end{document}`, `%`-commented draft sections/remarks, and bibliography metadata are excluded.
- **Generalizations beyond the source hypotheses**:
  - In Section 2, `\label{lemimp11}` (`Papers.arxiv_2404_13758.thetaPerm_smul_eq`, `Papers.arxiv_2404_13758.theta_smul_eq`) and `\label{teo1}` (`Papers.arxiv_2404_13758.isSemiregular_assocPermGroup`) hold without finiteness of $S$; in `\label{cosimpo}`, the block-system condition on the congruence partition follows automatically from semiregularity and unique orbit-class intersection (`Papers.arxiv_2404_13758.isBlockSystem_conClasses_of_isSemiregular`).
  - In Section 3, `\label{lemgr}` (`Papers.arxiv_2404_13758.existsUnique_thetaPerm_eq_of_mem_orbit`), the left-zero realization corollary (`Papers.arxiv_2404_13758.exists_leftZeroPermMap_eq_of_isLeftZero`), and the bijection forms of `\label{cardretr}` (`Papers.arxiv_2404_13758.natCard_ret_eq_natCard_assocPermGroup`, `Papers.arxiv_2404_13758.natCard_retractClass_mul_assocPermGroup`) hold on arbitrary (including infinite) carriers.
  - In Section 4, the regularity characterization (`Papers.arxiv_2404_13758.isIrretractable_iff_isRegular_assocPermGroup`), classification (`Papers.arxiv_2404_13758.nonempty_solEquiv_groupIrretractableMap_assocPermGroup`), and uniqueness theorem (`Papers.arxiv_2404_13758.solEquiv_groupIrretractableMap_of_assocPermGroup_mulEquiv`) hold for all nonempty (possibly infinite) irretractable commutative non-degenerate solutions.
  - In Section 5, the orbit-subsolution isomorphism (`Papers.arxiv_2404_13758.orbitRestrictSolEquivRet`) and the converse direction of `\label{costruzlz}` (`Papers.arxiv_2404_13758.exists_leftZeroExtMap_solEquiv`) hold for arbitrary (finite, infinite, or empty) non-degenerate solutions on left-zero semigroups, resolving the infinite case noted in the paper's Remark (lines 560–562).
- **Standing nonemptiness convention**: Following Section 1 (`main_ArXiv.tex`, line 121: *"Let $S$ be a non-empty set"*), results comparing `S` with non-empty groups (`MulAction.IsRegular`, `|\mathrm{Ret}(S, s)| = |\mathcal{G}(S, s)|`, `(S, s) \cong (G, s_G)`, `Ret(X \times G, s) \cong (G, s_G)`, and the involutive characterization of `leftZeroCoboundaryMap`) carry `[Nonempty S]` / `[Nonempty X]`.
- **Left-group example requires $G$ to be abelian (`main_ArXiv.tex:273–275`, `arXiv:2404.13758v1`)**:
  - The Section 2 example considers a left group $S \cong E \times G$ ($E$ a left-zero semigroup, $G$ an arbitrary group), a regular subgroup $\mathcal{G} \le \mathrm{Sym}(E)$ acting via $g(e, f) = (g(e), f)$, and the congruence $\sim$ defined by equality in the first coordinate, applying `\label{cosimpo}` to obtain a commutative non-degenerate solution on $(S, \cdot)$.
  - Theorem `\label{cosimpo}` requires $(S, \cdot)$ to be a weak commutative semigroup ($x \cdot y \cdot z = x \cdot z \cdot y$). On $E \times G$ with componentwise multiplication $(e_1, g_1)(e_2, g_2) = (e_1, g_1 g_2)$, weak commutativity holds if and only if $G$ is abelian (`Papers.arxiv_2404_13758.isWeakCommutative_leftGroup_iff`). Thus `Papers.arxiv_2404_13758.leftGroupCosimpoMap` is always a non-degenerate pentagon solution (`Papers.arxiv_2404_13758.isSolution_leftGroupCosimpoMap`, `Papers.arxiv_2404_13758.isNondegenerate_leftGroupCosimpoMap`), and is commutative if and only if $G$ is abelian (`Papers.arxiv_2404_13758.isCommutative_leftGroupCosimpoMap_iff`).
  - **Counterexample (`Papers/arxiv_2404_13758/SemiRegular.lean`)**: Taking $E = \mathrm{LeftZeroSemigroup}(\mathrm{Fin}\ 2)$, $G = S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\ 3)$, $\mathcal{G} = \top \le \mathrm{Sym}(E)$ (`Papers.arxiv_2404_13758.isRegular_top_perm_leftZeroSemigroup_fin_two`), and basepoint $e_0 = \langle 0 \rangle$:
    - `Papers.arxiv_2404_13758.not_isWeakCommutative_leftGroup_fin_two_perm_fin_three` proves $E \times S_3$ is not weak commutative.
    - `Papers.arxiv_2404_13758.isSolution_and_isNondegenerate_leftGroupCosimpoMap_fin_two_perm_fin_three` verifies the resulting map satisfies `Pentagon.IsSolution` and `Pentagon.IsNondegenerate`.
    - `Papers.arxiv_2404_13758.not_isCommutative_leftGroupCosimpoMap_fin_two_perm_fin_three` proves this map fails `YangBaxter.IsCommutative`.
  - **Repaired theorem**: Adding commutativity of $G$ (`[CommGroup G]`) restores all hypotheses of `\label{cosimpo}` and yields commutativity (`Papers.arxiv_2404_13758.isCommutative_leftGroupCosimpoMap_of_commGroup`).

## Module Architecture

| Module | Paper Section | Core Contents |
| :--- | :--- | :--- |
| `PaperLib.Algebra.YangBaxter.PentagonEquation` | Prerequisite (Section 1) | `Pentagon.IsSolution`, `Pentagon.mul`, `Pentagon.theta`, `Pentagon.toSemigroup`, `Pentagon.IsWeakCommutative`, `Pentagon.IsNondegenerate`, `Pentagon.assocPermGroup`, `Pentagon.IsSubsolution`, involutive commutativity/non-degeneracy, `idemEndMap`, `elemAbelianTwoMap`, `commIdemMap` |
| `PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle` | Prerequisite (Section 2) | `MulAction.IsSemiregular`, `MulAction.IsRegular`, `MulAction.IsBlock`, `MulAction.IsBlockSystem` |
| `PaperLib.GroupTheory.SpecificGroups.SmallOrder` | Prerequisite (Sections 4, 6) | Elementary abelian $p$-groups and exponent-$2$ classification, finite groups of order $p^2$, canonical split metacyclic model `Group.SmallOrder.NonAbelianPQ`, classification of groups of order $pq$ ($p > q$ primes) |
| `Papers.arxiv_2404_13758.Basic` | Section 1 | Bundled equational characterizations, `\label{primies}` constructions and witnesses, orbit-union subsolutions |
| `Papers.arxiv_2404_13758.SemiRegular` | Section 2 | Semiregularity of $\mathcal{G}(S, s)$, `\label{cosimpo}` construction, left-group $E \times G$ analysis and counterexample, left-zero `\label{coroperir}` |
| `Papers.arxiv_2404_13758.Retraction` | Section 3 | Retraction congruence and $\mathrm{Ret}(S, s)$, irretractability, cardinality formulas `\label{cardretr}` |
| `Papers.arxiv_2404_13758.Irretractable` | Section 4 | Irretractability of $\mathrm{Ret}(S, s)$, regularity criterion `\label{carattirr}`, `(G, s_G)` family `\label{esfond}`, classification `\label{classif}` & `\label{coroclass}`, involutive corollary |
| `Papers.arxiv_2404_13758.LeftZeroExtension` | Section 5 | Orbit subsolution `Ret(S, s) \cong (Z, s|_{Z\times Z})`, extension construction `\label{costruzlz}`, coboundary family, cyclic classification `\label{classcic}` |
| `Papers.arxiv_2404_13758.SmallSize` | Section 6 | Complete pairwise-distinct classifications on left-zero semigroups of sizes $p$, $pq$, and $p^2$ and their irretractable corollaries |
| `Papers.arxiv_2404_13758` | Umbrella | Re-exports all six paper modules |
