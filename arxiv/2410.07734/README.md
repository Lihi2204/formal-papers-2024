# Optimisation Abstraite (`arXiv:2410.07734`)

## Source & Attribution

- **Title**: *Optimisation Abstraite*
- **Author(s)**: Fethi Kadhi
- **Copyright**: Copyright © 2024 Fethi Kadhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.07734 (`arXiv:2410.07734v1`, submitted `2024-10-10`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`; see `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, universal-property equations, propositions, theorems,
corollaries, examples, and solved exercises in Fethi Kadhi's *Optimisation Abstraite*
(`arXiv:2410.07734v1`, submitted `2024-10-10`). Every result is formalized on
canonical `Mathlib.CategoryTheory` carriers inside `namespace Papers.arxiv_2410_07734` and
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

| Source Item (`main.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2410_07734.*`) |
|:--- |:--- |:--- |
| Section 2, Definition 1 & Eq. (1) | `Papers/arxiv_2410_07734/Basic.lean` | `leftKanExtensionHomEquiv`, `leftKanExtensionHomEquiv_apply`, `leftKanExtensionHomEquiv_symm_fac`, `leftKanExtensionHomEquiv_naturality` |
| Section 2, Example 1 ($\mathrm{Lan}_c(*) = H^c$) | `Papers/arxiv_2410_07734/Basic.lean` | `terminalSingletonFunctor`, `representableLeftKanUnit`, `isLeftKanExtension_coyoneda` |
| Section 2, Definition 2 & Eq. (2) | `Papers/arxiv_2410_07734/Basic.lean` | `rightKanExtensionHomEquiv`, `rightKanExtensionHomEquiv_apply`, `rightKanExtensionHomEquiv_symm_fac`, `rightKanExtensionHomEquiv_naturality` |
| Section 2, Adjoint Triple $\mathrm{Lan}_K \dashv K^* \dashv \mathrm{Ran}_K$ | `Papers/arxiv_2410_07734/Basic.lean` | `lanPrecompRanAdjointTriple` |
| Section 2, Example 2 ($\lim_I D \cong \mathrm{Ran}_{\Delta_1}(D)(*)$) | `Papers/arxiv_2410_07734/Basic.lean` | `isLimit_iff_isRightKanExtension_fromPUnit`, `hasLimit_iff_hasRightKanExtension_star`, `isRightKanExtension_fromPUnit_limit`, `limitIsoRightKanExtensionObj` |
| Section 2, Example 3 ($L \dashv R \iff \mathrm{Lan}_L(1_A) = R \land \mathrm{Lan}_L(L) = LR$) | `Papers/arxiv_2410_07734/AdjunctionsAndMonads.lean` | `isLeftKanExtension_right_of_adjunction`, `isLeftKanExtension_comp_of_adjunction`, `adjunctionOfIsLeftKanExtension`, `isLeftAdjoint_iff_isLeftKanExtension` |
| Section 2, Example 4 (Codensity monad on $\mathrm{Ran}_G(G)$) | `Papers/arxiv_2410_07734/AdjunctionsAndMonads.lean` | `codensityUnit`, `codensityUnit_unique`, `codensityMul`, `codensityMul_unique`, `codensityMonadOfIsRightKanExtension` |
| Section 3, Theorem 1 & Eqs. (3)--(4) | `Papers/arxiv_2410_07734/Pointwise.lean` | `hasLeftKanExtension_of_hasPointwise`, `leftKanExtensionObjIsoColimit`, `hasRightKanExtension_of_hasPointwise`, `rightKanExtensionObjIsoLimit` |
| Section 3, Example 5 ($2^x = \sup_{q \le x} 2^q = \inf_{q \ge x} 2^q$) | `Papers/arxiv_2410_07734/Pointwise.lean` | `ratToRealFunctor`, `twoPowRatFunctor`, `twoPowRealFunctor`, `twoPow_eq_sSup_rat_le`, `twoPow_eq_sInf_rat_ge`, `isLeftKanExtension_twoPowReal`, `isRightKanExtension_twoPowReal` |
| Section 3, Corollary 1 | `Papers/arxiv_2410_07734/Pointwise.lean` | `hasLeftKanExtension_of_small_of_hasColimits`, `hasRightKanExtension_of_small_of_hasLimits` |
| Section 3, Definition 3 & Proposition 1 | `Papers/arxiv_2410_07734/Pointwise.lean` | `preservesLeftKanExtension_of_adjunction`, `leftKanExtensionCompIsoOfAdjunction`, `preservesRightKanExtension_of_adjunction` |
| Section 3, Definition 4 & Theorem 2 | `Papers/arxiv_2410_07734/YonedaApplications.lean` | `isPointwiseRightKanExtension_iff_forall_coyoneda`, `isPointwiseLeftKanExtension_iff_forall_yoneda` |
| Section 3, Example 6 (Yoneda & coYoneda lemmas) | `Papers/arxiv_2410_07734/YonedaApplications.lean` | `isPointwiseRightKanExtension_id`, `yonedaEquivFromPointwiseRightKan`, `isPointwiseLeftKanExtension_id` |
| Section 3, Corollary 2 ($\mathrm{Ran}_K(X) K \cong X$, $\mathrm{Lan}_K(X) K \cong X$) | `Papers/arxiv_2410_07734/YonedaApplications.lean` | `isIso_counit_of_isPointwiseRightKanExtension_of_fullyFaithful`, `isIso_unit_of_isPointwiseLeftKanExtension_of_fullyFaithful` |
| Section 3, Theorem 3 ($\mathrm{Lan}_y(y) \cong 1$) | `Papers/arxiv_2410_07734/YonedaApplications.lean` | `lanYonedaSelfIsoId` |
| Section 3, Exercise 1 & Solution ($\mathrm{Lan}_y(F) \dashv \mathrm{restrictedYoneda}(F)$) | `Papers/arxiv_2410_07734/YonedaApplications.lean` | `hasLeftKanExtension_yoneda`, `rightAdjointOfLanYonedaIsoRestrictedYoneda`, `lanYonedaAdjunctionRestrictedYoneda` |

## Formalization Notes

- **Theorem 2(2) (comma category index and contravariant representables)**: In the printed statement
  of Theorem 2(2), the colimit indexing category is written $b \downarrow K$, whereas left Kan
  extensions are computed over the comma category $K \downarrow b$ (as in Theorem 1(1)). The
  formalization (`isPointwiseLeftKanExtension_iff_forall_yoneda`) uses the intended category
  `CostructuredArrow K b` ($K \downarrow b$) via Mathlib's `Functor.LeftExtension.IsPointwiseLeftKanExtension`,
  and represents the contravariant hom-functors $H_c = C(-, c)$ covariantly as
  `(yoneda.obj c).rightOp : C ⥤ (Type v)ᵒᵖ`.
- **Example 5 (codomain carrier $\mathbb{R}_+^*$ vs. $\mathbb{R}$)**: The source preprint takes the
  codomain of $2^-$ to be the ordered set $\mathbb{R}_+^* = (0, \infty)$ while invoking the
  completeness of $\mathbb{R}$ for bounded suprema. The formalization (`twoPowRatFunctor`,
  `twoPowRealFunctor`, `isLeftKanExtension_twoPowReal`, `isRightKanExtension_twoPowReal`) uses
  Mathlib's canonical carrier `ℝ` directly (`ConditionallyCompleteLinearOrder ℝ`) rather than the
  positive subtype `{x : ℝ // 0 < x}`. Because $2^q > 0$ for all $q \in \mathbb{Q}$ and
  $(0, \infty) \hookrightarrow \mathbb{R}$ reflects and preserves order as well as the suprema and
  infima of nonempty bounded subsets of $\{2^q : q \in \mathbb{Q}\}$, the left and right Kan
  extension universal properties along $I : \mathbb{Q} \hookrightarrow \mathbb{R}$ are unchanged.
- **Example 4 (minor diagram-label typos)**: In the codensity-monad diagrams of Example 4, the
  lower-middle vertex is printed as $B$ in the statement and as $G$ in the proof diagrams where the
  codomain category $C$ is intended. The formalization (`codensityUnit`, `codensityMul`,
  `codensityMonadOfIsRightKanExtension`) uses the intended codomain category `C` throughout and
  verifies all three monad axioms (`assoc`, `left_unit`, `right_unit`).
- **Definition 4 (pointwiseness conventions)**: The preprint defines a right Kan extension to be
  pointwise (*simple*) via preservation by all covariant representables $H^c = C(c, -)$, whereas
  Mathlib's `Functor.RightExtension.IsPointwiseRightKanExtension` defines it directly via limit
  cones over $b \downarrow K$. Theorem 2 (`isPointwiseRightKanExtension_iff_forall_coyoneda`)
  establishes their equivalence.
