# On the Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses (`arXiv:2407.04702v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2407.04702v2` (*On the Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses*, Zhengyang Tang and Shuqiang Zhu, 2024; source `n+3_20241009.tex`).

All definitions, lemmas, propositions, remarks, and theorems from the compiled manuscript are proved strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or axiomatized pillars.

## Source & Attribution

- **Title**: *On the Nonexistence of Centered Co-Circular Central Configurations With Three Unequal masses*
- **Author(s)**: Zhengyang Tang, Shuqiang Zhu
- **Copyright**: Copyright © 2024 Zhengyang Tang, Shuqiang Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.04702 (`arXiv:2407.04702v2`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Canonical carriers**: Built directly on `PaperLib.Dynamics.NBody.PowerLaw` (`Dynamics.powerLawPotential`, `Dynamics.powerLawGrad`, `Dynamics.IsPowerLawCentralConfig`, `Dynamics.IsCenteredCosphericalPowerLawCentralConfigWith`, `Dynamics.IsCenteredCosphericalPowerLawCentralConfig`) and `PaperLib.Dynamics.NBodyGeometry.Cocircular` (`Dynamics.NBodyGeometry.IsCocircularCenteredAtCircleCenter`, `Dynamics.NBodyGeometry.IsRegularPolygonConfig`), together with Mathlib's `DihedralGroup n`.
- **Main results formalized** (all declarations in `namespace Papers.arxiv_2407_04702`):
  - **Setup & Cors–Hall–Roberts equations** (`eq:cce2`): ordered circle configuration space `IsCircleAngleOrder` ($\mathcal{K}_0$), `IsCenteredCocircularCC` ($\mathcal{CC}_0$), arbitrary planar angle-sorting normalization `exists_perm_angleOrder_of_isCenteredCospherical`, and `isCenteredCocircularCC_iff_deriv_and_radialSum`.
  - **Dihedral symmetry & quadratic-form criterion** (`lem:Cors`, `lem:key0`, `lemma:key1`, `lemma:keyquadri`): strict convexity of the potential on the angle simplex, unique critical point / global minimizer `minAngleConfig` ($\theta_{\mathbf{m}}$), dihedral equivariance `dihedralAngle_minAngleConfig`, negative quadratic-form obstruction `not_isCenteredCocircularCC_minAngleConfig_of_potentialQuadForm_neg`, cyclic quadrilateral inverse-power inequality `keyquadri_angles` / `keyquadri_circle`, and alternating-sign criterion `potentialQuadForm_alternating_neg`.
  - **Two-groups & two-special-mass nonexistence** (`thm:2group-of-equal-masses`, `thm:twounequal`): `not_isCenteredCospherical_of_two_groups_ne` and `not_isCenteredCospherical_of_two_special` (plus Newtonian $\alpha = 1$ specializations).
  - **Three special masses** (`prop:threesp`, `lemma:one-side`, `rmk:one-side`, `lemma:two-sides`, `rmk:two-sides`, `prp:two-equal-masses`, `thm:threeunequal`): `IsThreeSpecialMasses`, `ThreeBodiesOrderedSymmetrically`, `IsThreeSpecialMassesOrderedSymmetrically`, antipodal nonexistence `not_isCenteredCocircularCC_of_threeSpecial_antipodal`, sign criteria `threeSpecial_one_side*` and `threeSpecial_two_sides*`, equal-pair nonexistence `not_isCenteredCocircularCC_of_threeSpecial_two_equal`, and the main nonexistence theorems `not_isCenteredCocircularCC_of_threeSpecial_not_symm`, `not_isCenteredCocircularCC_minAngleConfig_of_threeSpecial_not_symm`, ordered planar circle `not_isCenteredCospherical_of_ordered_circle_of_threeSpecial_not_symm`, and unordered distinct-special-mass planar/Newtonian forms `not_isCenteredCospherical_of_threeSpecial_pairwise_ne` and `not_newtonian_centered_cocircular_of_threeSpecial_pairwise_ne`.
- **Proof-completion note**: In the preprint's proof of `thm:threeunequal` (`n+3_20241009.tex`, lines 519–556), Case 1 ($1 < m_l < m_s < m_n$ or $m_l < m_s < m_n < 1$) and Case 3 ($m_l < m_s < 1 < m_n$) display two of the three quadratic sign inequalities; including the third sign inequality from `rmk:two-sides` (item 2) and `rmk:one-side` (item 1) respectively closes both cases without ambiguity. Every compiled theorem statement holds verbatim.
- **Non-vacuity & sharpness witnesses**: Genuine $n = 4$ and $n = 5$ systems verify joint satisfiability of all hypotheses and sharpness (`exists_threeSpecial_not_symm_pairwise_ne_five`, `exists_threeSpecial_two_equal_not_symm_five`, `exists_threeSpecial_ordered_symm_five` for `fig:symmetric`, and `regularAngle_four_isCenteredCocircularCC` for the equal-mass square).

## Module Map

- [`Papers/arxiv_2407_04702.lean`](Papers/arxiv_2407_04702/): top-level umbrella module exporting the formalization.
- [`Papers/arxiv_2407_04702/Basic.lean`](Papers/arxiv_2407_04702/Basic.lean): $\mathcal{K}_0$, $\mathcal{CC}_0$, planar normalization, and `eq:cce2`.
- [`Papers/arxiv_2407_04702/Dihedral.lean`](Papers/arxiv_2407_04702/Dihedral.lean): dihedral $D_n$ action on masses and angles and the $H_\theta$ quadratic-form identity.
- [`Papers/arxiv_2407_04702/KeyQuadri.lean`](Papers/arxiv_2407_04702/KeyQuadri.lean): `lemma:keyquadri` (`fig:2quadri`) and alternating-sign quadratic-form negativity.
- [`Papers/arxiv_2407_04702/CorsUniqueness.lean`](Papers/arxiv_2407_04702/CorsUniqueness.lean): `lem:Cors`, `lem:key0`, and `lemma:key1`.
- [`Papers/arxiv_2407_04702/TwoGroups.lean`](Papers/arxiv_2407_04702/TwoGroups.lean): `thm:2group-of-equal-masses` and `thm:twounequal` with planar/Newtonian liftings.
- [`Papers/arxiv_2407_04702/SymmetricLemmas.lean`](Papers/arxiv_2407_04702/SymmetricLemmas.lean): symmetric ordering criteria, `prop:threesp`, `lemma:one-side`/`rmk:one-side`, `lemma:two-sides`/`rmk:two-sides`, and `prp:two-equal-masses`.
- [`Papers/arxiv_2407_04702/Main.lean`](Papers/arxiv_2407_04702/Main.lean): `thm:threeunequal`, planar ordered-circle and distinct-special-mass liftings, and $n = 4, 5$ witnesses.
- `## Formalization Notes`: formalization notes (`None.`).
