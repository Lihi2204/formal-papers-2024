# A Primal Approach to the Clarke–Ledyaev Inequality (`arXiv:2412.15640`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mihail Hamamdjiev, Milen Ivanov, and Nadia Zlateva, *A primal approach to
the Clarke-Ledyaev inequality* (`arXiv:2412.15640`, December 2024).

## Formalization Notes

Source: Mihail Hamamdjiev, Milen Ivanov, and Nadia Zlateva, *A primal approach to the
Clarke-Ledyaev inequality* (`arXiv:2412.15640`, December 2024).

None.

## Source & Attribution

- **Title**: *A primal approach to the Clarke-Ledyaev inequality*
- **Author(s)**: Mihail Hamamdjiev, Milen Ivanov, Nadia Zlateva
- **Copyright**: Copyright © 2024 Mihail Hamamdjiev, Milen Ivanov, Nadia Zlateva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.15640 (`arXiv:2412.15640v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, geometric lemmas, intermediate variational propositions, and main primal and dual
Clarke–Ledyaev inequalities in `main.tex` (`arXiv:2412.15640`) are
formalized inside `namespace Papers.arxiv_2412_15640` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). In particular, the fuzzy variational principle
(`lem:p4`, cited from Hamamdjiev–Ivanov 2018) is proved unconditionally from Ekeland's variational
principle and the pre-feasible subdifferential axioms `(P1)`–`(P5)`.

## Module Structure

- `Papers/arxiv_2412_15640.lean`: top-level module importing all formalization components.
- `Papers/arxiv_2412_15640/Defs.lean`: multidirectional intervals `[a, A]` (`multidirInterval`),
  apex cones `C(a; A)` (`apexCone`), `ε`-enlargements `A_ε` (`enlargement`), their closedness,
  boundedness, and convexity properties, the `A`-directional lower derivative `f⁻(x; A)`
  (`dirDeriv`), and the feasible subdifferential axioms `(P1)`–`(P6)` (`IsPreFeasibleSubdiff`,
  `IsFeasibleSubdiff`).
- `Papers/arxiv_2412_15640/BishopPhelps.lean`: primal proof of the Bishop–Phelps lemma
  (`bishop_phelps_lemma`, `lem:bp`) via the quantitative cone non-cancellation inequality
  (`cone_sum_norm_ge`, `lem:app`) and cone maximality (`exists_maximal_in_cone`, `prop:app`).
- `Papers/arxiv_2412_15640/PrimalClarkeLedyaev.lean`: multidirectional Rolle inequality
  (`primal_rolle`, `prop:rol-prim`) and the primal Clarke–Ledyaev multidirectional mean value
  inequality (`primal_clarke_ledyaev`, `thm:primal-cled`, together with the `dom f ∩ A ≠ ∅`
  specializations `primal_clarke_ledyaev_of_inter_nonempty` and `primal_clarke_ledyaev_ereal`).
- `Papers/arxiv_2412_15640/DualityBridge.lean`: two-parameter `EReal` Ekeland principle
  (`ekeland_ereal_two_param`), the fuzzy variational principle (`fuzzy_variational_principle`,
  `lem:p4`), local linear growth from positive multidirectional derivative
  (`growth_of_pos_dirDeriv`, `lem:dir-der-ineq`), and the primal-to-dual bridge
  (`duality_bridge`, `prop:bridge`).
- `Papers/arxiv_2412_15640/DualClarkeLedyaev.lean`: the dual Clarke–Ledyaev inequality for any
  feasible subdifferential (`clarke_ledyaev_inequality` and `clarke_ledyaev_inequality_real_form`,
  `thm:DualCLI`) together with concrete non-vacuity checks on `ℝ`.

## Paper-to-Lean Correspondence

| Source Reference | Lean Declaration |
|:--- |:--- |
| Section 1, `[a, A]`, `C(a; A)`, `A_ε` | `multidirInterval`, `apexCone`, `enlargement` |
| Section 1, Equation `eq:d-def` (`f⁻(x; A)`) | `dirDeriv` |
| Definition `def:subdef` (`(P1)`–`(P6)`) | `IsPreFeasibleSubdiff`, `IsFeasibleSubdiff` |
| Theorem `thm:primal-cled` | `primal_clarke_ledyaev`, `primal_clarke_ledyaev_of_inter_nonempty`, `primal_clarke_ledyaev_ereal` |
| Theorem `thm:DualCLI` | `clarke_ledyaev_inequality`, `clarke_ledyaev_inequality_real_form` |
| Section 2, Remark (`[a, A]` closed & bounded) | `isClosed_multidirInterval`, `isBounded_multidirInterval` |
| Lemma `lem:bp` (and Appendix proof) | `bishop_phelps_lemma` |
| Proposition `prop:rol-prim` | `primal_rolle` |
| Lemma `lem:p4` | `fuzzy_variational_principle` |
| Lemma `lem:dir-der-ineq` | `growth_of_pos_dirDeriv` |
| Proposition `prop:bridge` | `duality_bridge` |
| Appendix, Lemma `lem:app` | `cone_sum_norm_ge` |
| Appendix, Lemma `prop:app` | `exists_maximal_in_cone` |
