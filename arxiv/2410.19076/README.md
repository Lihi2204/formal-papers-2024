# Minimizing Monochromatic Subgraphs of $K_{n,n}$ (`arXiv:2410.19076`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*,
corresponding to the staged source `duluth_paper.tex`
(`arXiv:2410.19076`, dated 2026-02-19; no explicit `vN` tag is recorded in the staged metadata).

## Formalization Notes

Source checked: Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*,
`arXiv:2410.19076` (staged source `duluth_paper.tex`, dated
2026-02-19; no explicit `vN` version tag is present in the staged metadata).

### 1. Empty-support feasibility in the Section 3 definition of $h_r(P_1, P_2)$

- **Location**: Section 3, definition of $h_r: \mathcal{P}(\mathcal{P}([r])) \times
  \mathcal{P}(\mathcal{P}([r])) \to [0,2]$ (`duluth_paper.tex`, line 321).
- **Statement in source**: The paper defines $h_r(P_1, P_2) = 2$ if there exist $R_1 \in P_1$ and
  $R_2 \in P_2$ with $R_1 \cap R_2 = \emptyset$, and otherwise defines $h_r(P_1, P_2)$ as the
  minimum value of $m$ in the linear program with constraints (1)–(4) plus $a(R)^* = 0$ for
  $R \notin P_1$ and $b(R)^* = 0$ for $R \notin P_2$, stating that this linear program is feasible
  whenever no $R_1 \in P_1$ and $R_2 \in P_2$ are disjoint.
- **Note**: When $P_1 = \emptyset$ or $P_2 = \emptyset$, the disjointness condition holds
  vacuously (no $R_1 \in P_1, R_2 \in P_2$ are disjoint), yet the support constraints force
  $a(R)^* = 0$ for all $R \subseteq [r]$ (when $P_1 = \emptyset$) or $b(R)^* = 0$ for all
  $R \subseteq [r]$ (when $P_2 = \emptyset$). Consequently $\sum_R a(R)^* = 0 \ne 1$ or
  $\sum_R b(R)^* = 0 \ne 1$, violating constraint (2), so the feasible set is empty.
- **Lean witnesses**: `Papers.arxiv_2410_19076.lpFeasibleSet_empty_left` and
  `Papers.arxiv_2410_19076.lpFeasibleSet_empty_right` in
  `Papers/arxiv_2410_19076/ColoringProblem.lean` prove `lpFeasibleSet r ∅ P₂ = ∅` and
  `lpFeasibleSet r P₁ ∅ = ∅` for every $r \in \mathbb{N}$ and all $P_1, P_2$.
- **Formalization**: Defining $h_r(P_1, P_2) = 2$ whenever $P_1 = \emptyset$, $P_2 = \emptyset$, or there
  exist disjoint $R_1 \in P_1$ and $R_2 \in P_2$ (`supportLPValue` in
  `Papers/arxiv_2410_19076/ColoringProblem.lean`) restores feasibility and attainment on every
  remaining pair (`lpFeasibleSet_nonempty`, `exists_min_lpFeasibleSet`). Because every valid
  coloring solution has nonempty supports (`∑ a = ∑ b = 1`), this leaves $g^*(r)$ and all
  subsequent theorems (Theorems 1–8 and Propositions 1–7) completely unchanged.

## Source & Attribution

- **Title**: *Minimizing Monochromatic Subgraphs of $K_{n,n}$*
- **Author(s)**: Charles Gong
- **Copyright**: Copyright © 2026 Charles Gong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19076 (`arXiv:2410.19076v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, corollary, theorem, worked example, and conjecture in the
compiled source (`duluth_paper.tex`, Sections 1–8: Definitions 1–8, Lemmas 1–7, Corollary 1,
Propositions 1–7, Theorems 1–8, and Conjectures 1–4) is formalized in Lean 4 inside
`namespace Papers.arxiv_2410_19076` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

The extremal quantity $g(n,r)$ is modeled directly on Mathlib's complete bipartite graph
`completeBipartiteGraph (Fin n) (Fin n)` and `SimpleGraph.EdgeLabeling`, rational LP attainment
uses `TauCeti.IsRationalPolyhedron` and `exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron`,
and the Section 4 continuum coloring-square bridge uses `MeasureTheory.volume` on
`Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1`.

One small feasibility omission in the Section 3 definition of $h_r(P_1, P_2)$ when $P_1 = \emptyset$
or $P_2 = \emptyset$ is documented with Lean witnesses and repaired cleanly in
`## Formalization Notes` (without changing $g^*(r)$ or any subsequent theorem).

## Section-to-Module Map

| Paper Section & Results | Lean Module | Key Declarations (`Papers.arxiv_2410_19076.*`) |
| --- | --- | --- |
| Sections 1–3: Defs 1–5 ($g(n,r)$, coloring squares, $a_i, b_i, a(R), b(R)$, coloring constraints) | `Papers/arxiv_2410_19076/Defs.lean` | `touchCount`, `bipartiteMinMonoTouch`, `coloringSquareEquiv`, `touchCount_eq_card_proj_add`, `bipartiteMinMonoTouch_four_two_le`, `colorMarginal`, `IsColoringSolution` |
| Section 3 (Def 6, LP formulation), Section 4 (Lemma 1), Section 5 (Lemmas 2 & 5, Defs 7–8) | `Papers/arxiv_2410_19076/ColoringProblem.lean` | `lpFeasibleSet`, `lpFeasibleSet_empty_left`, `supportLPValue`, `bipartiteAsymptoticMonoTouch`, `IsOptimalColoringSolution`, `bipartiteAsymptoticMonoTouch_eq_sInf`, `sum_mul_colorMarginal_ge_one`, `sum_colorMarginal_eq_sum_card_mul`, `familyWeight`, `upwardClosure`, `IsColoringSolution.eq_zero_of_card_le_of_add_lt_inv` |
| Section 3 (rational LP attainment, Theorems 1–3) & Section 4 (continuum $[0,1]^2$ bridge, Theorems 4–5) | `Papers/arxiv_2410_19076/Asymptotics.lean` | `isRationalPolyhedron_lpFeasibleSet`, `exists_rational_optimal_coloringSolution`, `bipartiteMinMonoTouch_ge_asymptotic`, `exists_period_bipartiteMinMonoTouch_eq`, `exists_const_bipartiteMinMonoTouch_le`, `exists_unitSquareColoring_of_isColoringSolution`, `isColoringSolution_of_unitSquareColoring`, `two_div_sqrt_le_bipartiteAsymptoticMonoTouch`, `bipartiteAsymptoticMonoTouch_sq` |
| Section 5: Lemmas 3, 4, 6, 7 & Corollary 1 | `Papers/arxiv_2410_19076/AreaBounds.lean` | `sum_mul_le_sub_inv_card`, `sum_min_and_sum_max_bounds`, `sum_min_and_sum_max_subset_bounds`, `sum_union_mul_le_cross`, `sum_union_mul_le_same` |
| Section 5: Propositions 1–4 ($r = 2, 3, 5, 6$) | `Papers/arxiv_2410_19076/SmallColorsLow.lean` | `bipartiteAsymptoticMonoTouch_two`, `bipartiteAsymptoticMonoTouch_three`, `prop3_claim1`, `prop3_claim2`, `bipartiteAsymptoticMonoTouch_five`, `bipartiteAsymptoticMonoTouch_six` |
| Section 5: Propositions 5–6 ($r = 7, 8$) | `Papers/arxiv_2410_19076/SmallColorsHigh.lean` | `prop5_claim1`, `prop5_claim2`, `bipartiteAsymptoticMonoTouch_seven`, `bipartiteAsymptoticMonoTouch_eight` |
| Section 6: Target function & Claims 1–3 algebraic bounds | `Papers/arxiv_2410_19076/TargetInequalities.lean` | `squareMinusOneTarget`, `squareMinusOneTarget_claim_one_lt`, `squareMinusOneTarget_claim_two_lt`, `squareMinusOneTarget_claim_three_lt` |
| Section 6: Theorem 6 ($r = t^2 - 1$, $t \ge 3$) & $r = 24$ example | `Papers/arxiv_2410_19076/SquareMinusOne.lean` | `exists_sq_sub_one_coloringSolution`, `thm6_claim1`, `thm6_claim2`, `thm6_claim3`, `bipartiteAsymptoticMonoTouch_sq_sub_one`, `bipartiteAsymptoticMonoTouch_twentyfour` |
| Section 7: Two-block construction, Theorems 7–8, $r = 28$ example & exhaustiveness | `Papers/arxiv_2410_19076/UniversalUpperBound.lean` | `twoBlockColoringA`, `twoBlockColoringB`, `isColoringSolution_twoBlockColoring`, `twoBlockColoring_no_double_overlap`, `bipartiteAsymptoticMonoTouch_le_of_sq_le_le_mul_succ`, `bipartiteAsymptoticMonoTouch_twenty_eight_le`, `bipartiteAsymptoticMonoTouch_le_of_mul_succ_le_le_sq_succ`, `exists_universal_upper_bound_regime` |
| Section 8: Proposition 7 & Conjectures 1–4 | `Papers/arxiv_2410_19076/Conjectures.lean` | `not_exists_strict_max_colorMarginal_of_isOptimal`, `Conjecture1`, `Conjecture2`, `Conjecture3`, `Conjecture4` |
| Umbrella module | `Papers/arxiv_2410_19076.lean` | Re-exports all 10 modules above |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2410_19076'
lake exe axioms --module 'Papers.arxiv_2410_19076'
```
