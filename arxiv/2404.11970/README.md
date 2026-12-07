# More on the (Uniform) Mazur Intersection Property (`arXiv:2404.11970`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Deepak Gothwal, *More on the (Uniform) Mazur Intersection Property* (`arXiv:2404.11970`), proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

### 1. Missing upper bound `δ < 1` in Section 3, Theorem (`\label{thm}` (b))

- **Source location**: `main.tex`, lines 367–379 (`\label{thm}`, condition `(b)`).
- **Note**: Condition `(b)` reads:
  > For every $t > 0$, there exists $\delta > 0$ such that for every $f \in S(X^*)$, there exists $x \in S(X)$ satisfying $\mathrm{diam}(S(B(X^*), x, f(x)(1 - \delta))) < t$.

  Without the upper bound $\delta < 1$, choosing $\delta = 3$ gives $1 - \delta = -2 < 0$, so $f(x) < 0$ produces positive thresholds $f(x)(1 - \delta)$ unrelated to slices containing $f$ (and the proof of `(b) \implies (c)` at line 397 uses $\delta / (1 - \delta) > 0$, which implicitly requires $\delta < 1$). Even enforcing Definition 2.1's standing slice-threshold condition $0 < f(x)(1 - \delta) < 1$ so that every slice is genuine and nonempty, literal condition `(b)` fails to imply `(a)` or `(c)`: on $X = (\mathbb{R}^2, \lVert \cdot \rVert_\infty)$ (`Fin 2 → ℝ`), for any $t > 0$ and $\delta = 3$, setting $\eta = \min(1/4, t/9)$ and choosing $x \in S(X)$ near a corner of the $\ell_\infty^2$ square gives $f(x)(1 - 3) = 1 - \eta / 2 \in (0, 1)$, cutting out a genuine nonempty weak-star slice around an extreme coordinate functional $\pm e_i^*$ of diameter $\le 4\eta < t$, whereas $X$ fails the MIP, `(a)`, and `(c)`.
- **Compiling Lean counterexample**: `Papers.arxiv_2404_11970.exists_delta_pos_diam_weakStarUnitBallSlice_lt_pi_fin_two` in [`DualDentingModulus.lean`](Papers/arxiv_2404_11970/DualDentingModulus.lean) proves on the Banach space `Fin 2 → ℝ` (`‖·‖_∞`, with `2 ≤ Module.rank ℝ (Fin 2 → ℝ)`) that:
  1. literal condition `(b)` (`∃ δ > 0`) holds for all `t > 0` (via `δ = 3`) with genuine nonempty slice thresholds `0 < f x * (1 - δ) ∧ f x * (1 - δ) < 1`,
  2. `IsUniformlyWeakStarDenting (Fin 2 → ℝ)` fails, and
  3. additive condition `(a)` fails.
- **Amended formalization**: `Papers.arxiv_2404_11970.isUniformlyWeakStarDenting_tfae` in [`DualDentingModulus.lean`](Papers/arxiv_2404_11970/DualDentingModulus.lean) includes `0 < δ ∧ δ < 1` in condition `(b)` and proves the full three-way equivalence when `2 ≤ Module.rank ℝ E`.

## Source & Attribution

- **Title**: *More on the (uniform) Mazur intersection property*
- **Author(s)**: Deepak Gothwal
- **Copyright**: Copyright © 2024 Deepak Gothwal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11970 (`arXiv:2404.11970v1`); DOI: https://doi.org/10.4064/sm231207-19-4; Studia Mathematica (Rank #97)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results across Sections 2–6 of `main.tex` are formalized faithfully on canonical normed-space, dual-space, slice, uniform-convexity, and $\ell^p$-direct-sum carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **One source statement discrepancy repaired**: Condition `(b)` of `\label{thm}` in Section 3 (`main.tex:373-376`) omits the upper bound $\delta < 1$ on $\delta > 0$. Even restricting to genuine nonempty weak-star slices with $0 < f(x)(1 - \delta) < 1$, a compiling counterexample on `(Fin 2 → ℝ, ‖·‖_∞)` (`δ = 3`) and the sharp repaired equivalence (`0 < δ ∧ δ < 1`) are documented in `## Formalization Notes`.
- **Standing dimension assumptions made explicit**: Moduli $s(x, f, t)$ and $s^*(f, x, t)$ take infima over nonzero vectors/functionals in hyperplanes $\ker f$ or $\{h : h(x) = 0\}$, and the unit-sphere modulus of convexity $\delta_E^{\mathrm{sph}}(t)$ matches the closed-ball modulus when $\dim E \ge 2$. Under Lean's real-valued infimum convention (`Real.sInf ∅ = 0`), results requiring non-trivial hyperplanes or unit spheres state `2 ≤ Module.rank ℝ E` or `[Nontrivial E]` explicitly; all-dimension versions are also included where they hold unconditionally.

## Section-to-Module Map

| Paper section | Lean module | Main results |
|:--- |:--- |:--- |
| Section 2 & 2.1 | [`PrimalDentingModulus.lean`](Papers/arxiv_2404_11970/PrimalDentingModulus.lean) | `hasMazurIntersectionProperty_iff_weakStarSemidenting`, `hasUniformMazurIntersectionProperty_iff_uniformlyWeakStarSemidenting`, `uniformConvexSpace_iff_forall_pos_sphereModulusOfConvexity`, `primalDentingModulus*`, `IsUniformlyDenting`, `diam_unitBallSlice_lt_of_primalDentingModulusAtVec_pos`, `le_primalDentingModulusAtVec_of_diam_unitBallSlice_lt`, `isDentingPoint_iff_forall_primalDentingModulusAt_pos`, `primalDentingModulus_eq_sInf_of_dense` |
| Section 3 | [`DualDentingModulus.lean`](Papers/arxiv_2404_11970/DualDentingModulus.lean) | `dualDentingModulus*`, `IsUniformlyWeakStarDenting`, `diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos`, `isWeakStarDentingPoint_iff_forall_dualDentingModulusAt_pos`, `le_one_sub_of_diam_weakStarUnitBallSlice_lt'`, `diam_weakStarUnitBallSlice_le_ratio'`, `diam_weakStarUnitBallSlice_le_two_mul_of_nat`, `isUniformlyWeakStarDenting_tfae`, `exists_delta_pos_diam_weakStarUnitBallSlice_lt_pi_fin_two`, `semidentingModulus*`, `isWeakStarSemidentingPoint_iff_forall_semidentingModulusAt_pos`, `hasMazurIntersectionProperty_iff_forall_semidentingModulusAt_pos`, `hasUniformMazurIntersectionProperty_iff_forall_semidentingModulus_pos` |
| Section 4 | [`HyperplaneUMIP.lean`](Papers/arxiv_2404_11970/HyperplaneUMIP.lean) | `hasHyperplaneMazurIntersectionProperty_iff_weakStarDenting`, `HasHyperplaneUniformMazurIntersectionProperty`, `IsUniformlyWeakStarDentingSlice`, `weakStarSliceExclusionSet`, `exists_beta_lt_alpha_of_isUniformlyWeakStarDentingSlice`, `hyperplaneUMIP_tfae`, `isUniformlyWeakStarDenting_tfae_of_two_le_rank`, `dualDentingModulus_div_four_le_*`, `*div_twenty_le_dualDentingModulus` |
| Section 5 | [`SliceModulus.lean`](Papers/arxiv_2404_11970/SliceModulus.lean) | `sliceDistModulus*`, `weakStarUnitBallSlice_subset_ball_of_sliceDistModulusAtVec_pos`, `hasMazurIntersectionProperty_iff_forall_sliceDistModulusAt_pos`, `hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos`, `diam_weakStarUnitBallSlice_lt_of_two_mul_*`, `two_mul_*_le_sliceDistModulus`, `euclideanSpace_fin_two_joint_nonvacuity` |
| Section 6 | [`LpSumStability.lean`](Papers/arxiv_2404_11970/LpSumStability.lean) | `hasUniformMazurIntersectionProperty_lp_iff`, `hasUniformMazurIntersectionProperty_lp_nat_iff`, `hasUniformMazurIntersectionProperty_lp_const_iff`, `hasUniformMazurIntersectionProperty_lp_nat_const_iff`, `lp_nat_euclideanSpace_fin_two_umip_witness` |

## Shared Prerequisites in `PaperLib`

Reusable textbook and literature prerequisites live in:

- [`PaperLib/Analysis/NormedSpace/MazurIntersection/Slices.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/MazurIntersection/Slices.lean)
- [`PaperLib/Analysis/NormedSpace/MazurIntersection/ModulusConvexity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/MazurIntersection/ModulusConvexity.lean)
- [`PaperLib/Analysis/NormedSpace/MazurIntersection/Properties.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/MazurIntersection/Properties.lean)
- [`PaperLib/Analysis/NormedSpace/MazurIntersection/Characterizations.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/MazurIntersection/Characterizations.lean)
- [`PaperLib/Analysis/NormedSpace/LpDirectSum/Dual.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/LpDirectSum/Dual.lean)
- [`PaperLib/Analysis/NormedSpace/LpDirectSum/UniformConvex.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/LpDirectSum/UniformConvex.lean)
