# Quantitative Control on the Carleson $\varepsilon$-Function Determines Regularity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Emily Casey, *"Quantitative control on the Carleson $\varepsilon$-function determines regularity"* (`arXiv:2410.18422v2`).

## Formalization Notes

The notes below record statement discrepancies found while formalizing Emily Casey, *"Quantitative control on the Carleson $\varepsilon$-function determines regularity"*, `arXiv:2410.18422v2` (`main.tex`).

### 1. Subscript in the Right-Branch Inequality of the Triangle Lemma

- **Source location**: `main.tex`, Section 3, Lemma 6, equation `\eqref{eq:dyadic points close one step}`, line 1258 (`arXiv:2410.18422v2`).
- **Note**: In the third displayed inequality for $2^{m-1} < n < 2^m$ (with $d = n - 2^{m-1}$), the statement prints
  $$|x_m^n(L_{k-1}^{\frac{j-1}{2}}) - x_{m-1}^d(L_{k+1}^j)| < C_1 s_0^{\alpha/2 + 1} \left(\frac{3}{4}\right)^{k + (k-1)\frac{\alpha}{2}} + C_0^2 s_0^{\alpha + 1} \left(\frac{3}{4}\right)^{(k-1)(\alpha + 1)},$$
  using the next-generation segment $L_{k+1}^j$ instead of the right leg $L_k^j$ of the triangle $T_k^j$. Both the preceding setup line of the same lemma (line 1249, naming $\{x_{m-1}^n(L_k^j)\}_{n=1}^{2^{m-1}-1}$) and the proof (lines 1383–1411, proving the bound for $x_{m-1}^d(L_k^j)$) use $L_k^j$.
- **Why the literal statement fails**: At generation $k = 1$, $j = 1$, $m = 2$, $n = 3$, $d = 1$, the point $x_2^3(L_0^0)$ lies at distance $\frac{3}{4} s_0$ from $x_0 = z_0^0$, whereas $L_2^1 = \overline{z_2^1 z_2^2}$ has both endpoints within roughly $\frac{1}{2} s_0$ of $x_0$, placing its midpoint $x_1^1(L_2^1)$ at distance $\approx \frac{3}{8} s_0$ from $x_0$. Consequently $|x_2^3(L_0^0) - x_1^1(L_2^1)| \gtrsim \frac{1}{4} s_0$, exceeding the $O(s_0^{\alpha/2+1})$ right-hand side for small $s_0$.
- **Compiling Lean counterexample**: `Papers.arxiv_2410_18422.triangle_lemma_literal_subscript_counterexample` in [`MainLemma1.lean`](Papers/arxiv_2410_18422/MainLemma1.lean) verifies on the open unit disk $\Omega = B(0, 1) \subseteq \mathbb{R}^2$ (which satisfies every standing hypothesis of the paper with $\alpha = 1/2$, $C_0 = 2$, $r_0 = 1$, $x_0 = (1, 0)$, and $s_0 = 10^{-6}$) that for every boundary point $y \in \partial B(x_0, s_0) \cap \partial\Omega$ and every iterated triangle family $z$, the literal inequality with $L_{k+1}^j = L_2^1$ fails strictly.
- **Amended formalization**: `Papers.arxiv_2410_18422.triangle_lemma` in [`MainLemma1.lean`](Papers/arxiv_2410_18422/MainLemma1.lean) states and proves the lemma with the intended right leg $L_k^j$, matching the proof in lines 1383–1411 and the subsequent iteration in Lemma 7 and Theorem 2.

## Source & Attribution

- **Title**: *Quantitative control on the Carleson $\varepsilon$-function determines regularity*
- **Author(s)**: Emily Casey
- **Copyright**: Copyright © 2024 Emily Casey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18422 (`arXiv:2410.18422v2`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, propositions, lemmas, corollaries, and theorems in `arXiv:2410.18422v2` completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem`s. In particular, the cited 1-dimensional David–Kenig–Toro regularity proposition (Proposition 1 / [DKT01, Proposition 9.1] in $\mathbb{R}^2$) is proved directly in Lean under standard Lean axioms.

All declarations live inside `namespace Papers.arxiv_2410_18422` on canonical geometric carriers (`EuclideanSpace ℝ (Fin 2)` via `Plane`, `TauCeti.IsJordanDomain`, 1-dimensional Hausdorff measure `μH[1]`, `AffineSubspace ℝ Plane`, `TauCeti.IsSliceChart`, `Manifold.IsEmbeddedSubmanifold`, and `HolderOnWith`). One minor subscript typo in the printed statement of the Triangle Lemma (`L_{k+1}^j` in place of `L_k^j`) is documented in `## Formalization Notes` alongside a compiling unit-disk counterexample and the amended theorem.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Definitions | [`Defs.lean`](Papers/arxiv_2410_18422/Defs.lean) | `IsPlanarJordanDomain`, `exteriorDomain`, `carlesonEpsilon`, `IsTangentPoint`, `CarlesonEpsilonSqConjecture`, `jonesBeta`, `bilateralBeta`, `IsReifenbergFlat`, `IsVanishingReifenbergFlat`, `IsC1HolderSubmanifoldOne` |
| Section 1: Proposition 1 | [`ReifenbergRegularity.lean`](Papers/arxiv_2410_18422/ReifenbergRegularity.lean) | `isC1HolderSubmanifoldOne_of_local_graph`, `isC1HolderSubmanifoldOne_of_vanishingReifenbergFlat_jonesBeta` |
| Section 2: Preliminaries | [`TrappedBoundary.lean`](Papers/arxiv_2410_18422/TrappedBoundary.lean) | `lineThrough`, `lineAngle`, `shortestCircleArc`, `shortestCircleArcToLine`, `trapped_boundary`, `exists_opposite_boundary_point`, `line_choice`, `IsGoodApproxLine` |
| Section 3 (Part 1): Half-Scales Lemma, Remarks 1–4, Iterative Triangles | [`HalfScales.lean`](Papers/arxiv_2410_18422/HalfScales.lean) | `dyadicSegmentPt`, `half_scales_at`, `half_scales`, `half_scales_infDist_le`, `half_scales_radius_bounds`, `exists_iterated_triangles_at`, `exists_iterated_triangles` |
| Section 3 (Part 2): Triangle Lemma, Counting Lemma, Iterated Triangle Lemma, Dyadic Scales Theorem, Main Lemma 1 | [`MainLemma1.lean`](Papers/arxiv_2410_18422/MainLemma1.lean) | `triangle_lemma`, `triangle_lemma_literal_subscript_counterexample`, `lineAddress`, `lineAddress_succ`, `lineAddress_pred_eq_half`, `iterated_triangle_lemma`, `dyadic_scales`, `main_lemma_1_of_goodApproxLine`, `main_lemma_1` |
| Section 4 & Main Theorem | [`MainLemma2.lean`](Papers/arxiv_2410_18422/MainLemma2.lean) | `frontier_infDist_goodApproxLine_le`, `main_lemma_2`, `isVanishingReifenbergFlat_of_carlesonEpsilon_decay`, `main_theorem_explicit`, `main_theorem`, `unitBall_main_theorem_nonvacuity` |
| Intended-Domain Unit-Disk Witness | [`UnitDiskWitness.lean`](Papers/arxiv_2410_18422/UnitDiskWitness.lean) | `carlesonEpsilon_ball_zero_one`, `carlesonEpsilon_ball_zero_one_le`, `unitBall_carlesonEpsilon_decay` |
| Umbrella Export | [`../arxiv-2410.18422.lean`](Papers/arxiv_2410_18422/) | Re-exports all modules above |
