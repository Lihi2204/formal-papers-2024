# Improved Upper Bounds for Heilbronn's Problem for $k$-Gons (`arXiv:2405.12945v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results and proofs of Rishikesh Gajjala and Jayanth Ravi,
*"Improved upper bounds for the Heilbronn's Problem for $k$-gons"* (`arXiv:2405.12945v1`).

## Formalization Notes

The notes below record two minor mathematical discrepancies identified while formalizing Rishikesh
Gajjala and Jayanth Ravi, *"Improved upper bounds for the Heilbronn's Problem for $k$-gons"*
(`arXiv:2405.12945v1`, `text.tex`), together with the corresponding
Lean 4 counterexamples and adjusted formulations verified under standard Lean axioms in
`Papers/arxiv_2405_12945/ErrataCounterexamples.lean`.

### 1. Threshold $n \ge 6$ in Corollary 3.3 (`text.tex:89-92`)

- **Compiled statement (`text.tex:89-92`)**: Corollary 3.3 states
  $$\Delta_4(n) \le \frac{1}{2}\left\lfloor \frac{n - 1}{5} \right\rfloor^{-1} \le \frac{2.5}{n - 5}$$
  without restricting $n \ge 6$, although its proof (`text.tex:93-96`) substitutes $n' = 6$ into
  Observation 3.1 (`text.tex:45-48`), which requires $4 \le n' \le n$.
- **Counterexample for $4 \le n < 6$**: Under the paper's standing assumption $n \ge k = 4$
  (`text.tex:9`), evaluating at $n = 4$ gives $\Delta_4(4) = 1$ (realized by the four vertices of
  $[0, 1]^2$), whereas the right-hand side equals $\frac{2.5}{4 - 5} = -\frac{5}{2} < 1$ (and at
  $n = 5$ the denominator $n - 5$ vanishes). This is verified on the canonical carrier
  `EuclideanGeometry.heilbronnSquare` in:
  - `Papers.arxiv_2405_12945.heilbronnSquare_four_four_eq_one` ($\Delta_4(4) = 1$),
  - `Papers.arxiv_2405_12945.not_heilbronnSquare_four_four_le_five_halves_div`, and
  - `Papers.arxiv_2405_12945.counterexample_heilbronnSquare_four_le_five_halves_div`.
- **Formalization**: Imposing the natural range condition $6 \le n$ inherited from Observation 3.1
  at $n' = 6$ makes the entire inequality chain exact for all $n \ge 6$, as proved in
  `Papers.arxiv_2405_12945.heilbronnRect_four_le_two_point_five_div` and
  `Papers.arxiv_2405_12945.heilbronnSquare_four_le_two_point_five_div`.

### 2. Reversed Denominator Inequality in Corollaries 3.8 and 4.4 (`text.tex:151` and `text.tex:236`)

- **Compiled proof step (`text.tex:151` and `text.tex:236`)**: In the proof of Corollary 3.8
  (`text.tex:151`), with $n' = 2^{\lceil 0.5 i \rceil} + 2 \ge 4$, the text writes
  $$\Delta_4'(n') \le \frac{2}{n' - 2} < \frac{2}{n' - 1},$$
  and in the proof of Corollary 4.4 (`text.tex:236`), with
  $n' = 2^{\lceil 0.5 i \rceil} k - 2^{\lceil 0.5 i \rceil + 1} + 2 \ge 2(k - 2) + 2 \ge 4$ for
  $k \ge 3$, the text writes
  $$\Delta_k'(n') \le \frac{k - 2}{n' - 2} < \frac{k - 2}{n' - 1}.$$
- **Counterexample**: Since $0 < n' - 2 < n' - 1$ for every $n' \ge 3$ and $k - 2 > 0$ for every
  $k \ge 3$, the strict inequality holds in the opposite direction,
  $\frac{k - 2}{n' - 1} < \frac{k - 2}{n' - 2}$. Concrete counterexamples at $n' = 4$, $k = 4$ are
  proved in:
  - `Papers.arxiv_2405_12945.counterexample_two_div_sub_two_lt` and
  - `Papers.arxiv_2405_12945.counterexample_sub_two_div_sub_two_lt`.
- **Formalization**: Combining the exact dyadic bound
  $\Delta_k''(n') \le 2^{-s} = \frac{k - 2}{n' - 2}$ directly with the integer-division reciprocal
  estimate
  $$\left\lfloor \frac{n - 1}{n' - 1} \right\rfloor^{-1} \le \frac{n' - 1}{n - n' + 1}$$
  (`Papers.arxiv_2405_12945.one_div_floor_sub_one_div_le_sub_div_add_one` and
  `Papers.arxiv_2405_12945.repaired_pigeonhole_bound`) gives
  $$\Delta_k''(n) \le \frac{(k - 2)(n' - 1)}{(n' - 2)(n - n' + 1)}
    = \frac{k - 2 + 2^{-s}}{n - n' + 1}
    = \frac{k - 2}{n} + O\!\left(n^{-3/2}\right)$$
  for $n' = 2^s(k - 2) + 2$ with $s = \lceil i / 2 \rceil$, fully preserving the paper's claimed
  $\frac{2}{n} + O(n^{-3/2})$ and $\frac{k - 2}{n} + O(n^{-3/2})$ quantitative and $o(1 / n)$
  asymptotic upper bounds (`Papers.arxiv_2405_12945.heilbronnConvex_four_le_two_div_add_rpow`,
  `Papers.arxiv_2405_12945.exists_isLittleO_heilbronnSquare_four`,
  `Papers.arxiv_2405_12945.heilbronnConvex_kgon_le_sub_two_div_add_rpow`, and
  `Papers.arxiv_2405_12945.exists_isLittleO_heilbronnSquare_kgon`).

## Source & Attribution

- **Title**: *Improved upper bounds for the Heilbronn's Problem for $k$-gons*
- **Author(s)**: Rishikesh Gajjala, Jayanth Ravi
- **Copyright**: Copyright © 2024 Rishikesh Gajjala, Jayanth Ravi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12945 (`arXiv:2405.12945v1`); arXiv cs.DM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional vs. conditional results**: All theorems, propositions, lemmas, observations,
  corollaries, and grid lower-bound constructions of `arXiv:2405.12945v1` are proved
  unconditionally under standard Lean axioms. The two open conjectures formulated in the paper —
  Conjecture 3.9 ($\Delta_4'(9) = 1/4$, `EuclideanGeometry.HeilbronnNinePointConjecture`) and
  Conjecture 4.5 ($\Delta_k'(\alpha(k - 1)) = \frac{1}{2(\alpha - 1)}$ for $2 \le \alpha \le k - 1$,
  `EuclideanGeometry.HeilbronnGridOptimalityConjecture`) — are defined as `Prop` predicates in
  `PaperLib.Geometry.Convex.Heilbronn.Extremal`; the conditional upper bounds discussed after
  each conjecture take those predicates as explicit `(h : ...)` hypotheses.
- **Source discrepancies**: Two minor discrepancies in `arXiv:2405.12945v1` (the missing threshold
  $n \ge 6$ in Corollary 3.3 and a reversed intermediate fraction inequality in the proofs of the
  asymptotic corollaries that does not affect the $O(n^{-3/2})$ conclusion) are documented with
  formal counterexamples and adjusted formulations in `## Formalization Notes` and
  `Papers/arxiv_2405_12945/ErrataCounterexamples.lean`.

## Module Map

### Shared Planar Convex and Heilbronn Foundations (`PaperLib/Geometry/Convex/Heilbronn/`)

- `PaperLib.Geometry.Convex.Heilbronn.Defs`: unit-area rectangles `EuclideanGeometry.unitRectangle`,
  minimum $k$-subset hull area `EuclideanGeometry.minHullArea`, Heilbronn extremal functionals
  `EuclideanGeometry.heilbronnArea`, `EuclideanGeometry.heilbronnSquare` ($\Delta_k(n)$),
  `EuclideanGeometry.heilbronnRect` ($\Delta_k'(n)$), and `EuclideanGeometry.heilbronnConvex`
  ($\Delta_k''(n)$), affine determinant scaling, monotonicity, and regularity of positive-area
  planar convex sets.
- `PaperLib.Geometry.Convex.Heilbronn.Equipartition`: oriented unit normals and half-planes,
  half-space slicing of `Convex.IsPolytope`, continuous angular area bisection through a point, and
  parallel convex-slab equipartition of unit-area planar convex sets.
- `PaperLib.Geometry.Convex.Heilbronn.LatticeHull`: nullity of collinear convex hulls, strong-induction
  proof that any non-collinear finite subset $S \subset \mathbb{Z}^2$ ($|S| \ge 3$) has convex-hull
  area at least $(|S| - 2)/2$, and collinearity obstructions in axis-aligned grids.
- `PaperLib.Geometry.Convex.Heilbronn.Extremal`: general pigeonhole subdivision inequalities for
  $\Delta_k'(n)$ and $\Delta_k''(n)$, axis-aligned grid lower bounds `EuclideanGeometry.heilbronnGrid`,
  and the canonical `Prop` definitions `EuclideanGeometry.HeilbronnNinePointConjecture` and
  `EuclideanGeometry.HeilbronnGridOptimalityConjecture`.

### Paper Modules (`Papers/arxiv_2405_12945/` and `Papers/arxiv_2405_12945.lean`)

- `Papers/arxiv_2405_12945/GridConstructions.lean`: explicit $2 \times 3$ (`sixPointGrid`, Figure 3.1),
  $3 \times 3$ (`ninePointGrid`, Figure 3.2), and $\alpha \times (k - 1)$ (`alphaGrid`) grid
  configurations in $[0, d] \times [0, d^{-1}]$, proving $\Delta_4'(6) \ge 1/2$,
  $\Delta_4'(9) \ge 1/4$, $\Delta_k(\alpha(k - 1)) \ge \frac{1}{2(\alpha - 1)}$ for
  $2 \le \alpha \le k - 1$, and collinearity vanishing for $\alpha \ge k$.
- `Papers/arxiv_2405_12945/QuadrilateralBounds.lean`: quadrilateral pigeonhole subdivision and
  baseline $3/(n - 3)$ bound, central-symmetry proof of $\Delta_4(6) = \Delta_4'(6) = \Delta_4''(6) = 1/2$,
  Corollary 3.3 ($\Delta_4(n) \le \frac{1}{2}\lfloor \frac{n - 1}{5} \rfloor^{-1} \le \frac{5/2}{n - 5}$
  for $n \ge 6$), equal-area polygon bisection through a point, point-halving and iterated dyadic
  halving, $\Delta_4(n) \le \Delta_4'(n) \le \Delta_4''(n) \le 2^{-(s - 1)} = \frac{2}{n - 2}$ for
  $n = 2^s + 2$ ($s > 0$), quantitative $\frac{2}{n} + O(n^{-3/2})$ and unconditional
  $\frac{2}{n} + o(1/n)$ bounds (Theorem 2.1), and the conditional bound $\Delta_4(n) \le \frac{2}{n - 8}$
  under `EuclideanGeometry.HeilbronnNinePointConjecture`.
- `Papers/arxiv_2405_12945/KGonBounds.lean`: $k$-gon pigeonhole subdivision, iterated dyadic halving
  along $n = 2^s k - 2^{s + 1} + 2$, exact dyadic bounds
  $\Delta_k(n) \le \Delta_k'(n) \le \Delta_k''(n) \le 2^{-s} = \frac{k - 2}{n - 2}$, quantitative
  $\frac{k - 2}{n} + O(n^{-3/2})$ and unconditional $\frac{k - 2}{n} + o(1/n)$ upper bounds for all
  $k \ge 3$ (Theorem 2.2, generalizing $k \ge 4$), unconditional $\alpha = 2$ optimality
  $\Delta_k(2(k - 1)) = \Delta_k'(2(k - 1)) = \Delta_k''(2(k - 1)) = 1/2$, and conditional
  $\frac{k}{2(n - (k - 1)^2 + 1)}$ bounds under `EuclideanGeometry.HeilbronnGridOptimalityConjecture`.
- `Papers/arxiv_2405_12945/ErrataCounterexamples.lean`: formal counterexamples and repaired
  inequalities corresponding to `## Formalization Notes`.
- `Papers/arxiv_2405_12945.lean`: umbrella entry point re-exporting all four paper modules.

## Source-to-Lean Correspondence Summary

| Source item (`text.tex`) | Primary Lean declaration(s) (`namespace Papers.arxiv_2405_12945`) |
|:--- |:--- |
| Theorem 2.1 & Corollary 3.8 | `exists_isLittleO_heilbronnSquare_four`, `heilbronnSquare_four_le_two_div_add_rpow`, `limsup_mul_heilbronnSquare_four_le` |
| Theorem 2.2 & Corollary 4.4 | `exists_isLittleO_heilbronnSquare_kgon`, `heilbronnSquare_kgon_le_sub_two_div_add_rpow`, `limsup_mul_heilbronnSquare_kgon_le` |
| Observation 3.1 | `heilbronnRect_four_le_inv_floor_mul`, `heilbronnSquare_four_trivial_le` |
| Observation 3.2 & Figure 3.1 | `heilbronnRect_four_six_eq_one_half`, `heilbronnRect_four_six_le_one_half`, `one_half_le_heilbronnRect_four_six` |
| Corollary 3.3 | `heilbronnSquare_four_le_two_point_five_div`, `heilbronnRect_four_le_two_point_five_div`, `counterexample_heilbronnSquare_four_le_five_halves_div` |
| Observation 3.4 | `exists_polytope_bisect_through_point`, `exists_convex_bisect_through_point` |
| Lemma 3.5 | `exists_polytope_halving_points`, `exists_convex_halving_points` |
| Theorem 3.6 & Observation 3.7 | `heilbronnSquare_le_heilbronnRect_four_dyadic_le`, `heilbronnConvex_four_dyadic_le`, `exists_polytope_dyadic_halving_four` |
| Figure 3.2 & Conjecture 3.9 | `one_fourth_le_heilbronnRect_four_nine`, `EuclideanGeometry.HeilbronnNinePointConjecture`, `heilbronnSquare_four_le_of_ninePointConjecture` |
| Proposition 4.1 | `heilbronnRect_le_inv_floor_mul_of_le`, `heilbronnConvex_le_inv_floor_mul_of_le` |
| Theorem 4.2 & Observation 4.3 | `heilbronnSquare_le_heilbronnRect_kgon_dyadic_le`, `heilbronnConvex_kgon_dyadic_le`, `exists_polytope_dyadic_halving_kgon` |
| Conjecture 4.5 & $\alpha = 2$ case | `EuclideanGeometry.HeilbronnGridOptimalityConjecture`, `one_div_two_mul_sub_one_le_heilbronnRect`, `heilbronnRect_two_mul_sub_one_eq_one_half`, `heilbronnSquare_le_half_k_div_of_gridOptimalityConjecture`, `alphaGrid_minHullArea_eq_zero_of_le` |
