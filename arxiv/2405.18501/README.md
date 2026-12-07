# Formalization of *Small Volume Bodies of Constant Width* (`arxiv-2405.18501`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Andrii Arman, Andriy Bondarenko, Fedor Nazarov, Andriy Prymak, and Danylo Radchenko,
> *Small volume bodies of constant width*, `arXiv:2405.18501v2`
> (`main.tex`).

## Formalization Notes

Paper: Andrii Arman, Andriy Bondarenko, Fedor Nazarov, Andriy Prymak, and Danylo Radchenko,
*Small volume bodies of constant width* (`arXiv:2405.18501v2`).

### 1. Unguarded Planar Corner-Triangle Equivalence (`main.tex:278`)

1. **Exact source location**:
   `main.tex`, Section 3, line 278:
   > "Now, let $\alpha, \beta > 0$ be some real numbers such that the triangle
   > $T_{\alpha,\beta} := \{a, b \ge 0 : \frac{a}{\alpha} + \frac{b}{\beta} \le 1\}$ contains the
   > set $A$ (see Figure 2). Note that the condition $A \subseteq T_{\alpha,\beta}$ is equivalent to
   > the statement that the distance from the line $\frac{a}{\alpha} + \frac{b}{\beta} = 1$ to
   > $(0, -\sqrt{2})$ is at least $2$, i.e.,
   > $\alpha(\beta + \sqrt{2}) \ge 2\sqrt{\alpha^2 + \beta^2}$."

2. **Mathematical explanation of the counterexample**:
   Here $A = \{(a, b) \in \mathbb{R}_+^2 : a^2 + (b + \sqrt{2})^2 \le 4\}$ is the portion of the
   disk of radius $2$ centered at $C = (0, -\sqrt{2})$ lying in the first quadrant $a, b \ge 0$.
   The orthogonal projection (closest point) of $C = (0, -\sqrt{2})$ onto the full disk boundary arc
   in the direction normal to $\frac{a}{\alpha} + \frac{b}{\beta} = 1$ is
   $$P = \left(\frac{2\beta}{\sqrt{\alpha^2 + \beta^2}},\;
     \frac{2\alpha}{\sqrt{\alpha^2 + \beta^2}} - \sqrt{2}\right).$$
   When $\beta \le \alpha$, we have $\frac{2\alpha}{\sqrt{\alpha^2 + \beta^2}} \ge \sqrt{2}$, so
   $P \in A$ lies in the first quadrant and $A \subseteq T_{\alpha,\beta}$ is indeed equivalent to
   $\alpha(\beta + \sqrt{2}) \ge 2\sqrt{\alpha^2 + \beta^2}$. However, when $\alpha < \beta$ is
   sufficiently large relative to $\alpha$, the point $P$ lies strictly below the $a$-axis ($b < 0$,
   outside $A$), so the disk intersects the line $\frac{a}{\alpha} + \frac{b}{\beta} = 1$ only in
   the fourth quadrant while $A$ itself stays strictly inside $T_{\alpha,\beta}$.

   Concretely, take $(\alpha, \beta) = (\sqrt{2}, 2)$:
   - Every $(a, b) \in A$ satisfies $a + b \le \sqrt{2}$, hence
     $\frac{a}{\sqrt{2}} + \frac{b}{2} \le \frac{a + b}{\sqrt{2}} \le 1$, so
     $A \subseteq T_{\sqrt{2}, 2}$.
   - Yet $\alpha(\beta + \sqrt{2}) = \sqrt{2}(2 + \sqrt{2}) = 2 + 2\sqrt{2}$ satisfies
     $(2 + 2\sqrt{2})^2 = 12 + 8\sqrt{2} < 24 = \left(2\sqrt{(\sqrt{2})^2 + 2^2}\right)^2$, so
     $\alpha(\beta + \sqrt{2}) < 2\sqrt{\alpha^2 + \beta^2}$.

3. **Compiling Lean counterexample satisfying all original hypotheses (`0 < α`, `0 < β`)**:
   `Real.subQuadSet_subset_cornerTriangle_sqrt_two_two_and_lt` (in `namespace Papers.arxiv_2405_18501`) in
   `Papers/arxiv_2405_18501/VolumeEstimate.lean`:
   ```lean
   theorem subQuadSet_subset_cornerTriangle_sqrt_two_two_and_lt :
       0 < (√2 : ℝ) ∧ 0 < (2 : ℝ) ∧ subQuadSet ⊆ cornerTriangle √2 2 ∧
         √2 * (2 + √2) < 2 * √((√2) ^ 2 + 2 ^ 2)
   ```

4. **Sharp amended theorem and valid general cases**:
   All proved in `Papers/arxiv_2405_18501/VolumeEstimate.lean` (in `namespace Papers.arxiv_2405_18501`):
   - **Unconditional reverse implication** (`0 < α`, `0 < β`, no extra hypothesis):
     `Real.subQuadSet_subset_cornerTriangle_of_ineq` proves
     `2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2) → subQuadSet ⊆ cornerTriangle α β`.
   - **Sharp repaired equivalence under `β ≤ α`**:
     `Real.subQuadSet_subset_cornerTriangle_iff_of_le` proves that for `0 < α`, `0 < β`, and
     `β ≤ α`, `subQuadSet ⊆ cornerTriangle α β ↔ 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)`.
   - **Exact unrestricted characterization for all `0 < α`, `0 < β`**:
     `Real.subQuadSet_subset_cornerTriangle_iff` proves
     `subQuadSet ⊆ cornerTriangle α β ↔ (β ≤ α ∧ 2 * √(α ^ 2 + β ^ 2) ≤ α * (β + √2)) ∨ (α ≤ β ∧ √2 ≤ α)`.
   - **Invariance of the optimal radius `s`**:
     Because the `α ≤ β ∧ √2 ≤ α` branch forces `√(α ^ 2 + β ^ 2) ≥ 2 > 9 / 5 > Real.optRadius`,
     `Real.isLeast_cornerTriangle_optRadius` proves that the minimum of `√(α ^ 2 + β ^ 2)` over all
     `α, β > 0` with `A ⊆ T_{α, β}` coincides with `Real.optRadius`, leaving Eq. (5), Eq. (6),
     Theorem 1, and Corollary 4 completely unaffected.

---

### 2. Editorial Note (Proof Display Typo in Eq. (7))

- `main.tex`, Appendix, line 364 (Eq. (7) inside the proof of Claim 6): the displayed constraint
  writes $\sqrt{\alpha^2 + \beta^2} = 4x^2$ in place of $\alpha^2 + \beta^2 = 4x^2$ (which was
  stated accurately two lines earlier on line 362 and used throughout line 367:
  $f(\beta) = \sqrt{4x^2 - \beta^2}(\beta + \sqrt{2})$). The statement of Claim 6 itself is
  mathematically exact and is proved without modification in
  `Papers/arxiv_2405_18501/PolynomialAnalysis.lean` (`Real.existsUnique_root_constWidthOptPoly_Ioo`
  and `Real.isLeast_pos_root_constWidthOptPoly`).

## Source & Attribution

- **Title**: *Small volume bodies of constant width*
- **Author(s)**: Andrii Arman, Andriy Bondarenko, Fedor Nazarov, Andriy Prymak, Danylo Radchenko
- **Source**: [https://arxiv.org/abs/2405.18501](https://arxiv.org/abs/2405.18501) (latest arXiv record: [`arXiv:2405.18501v2`](https://arxiv.org/abs/2405.18501v2), 2025-01-17); DOI: [10.1093/imrn/rnaf020](https://doi.org/10.1093/imrn/rnaf020); Journal reference: International Mathematics Research Notices, 2025 (2025), no. 4, 1-7
- **Copyright**: Copyright © 2024–2025 Andrii Arman, Andriy Bondarenko, Fedor Nazarov, Andriy Prymak, Danylo Radchenko (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2405_18501.lean` and `Papers/arxiv_2405_18501/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders. All paper-specific declarations live in `namespace Papers.arxiv_2405_18501`.

## Mathematical Overview

A convex body $K \subset \mathbb{R}^n$ has constant width $w$ if its orthogonal projection onto
every line has diameter $w$. Denoting by $r_n$ the smallest effective radius of a convex body of
constant width $2$ in $\mathbb{R}^n$ (where $\mathrm{Vol}(K) = \mathrm{Vol}(r\,\mathbb{B}^n)$),
Oded Schramm (1988) asked whether there exists $\varepsilon > 0$ such that $r_n \le 1 - \varepsilon$
for all $n \ge 2$.

Arman, Bondarenko, Nazarov, Prymak, and Radchenko answer Schramm's question affirmatively by
constructing an explicit body $M \subset \mathbb{R}^n$ of constant width $2$ whose volume satisfies
$\mathrm{Vol}(M) < 0.9^n \mathrm{Vol}(\mathbb{B}^n)$ for all sufficiently large $n$.

All carriers and geometric functionals in this formalization are modeled directly on canonical
`Mathlib`, `TauCeti`, and `PaperLib` types (`EuclideanSpace ℝ (Fin n)`, `ConvexBody`,
`ConvexBody.HasConstantWidth`, `ConvexBody.volumeRadius`, `Submodule.starProjection`,
`MeasureTheory.volume.real`, and `Polynomial ℝ`).

## Module Architecture

- [`Papers/arxiv_2405_18501.lean`](Papers/arxiv_2405_18501/) — Top-level umbrella module.
- [`Papers/arxiv_2405_18501/Construction.lean`](Papers/arxiv_2405_18501/Construction.lean) — Equivalence between
  `ConvexBody.HasConstantWidth` and constant orthogonal line-projection diameter
  (`ConvexBody.hasConstantWidth_iff_forall_diam_starProjection`), orthogonal decomposition
  $v = v_+ - v_-$ (`EuclideanSpace.posPart`, `EuclideanSpace.negPart`), construction of
  $S, L, M, \widetilde{M}, A, A'$ (Eq. (1)), proofs of Claim 2 and Claim 3
  ($M = \widetilde{M}$ and constant width $2$), extreme-orthant
  intersections, and distinctness of $M$ from Euclidean closed balls for $n \ge 2$.
- [`Papers/arxiv_2405_18501/EffectiveRadius.lean`](Papers/arxiv_2405_18501/EffectiveRadius.lean) — Effective-radius
  characterizations of `ConvexBody.volumeRadius`, constant-width diameter and full-dimensionality,
  isodiametric upper bound and closed-ball equality characterization (`main.tex:153`), Blaschke
  attainment for $r_n$ (`ConvexBody.minConstantWidthVolumeRadius`), strict sub-ball inequality
  $r_n < 1$ for $n \ge 2$, and sharpness $r_1 = 1$.
- [`Papers/arxiv_2405_18501/IntegralIdentity.lean`](Papers/arxiv_2405_18501/IntegralIdentity.lean) — Planar corner triangle
  $T_{\alpha,\beta}$ (`Real.cornerTriangle`), scaling identity, and Appendix Claim 5
  ($k(n-k)\iint_{T_{1,1}} a^{k-1} b^{n-k-1}\,da\,db = \binom{n}{k}^{-1}$).
- [`Papers/arxiv_2405_18501/PolynomialAnalysis.lean`](Papers/arxiv_2405_18501/PolynomialAnalysis.lean) — Optimal scaling
  constant $s$ (`Real.optRadius`), rational upper bound $s < 1.8$ via $(\alpha, \beta) = (1.5, 0.7\sqrt{2})$,
  and Appendix Claim 6 ($s/2$ is the least positive root and unique root on
  $(0, 1)$ of $8x^6 - 76x^4 + 54x^2 + 1 = 0$).
- [`Papers/arxiv_2405_18501/VolumeEstimate.lean`](Papers/arxiv_2405_18501/VolumeEstimate.lean) — Planar corner-triangle
  containment $A \subseteq T_{\alpha,\beta}$ (including the `(√2, 2)` counterexample and repaired
  characterizations for `main.tex:278`), coordinate sign-orthant decomposition, polar spherical-shell
  integration (Eq. (3)), corner-triangle sum bound (Eq. (4)), product-of-balls bound,
  and exponential volume estimate (Eq. (2)).
- [`Papers/arxiv_2405_18501/MainTheorem.lean`](Papers/arxiv_2405_18501/MainTheorem.lean) — Effective-radius bounds
  Eq. (5) and Eq. (6), asymptotic bound $r_n < 0.9$, Theorem 1,
  Corollary 4 ($\exists \varepsilon > 0,\ \forall n \ge 2,\ r_n \le 1 - \varepsilon$),
  boundary sharpness at $n = 1$, and explicit quantitative threshold $n \ge 10000$ with concrete
  intended-domain witness `ConvexBody.constWidthBody_ten_thousand_spec`.
- `## Formalization Notes` — Formalization notes documentation (`main.tex:278`, Eq. (7)).

## Source Correspondence Summary

| Source item (`main.tex`) | Primary Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Line-projection constant width (`:151`) | `ConvexBody.hasConstantWidth_iff_forall_diam_starProjection` | `Construction` |
| Isodiametric bound & ball equality (`:153`) | `ConvexBody.volumeRadius_le_one_of_hasConstantWidth_two`, `ConvexBody.volumeRadius_eq_one_iff_exists_eq_closedBall_of_hasConstantWidth_two` | `EffectiveRadius` |
| Effective radius & $r_n$ (`:155`) | `ConvexBody.volumeRadius_eq_iff_volume_real_eq_smul_closedBall`, `ConvexBody.minConstantWidthVolumeRadius`, `ConvexBody.isLeast_minConstantWidthVolumeRadius` | `EffectiveRadius` |
| Asymptotic $r_n < 0.9$ (`:156`) | `ConvexBody.eventually_minConstantWidthVolumeRadius_lt_nine_tenths` | `MainTheorem` |
| Theorem 1 (`:158–160`) | `ConvexBody.eventually_volume_real_constWidthBody_lt`, `ConvexBody.exists_nat_forall_ge_constWidthBody_volume_lt`, `ConvexBody.exists_nat_forall_ge_exists_hasConstantWidth_two_volume_lt` | `MainTheorem` |
| Construction Eq. (1) (`:164–172`) | `EuclideanSpace.posUnitSphere`, `EuclideanSpace.constWidthGen`, `EuclideanSpace.constWidthSet`, `ConvexBody.constWidthBody` | `Construction` |
| Decomposition $v = v_+ - v_-$ (`:189`) | `EuclideanSpace.posPart`, `EuclideanSpace.negPart`, `EuclideanSpace.eq_posPart_and_negPart_iff` | `Construction` |
| Claim 2 (`:192`) | `EuclideanSpace.mem_subQuadSet_of_mem_constWidthSet` | `Construction` |
| Claim 3 (`:215`) | `EuclideanSpace.constWidthSet_eq_altConstWidthSet`, `ConvexBody.hasConstantWidth_constWidthBody` | `Construction` |
| Exponential estimate Eq. (2) (`:261–263`) | `EuclideanSpace.exists_sigma_lt_nine_tenths_volume_real_constWidthSet_le` | `VolumeEstimate` |
| Orthant shell bound Eq. (3) (`:266–276`) | `EuclideanSpace.volume_real_constWidthSet_le_sum_orthant` | `VolumeEstimate` |
| Inclusion $A \subseteq T_{\alpha,\beta}$ (`:278`) | `Real.subQuadSet_subset_cornerTriangle_of_ineq`, `Real.subQuadSet_subset_cornerTriangle_iff_of_le`, `Real.subQuadSet_subset_cornerTriangle_iff` | `VolumeEstimate` |
| Sum-of-balls bound Eq. (4) (`:312–314`) | `EuclideanSpace.volume_real_constWidthSet_le_sum_ball_prod` | `VolumeEstimate` |
| Product-ball inequality & Eq. (5) (`:315–318`) | `EuclideanSpace.mul_volume_real_closedBall_le`, `ConvexBody.minConstantWidthVolumeRadius_le_of_subset_cornerTriangle` | `VolumeEstimate`, `MainTheorem` |
| Optimal bound Eq. (6) & $s < 1.8$ (`:320–328`) | `ConvexBody.minConstantWidthVolumeRadius_le_optRadius`, `Real.optRadius_lt_nine_fifths` | `MainTheorem`, `PolynomialAnalysis` |
| Corollary 4 (`:335–340`) | `ConvexBody.exists_pos_forall_two_le_minConstantWidthVolumeRadius_le`, `ConvexBody.exists_pos_forall_two_le_volumeRadius_constWidthBody_le` | `MainTheorem` |
| Claim 5 (`:346–357`) | `Real.mul_integral_cornerTriangle_one_one` | `IntegralIdentity` |
| Claim 6 (`:359–389`) | `Real.existsUnique_root_constWidthOptPoly_Ioo`, `Real.isLeast_pos_root_constWidthOptPoly` | `PolynomialAnalysis` |
