# Description of Fixed Points of an Infinite-Dimensional Operator (`arXiv:2412.06443v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Olimov Umrbek, *Description of fixed points of an infinite dimensional operator* (`arXiv:2412.06443v1`, *Bull. Inst. Math.* 2023, Vol. 6, No. 1).

## Formalization Notes

All notes below refer to the compiled preprint `arXiv:2412.06443v1`
(`OlimovU_BIM.tex`, before `\end{document}`).

### 1. Explicit formulas for off-diagonal fixed-point coordinates (Section 3, Lemma 4)

- **Source location**: Section 3, equations for $x_1, x_2, x_3, x_4$ following Lemma 4
  (`OlimovU_BIM.tex`, lines 734–737).
- **Description**: In the derivation preceding Lemma 4, the paper sets $u = \sqrt{x}$, $v = \sqrt{y}$,
  $v = 1/u$, and $\xi = u + 1/u \ge 2$, obtaining $\xi_{1,2} = (\sqrt{L} \pm \sqrt{L - 4(\theta - 1)})/2$.
  Solving $u + 1/u = \xi$ gives $u_{\pm} = (\xi \pm \sqrt{\xi^2 - 4})/2$, and squaring gives
  $$x_{\pm}(\xi) = u_{\pm}^2 = \left(\frac{\xi \pm \sqrt{\xi^2 - 4}}{2}\right)^2 = \frac{\xi^2 - 2 \pm \xi\sqrt{\xi^2 - 4}}{2}.$$
  The printed expressions in Lemma 4 omit the squaring and write $(2L - 4\theta \pm 2\sqrt{L^2 - 4(\theta - 1)L})$
  inside the inner radical with denominator $2$ rather than $4$ (matching $\xi^2 - 1$ up to scale
  rather than $\xi^2 - 4$ or $x = u^2$). In fact, with the printed formulas, $x_1 + x_2 = \sqrt{L} + \sqrt{L - 4(\theta - 1)}$
  whereas for a fixed point $x_1 x_2 = 1$ the trace must equal $\xi_1^2 - 2$.
- **Counterexample**: At $\theta = 19, L = 98$ (Figure 5, $(19, 98) \in A_{1,4}$), the printed pair
  $(x_1, x_2)$ is not a fixed point of $W$: formalized in
  `Papers.arxiv_2412_06443.erratum1_printed_x1_x2_not_fixed` in [`Classification.lean`](Papers/arxiv_2412_06443/Classification.lean).
- **Formalization**: Using `coordFromXiPlus` and `coordFromXiMinus` ($x_{\pm}(\xi) = ((\xi \pm \sqrt{\xi^2 - 4})/2)^2$),
  Lemma 4 (`lemma4_regionA10`–`lemma4_regionA34`) and Theorem 1 (`theorem1_regionA10`–`theorem1_regionA34`)
  hold exactly.

### 2. Boundary endpoints in the diagonal uniqueness condition (Section 3.2, item 1)

- **Source location**: Section 3.2, item 1) (`OlimovU_BIM.tex`, line 219).
- **Description**: Item 1) states that when $\theta > 17$ and $L \notin (\hat{L}_1, \hat{L}_2)$, the
  diagonal map $f$ has a unique fixed point, whereas item 2) immediately below states that at the
  boundary values $L = \hat{L}_1$ or $L = \hat{L}_2$ (which lie outside the open interval
  $(\hat{L}_1, \hat{L}_2)$) $f$ has two distinct fixed points $x_1 < x_2$.
- **Counterexample**: At $\theta = 19$ and $L = \hat{L}_1(19) = 125 \notin (125, 128)$, $f$ has
  the two distinct positive fixed points $x_1 = 5/4$ and $x_2 = 5$: formalized in
  `Papers.arxiv_2412_06443.erratum2_endpoint_two_diag_fixed_points` in [`Classification.lean`](Papers/arxiv_2412_06443/Classification.lean).
- **Formalization**: Replace the open-interval exclusion $L \notin (\hat{L}_1, \hat{L}_2)$ in item 1)
  with the closed-interval exclusion $L \notin [\hat{L}_1, \hat{L}_2]$, i.e. $L < \hat{L}_1$ or
  $L > \hat{L}_2$ (`diagFixSet_eq_singleton` in [`Diagonal.lean`](Papers/arxiv_2412_06443/Diagonal.lean)).

### 3. Parabola boundary $L = (\theta + 3)^2 / 4$ in the parameter-space partition (Section 3)

- **Source location**: Section 3, definitions of $A_{1,2}$, $A_{2,2}$, and $A_{3,2}$
  (`OlimovU_BIM.tex`, lines 299–312).
- **Description**: In the printed definitions of the seven subsets $A_{i,j}$, the boundary parabola
  $L = (\theta + 3)^2 / 4$ is excluded from every subset when $5 < \theta \le 17$ (since $A_{1,0}$
  requires $\theta \le 5$ or $L < 4(\theta - 1)$, $A_{1,4}$ uses $L < (\theta + 3)^2/4$, and the first
  branch of $A_{1,2}$ uses $L > (\theta + 3)^2/4$ for $0 < \theta \le 17$), at $\theta = 9 + 8\sqrt{2}$
  (where $\hat{L}_1(\theta) = (\theta + 3)^2/4$ is excluded from both $A_{1,2}$ and $A_{2,2}$), and when
  $\theta > 9 + 8\sqrt{2}$ (where $A_{3,4}$ uses $L < (\theta + 3)^2/4$ and $A_{3,2}$ uses
  $(\theta + 3)^2/4 < L < L_2$). Along $L = (\theta + 3)^2 / 4$ with $\theta > 5$, the quadratic
  $\xi^2 - \sqrt{L}\xi + (\theta - 1) = 0$ has roots $\xi_2 = 2$ (which corresponds to $u = 1$, i.e.
  the diagonal point $(1, 1) \in M_0$) and $\xi_1 = (\theta - 1)/2 > 2$, which produces two
  off-diagonal fixed points.
- **Counterexample**: At $\theta = 10$ and $L = (10 + 3)^2 / 4 = 169/4$, $(\theta, L)$ lies in the
  positive parameter quadrant $(0, \infty)^2$ and outside every printed region $A_{i,j}$, while $W$
  has one diagonal fixed point and two off-diagonal fixed points: formalized in
  `Papers.arxiv_2412_06443.erratum3_parabola_boundary_mem_regionA12` in [`Classification.lean`](Papers/arxiv_2412_06443/Classification.lean).
- **Formalization**: Include $L = (\theta + 3)^2 / 4$ in `regionA12` for $5 < \theta \le 17$, in
  `regionA22` at $\theta = 9 + 8\sqrt{2}$ (by allowing $\theta \le 9 + 8\sqrt{2}$ in the $L = \hat{L}_1$
  branch), and in `regionA32` for $\theta > 9 + 8\sqrt{2}$. With this boundary completion,
  `posQuad_subset_union_regions` in [`OffDiagonal.lean`](Papers/arxiv_2412_06443/OffDiagonal.lean) covers all of $(0, \infty)^2$.

## Source & Attribution

- **Title**: Description of fixed points of an infinite dimensional operator
- **Authors**: Olimov Umrbek
- **Copyright**: Copyright © 2024 Olimov Umrbek (retained by the author under the CC BY 4.0 license)
- **Source**: [arXiv:2412.06443](https://arxiv.org/abs/2412.06443) (version `arXiv:2412.06443v1`; *Bull. Inst. Math.* 2023, Vol. 6, No. 1)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2412.06443v1`. All mathematical definitions, statements, and proofs have been translated and verified in Lean 4; no endorsement by or affiliation with the original author is implied.

## Mathematical Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2412_06443.lean`](Papers/arxiv_2412_06443/) (`Papers.arxiv_2412_06443`, declarations in `namespace Papers.arxiv_2412_06443`).
- The formalization covers the entire compiled preprint `OlimovU_BIM.tex` (Sections 1–3, Equations `(1)`–`(11)`, Lemmas 1–4, Cardano root verification, complete diagonal and off-diagonal fixed-point classifications, the seven-region parameter partition `A_{1,0}, A_{1,2}, A_{2,2}, A_{1,4}, A_{3,2}, A_{2,4}, A_{3,4}`, and Theorem 1), proving the cited diagonal classification from Olimov–Rozikov (2023) directly inside [`Diagonal.lean`](Papers/arxiv_2412_06443/Diagonal.lean).
- Canonical carriers: the positive sequence cone `PosL1` is modeled inside Mathlib's Banach space `lp (fun _ : ℕ ↦ ℝ) 1` (`ℓ¹(ℕ, ℝ)`), with odd-indexed and even-indexed sums `PosL1.oddSum` / `PosL1.evenSum` summing to `‖x‖`.

| Module | Source section (`OlimovU_BIM.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Reduction.lean`](Papers/arxiv_2412_06443/Reduction.lean) | Sections 1–2 (Eqs. `(1)`–`(8)`, Lemmas 1–2) | `PosL1`, `PosQuad`, `PosL1.oddSum`, `PosL1.evenSum`, `PosL1.oddSum_add_evenSum`, `infOperator`, `twoDimOperator`, `infOperator_coord_lt`, `evenOddSums_infOperator`, `evenOddSums_iterate_infOperator`, `iterate_infOperator_succ_odd`, `iterate_infOperator_succ_even`, `fixedPointEquiv`, `tendsto_iterate_infOperator_of_tendsto_twoDim` |
| [`Diagonal.lean`](Papers/arxiv_2412_06443/Diagonal.lean) | Sections 3.1–3.2 & diagonal cubic (Lemma 3, Eq. `(9)`, Cardano) | `setMNeg`, `setMZero`, `setMPos`, `twoDimOperator_mapsTo_MNeg`, `twoDimOperator_mapsTo_MZero`, `twoDimOperator_mapsTo_MPos`, `diagMap`, `lHat₁`, `lHat₂`, `diagCubic`, `diagFixSet_eq_singleton`, `diagFixSet_eq_pair`, `diagFixSet_eq_triple_of_mem_Ioo`, `cardanoU₁_is_root`, `cardanoU₂_is_root`, `cardanoU₃_is_root` |
| [`OffDiagonal.lean`](Papers/arxiv_2412_06443/OffDiagonal.lean) | Section 3 off-diagonal case & regions `A_{i,j}` (Eqs. `(10)`–`(11)`) | `psiMap`, `twoDimOperator_fixed_iff_psiMap`, `offDiag_fixed_iff_rec_and_quad`, `xiPlus`, `xiMinus`, `coordFromXiPlus`, `coordFromXiMinus`, `offDiagP₁`–`offDiagP₄`, `offDiagFixSet_eq_empty`, `offDiagFixSet_eq_pair`, `offDiagFixSet_eq_quad`, `thetaCrit`, `regionA10`–`regionA34`, `posQuad_subset_union_regions`, `regions_pairwise_disjoint` |
| [`Classification.lean`](Papers/arxiv_2412_06443/Classification.lean) | Section 3 (Lemma 4, Theorem 1, witnesses & formalization notes) | `lemma4_regionA10`–`lemma4_regionA34`, `theorem1_regionA10`–`theorem1_regionA34`, `geometricPosL1`, `witness_regionA34_seven_fixed_points`, `witness_infOperator_seven_fixed_points`, `erratum1_printed_x1_x2_not_fixed`, `erratum2_endpoint_two_diag_fixed_points`, `erratum3_parabola_boundary_mem_regionA12` |

## Formalization Context

- **Axioms**: Every declaration in `Papers.arxiv_2412_06443` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with **zero** custom axioms and **zero** `sorry`s.
- **Formalization notes**: Three statement/formula discrepancies in `arXiv:2412.06443v1` (the printed formulas for $x_1, x_2, x_3, x_4$ in Lemma 4, the open-interval endpoint $L \notin (\hat{L}_1, \hat{L}_2)$ in Section 3.2 item 1), and the omitted parabola boundary $L = (\theta + 3)^2/4$ in $A_{1,2}, A_{2,2}, A_{3,2}$) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2412_06443
lake exe axioms --module Papers.arxiv_2412_06443
```
