# Fibonacci and Lucas Sequences in Aperiodic Monotile Supertiles (`arXiv:2404.19621`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shiying Dong, *Fibonacci and Lucas Sequences in Aperiodic Monotile Supertiles* (`arXiv:2404.19621`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record a statement discrepancy identified while formalizing Shiying Dong, *Fibonacci and Lucas Sequences in Aperiodic Monotile Supertiles* (`arXiv:2404.19621`, compiled source `rotatinghat.tex`).

### 1. Incremental Rotation Angle for General $\mathrm{Tile}(a, b)$ (`rotatinghat.tex`, lines 318–325)

#### Statement in Source

In Section *General Aperiodic Monotiles* (`rotatinghat.tex`, lines 318–325), Proposition 4 states that for any aperiodic $\mathrm{Tile}(a, b)$ ($a > 0$, $b > 0$, $a \ne b$), with $s = (\sqrt{3}\,b - a)/2$, $t = (\sqrt{3}\,a + b)/2$, and $\beta = \arctan(s/t)$, the $n$-th generation supertile rotates clockwise from the $(n - 1)$-st by an angle of
$$\arctan\!\left(\frac{s}{G_n\, t}\right) = \arctan\!\left(\frac{\tan\beta}{G_n}\right), \qquad G_n = \frac{8 L_{4n-2} + 21}{15}.$$

#### Note

From $V_n = (F_{2n} s, L_{2n} t)$, the cumulative clockwise angle from $V_0 = (0, 2t)$ is $\theta_n = \arctan\!\left(\frac{F_{2n} s}{L_{2n} t}\right)$. Using $F_{2n} L_{2n-2} - F_{2n-2} L_{2n} = 2$, $L_{2n} L_{2n-2} = L_{4n-2} + 3$, and $5 F_{2n} F_{2n-2} = L_{4n-2} - 3$, the exact tangent of $\theta_n - \theta_{n-1}$ is
$$\tan(\theta_n - \theta_{n-1}) = \frac{2 s t}{L_{2n} L_{2n-2} t^2 + F_{2n} F_{2n-2} s^2} = \frac{10 s t}{(5 t^2 + s^2) L_{4n-2} + 3(5 t^2 - s^2)}.$$
Comparing this with $s / (G_n t) = 15 s / ((8 L_{4n-2} + 21) t)$ gives
$$3\bigl(10 s t \cdot G_n t - s \cdot ((5 t^2 + s^2) L_{4n-2} + 3(5 t^2 - s^2))\bigr) = s (L_{4n-2} - 3)(t^2 - 3 s^2).$$
Because $L_{4n-2} > 3$ for all $n \ge 2$, the source formula holds if and only if $n = 1$ (where $L_2 = 3$ and $G_1 = 3$), $s = 0$ ($a = \sqrt{3}\,b$, where $\beta = 0$ and all $V_n$ are parallel), or $t^2 = 3 s^2$ ($b = \sqrt{3}\,a$, the hat edge ratio where $s/t = 1/\sqrt{3}$ and the denominator simplifies to $2(8 L_{4n-2} + 21) t^2 / 3$). For every $n \ge 2$ and every aperiodic pair $(a, b)$ with $b \ne \sqrt{3}\,a$ and $a \ne \sqrt{3}\,b$, the two expressions differ.

#### Counterexample and Repair in Formalization

- **Counterexample (`Papers/arxiv_2404_19621/Errata.lean`)**: For $(a, b) = (1, 2)$ (which satisfies $a > 0$, $b > 0$, $a \ne b$), $s = \sqrt{3} - \frac{1}{2}$, $t = \frac{\sqrt{3}}{2} + 1$, $L_6 = 18$, and $G_2 = 11$, at generation $n = 2$ we have
  $$\tan(\theta_2 - \theta_1) = \frac{10 s t}{18(5 t^2 + s^2) + 3(5 t^2 - s^2)} = \frac{4 + 3\sqrt{3}}{93 + 36\sqrt{3}} = \frac{16 + 45\sqrt{3}}{1587} \ne \frac{2\sqrt{3} - 1}{11(\sqrt{3} + 2)} = \frac{s}{G_2 t},$$
  proved in `step_angle_one_two_at_two_eq` and `counterexample_step_angle_one_two_at_two` (with the general failure for all $n \ge 2$ and $b \ne \sqrt{3}\,a$, $a \ne \sqrt{3}\,b$ proved in `general_step_angle_formula_false_of_ne_hat_ratio`).
- **Amended Statement (`Papers/arxiv_2404_19621/GeneralTile.lean`)**: `superAngle_sub_prev`, `superAngle_sub_prev_tan_beta`, and `general_tile_proposition` formalize the exact step angle $\arctan\!\left(\frac{10 s t}{(5 t^2 + s^2) L_{4n-2} + 3(5 t^2 - s^2)}\right)$ together with the exact equivalence `superAngle_sub_prev_eq_paper_iff`.

## Source & Attribution

- **Title**: *Fibonacci and Lucas Sequences in Aperiodic Monotile Supertiles*
- **Author(s)**: Shiying Dong
- **Copyright**: Copyright © 2024 Shiying Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.19621 (`arXiv:2404.19621v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Complete coverage under standard Lean axioms**: Every mathematical definition, base-vector calculation, complex-plane decomposition, recurrence lemma, closed-form Fibonacci/Lucas identity, integer sequence property, total-rotation limit, and fractal scaling limit in `rotatinghat.tex` is formalized in `namespace Papers.arxiv_2404_19621` using only standard Lean axioms.
- **Discrepancy repaired with counterexample**: In Section *General Aperiodic Monotiles*, Proposition 4 states that the $n$-th generation supertile of an arbitrary aperiodic $\mathrm{Tile}(a, b)$ rotates clockwise from the $(n - 1)$-st by $\arctan(s / (G_n t)) = \arctan(\tan\beta / G_n)$. That formula holds at $n = 1$, for the hat edge ratio $b = \sqrt{3}\,a$, and in the parallel case $s = 0$ ($a = \sqrt{3}\,b$), but fails for $n \ge 2$ whenever $s \ne 0$ and $b \ne \sqrt{3}\,a$. `GeneralTile.lean` formalizes the exact formula
  $$\theta_n - \theta_{n-1} = \arctan\!\left(\frac{10 s t}{(5 t^2 + s^2) L_{4n-2} + 3(5 t^2 - s^2)}\right)$$
  together with the necessary and sufficient equality criterion, and `Errata.lean` provides a concrete counterexample at $(a, b) = (1, 2)$, $n = 2$ (see `## Formalization Notes`).

## Module Guide

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2404_19621.lean`](Papers/arxiv_2404_19621/) | Umbrella module re-exporting all project declarations. |
| [`Papers/arxiv_2404_19621/Defs.lean`](Papers/arxiv_2404_19621/Defs.lean) | Parameters `tileS`, `tileT`, `tileBeta`, `60°` rotations `rotSixty` / `rotStep`, recursive 2D supertile geometry `thcTail`, `pieceTail`, `pieceHead`, supervectors `superComplex` / `supervec`, angles `superAngle` / `hatAngle`, and `hiddenSeq` ($G_n$). |
| [`Papers/arxiv_2404_19621/SupertileRecurrence.lean`](Papers/arxiv_2404_19621/SupertileRecurrence.lean) | Initial supervectors $V_0, V_1, V_2, V_3$, complex decomposition (`halfHexagonVec`, `bridgeW`, `bridgeU`, `bridgeZ`, `bridgeY`, `bridgeA`), and the second-order recurrence $V_n = 3 V_{n-1} - V_{n-2}$ ($n \ge 3$) for both the hat tile and general $\mathrm{Tile}(a, b)$. |
| [`Papers/arxiv_2404_19621/HiddenSequence.lean`](Papers/arxiv_2404_19621/HiddenSequence.lean) | Characteristic roots $\varphi^{\pm 2}$, even-indexed Fibonacci/Lucas Binet formulas, integrality and linear recurrence $G_n = 7 G_{n-1} - G_{n-2} - 7$, verification of the first 13 values of $G_n$, and trigonometric/asymptotic helper identities. |
| [`Papers/arxiv_2404_19621/HatRotation.lean`](Papers/arxiv_2404_19621/HatRotation.lean) | Closed-form hat supervectors $V_n = (F_{2n}, \sqrt{3} L_{2n})$, total rotation $\lim_{n\to\infty}\theta_n = \operatorname{arccot}(\sqrt{15}) = \arcsin(1/4)$, incremental angle $\operatorname{arccot}(G_n \sqrt{3})$, and scaling limits. |
| [`Papers/arxiv_2404_19621/GeneralTile.lean`](Papers/arxiv_2404_19621/GeneralTile.lean) | Tilt-angle domain $\beta \in (-\pi/6, \pi/12) \cup (\pi/12, \pi/3)$, parallel alignment at $\beta = 0$, closed-form $V_n = (F_{2n} s, L_{2n} t)$, repaired step-angle formula, total rotation limit, and scaling limits. |
| [`Papers/arxiv_2404_19621/Errata.lean`](Papers/arxiv_2404_19621/Errata.lean) | Concrete counterexample `(a, b) = (1, 2)` at `n = 2` and general failure theorem for non-hat edge ratios. |
