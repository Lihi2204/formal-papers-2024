# On the Intersection of Two Conics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every item below cites the compiled text of Michela Mancini and John A. Christian, *On the Intersection of Two Conics*, `arXiv:2403.08953v2` (`template.tex`, lines 1–780 before `\end{document}`), includes a compiling Lean 4 counterexample satisfying all standing assumptions of the paper, and points to the sharp amended theorem in `Papers/arxiv_2403_08953/`.

---

### 1. Degree Reduction of the Canonical Quartic (Section 3.1, line 247)

- **Compiled source (`arXiv:2403.08953v2`, `template.tex` line 247)**:
  > "Note that if one of the points $\bp_0$, $\bp_1$, $\bp_2$ is an intersection point, Eq. \eqref{eq:quartic} will have degree less than four. The missing solution will be one of the reference points."

- **Note**: Under the standing assumption that $\mathbf{C}_1$ is symmetric and nonsingular:
  1. $\mathbf{p}_0$ (the pole of the line through $\mathbf{p}_1, \mathbf{p}_2$ with respect to $\mathbf{C}_1$) never lies on $\mathbf{C}_1$ (`not_isOnConic_canonicalPole`), so $\mathbf{p}_0$ cannot be an intersection point; if $\mathbf{p}_0 \in \mathbf{C}_2$, then $a_2' = 0$, leaving the quartic's $x'^4$ coefficient $c_2'$ unaffected.
  2. $\mathbf{p}_2$ corresponds in the canonical frame to $[0, 0, 1]^\top = [0, 0^2, 1]^\top$. Thus $\mathbf{p}_2 \in \mathbf{C}_2$ holds if and only if $f_2' = 0$ (`canonicalQuarticPoly_eval_zero_iff`), which means $x' = 0$ is already an affine root of Eq. `\eqref{eq:quartic}` (`canonicalIntersectionPoint_zero_mk_eq`) and the degree stays $4$ whenever $\mathbf{p}_1 \notin \mathbf{C}_2$.
  3. Eq. `\eqref{eq:quartic}` has degree strictly less than $4$ ($c_2' = 0$) if and only if $\mathbf{p}_1 \in \mathbf{C}_2$ (`canonicalQuarticPoly_natDegree_lt_four_iff`), in which case $[\mathbf{p}_1]$ maps to $[0, 1, 0]^\top$ at infinity.

- **Lean counterexample**: [`erratum_sec31_p0_and_p2_on_C2_degree_four`](Papers/arxiv_2403_08953/CanonicalQuartic.lean) over $\mathbb{Q}$, using the nonsingular symmetric conics $C_1 = x^2 + y^2 - 6x - 6y + 5$ and $C_2 = 9x^2 - 2y^2 + 2$ with $p_1 = [0, 5, 1]^\top \in C_1 \setminus C_2$, $p_2 = [0, 1, 1]^\top \in C_1 \cap C_2$, $p_3 = [5, 0, 1]^\top \in C_1$, and pole $p_0 = [-16, 36, 12]^\top \propto [-4/3, 3, 1]^\top \in C_2 \setminus C_1$: `canonicalQuarticPoly (Hᵀ * C₂ * H)` still has `natDegree = 4`, evaluates to `0` at `x' = 0`, and recovers `[p₂]` at `x' = 0`.
- **Amended theorems (`CanonicalQuartic.lean`)**: `conicCoeffC_canonical_eq_zero_iff`, `canonicalQuarticPoly_natDegree_lt_four_iff`, `canonicalQuarticPoly_eval_zero_iff`, `canonicalIntersectionPoint_zero_mk_eq`, and `mem_projectiveConicSet_inter_canonical_iff`.

---

### 2. Printed Entry `672` in $\mathbf{C}_1$ (Section 4.2, line 607)

- **Compiled source (`arXiv:2403.08953v2`, `template.tex` lines 605–609)**:
  $$\mathbf{C}_1 \propto \begin{bmatrix} -8 & 72 & 0 \\ 672 & -8 & 0 \\ 0 & 0 & 320 \end{bmatrix}$$

- **Note**: By lines 97–102 in Section 2.1, conic matrices are symmetric, and line 626 identifies $\mathbf{p}_1 \propto [\sqrt{2}, -\sqrt{2}, 1]^\top$ as the tangency point of $\mathbf{C}_1$ and $\mathbf{C}_2$. With $(1, 0)$ entry `672` (`sec42PrintedC1`), $\mathbf{C}_1$ is neither symmetric (`72 ≠ 672`) nor vanishes on $\mathbf{p}_1$. Replacing `672` with `72` (`sec42C1`, corresponding to $-8x^2 + 144xy - 8y^2 + 320 = 0$, $\det \mathbf{C}_1 = -1638400$) restores symmetry and agrees with every subsequent matrix and intersection point in lines 626–685 (alongside `sec42C2`, $\det \mathbf{C}_2 = -810000$, and exact transformed $(2,2)$ entry $2520 + 200\sqrt{5} \in (2967.21, 2967.22)$).

- **Lean counterexample**: [`erratum_sec42_matrix_entry_672`](Papers/arxiv_2403_08953/NumericalExamples.lean) proves `¬ sec42PrintedC1.IsSymm ∧ ¬ EuclideanGeometry.IsOnConic sec42PrintedC1 ![Real.sqrt 2, -Real.sqrt 2, 1]`.
- **Amended formalization (`NumericalExamples.lean`)**: `sec42C1`, `sec42_congruence_C1`, `sec42_congruence_C2`, `sec42_coeffF_bounds`, `sec42_real_inter_eq`, and `sec42_complex_inter_eq`.

---

### 3. Canonical-Method Pseudocode Guard & Scalar Indexing (Appendix A, Algorithm 1 `\label{alg:method2}`, lines 704 and 707)

- **Compiled source (`arXiv:2403.08953v2`, `template.tex` lines 704 and 707)**:
  - Line 704: "set $\lambda_3 = 1$ and compute $\lambda_{1,2,3}$ \Comment{Eq. \eqref{eq:lambdas}}"
  - Line 707: "compute $x'_{a,b,c,d}$ solving the quartic of Eq. \eqref{eq:quartic} \Comment{see Appendix \ref{app:quarticsolution}}"

- **Note**:
  1. Line 707 passes Eq. `\eqref{eq:quartic}` directly to Appendix B, whose solver assumes nonzero leading coefficient $c_2' \neq 0$ (`a ≠ 0` at line 750). Whenever the arbitrarily chosen point $\mathbf{p}_1 \in \mathbf{C}_1$ also lies on $\mathbf{C}_2$, $c_2' = 0$ and the polynomial has degree at most $3$ (`canonicalQuarticPoly_natDegree_lt_four_iff`), leaving the Appendix B quartic solver inapplicable and omitting the intersection point $[\mathbf{p}_1]$.
  2. Line 704 writes $\lambda_{1,2,3}$ instead of $\lambda_{0,1,2}$ (compare Eq. `\eqref{eq:lambdas}` at lines 145–153 and Algorithm 2 line 724).

- **Lean witness**: [`canonical_degree_lt_four_witness_rat`](Papers/arxiv_2403_08953/CanonicalQuartic.lean) exhibits two nonsingular symmetric conics over $\mathbb{Q}$ with $p_1 \in C_1 \cap C_2$ where `(canonicalQuarticPoly (Hᵀ * C₂ * H)).natDegree < 4`.
- **Amended formalization (`Algorithms.lean`)**: `canonicalMethodFinset` computes `(λ₀, λ₁, λ₂)`, branches explicitly on `conicCoeffC C₂' = 0` to insert `[p₁]` alongside the roots of `canonicalQuarticPoly C₂'`, and is proved sound and complete in `coe_canonicalMethodFinset_eq_inter`, `canonicalMethodFinset_card_le_four`, and `alg_method2_complete`.

---

### 4. Self-Polar Triangle Pseudocode Conditions (Appendix A, Algorithm 2 `\label{alg:cap}`, lines 721, 733, and 737; Section 3.2, line 356)

- **Compiled source (`arXiv:2403.08953v2`, `template.tex` lines 356 and 721–737)**:
  - Line 721: `\If{\(\bp_l^T\bC_1\bp_l=\bp_l^T\bC_2\bp_l=\bp_m^T\bC_1\bp_m=\bp_m^T\bC_2\bp_m=0\) for some \(l\neq m\)}`
  - Line 733: `set \(\bp_{3}\propto[1\,1\,1]^T,\,\lambda_3=1\)`
  - Line 737 (and Section 3.2 line 356): computes $x'^2$ and $y'^2$ via Eqs. `\eqref{eq:self-polarX_sq}` and `\eqref{eq:self-polarY_sq_v2}`, dividing by $a_2' c_1' - a_1' c_2'$, after Section 3.2 line 356 asserts that double tangency "doesn't really represent a problem for our approach, as the number of common self-polar triangles is infinite and the algorithm continues to be valid."

- **Statement discrepancies and Lean counterexamples (`Algorithms.lean`)**:
  1. **Single tangency detection (line 721)**: Under single tangency, $\mathbf{C}_2^{-1}\mathbf{C}_1$ fails to be diagonalizable, so its eigenvectors need not include two projectively distinct points $\mathbf{p}_l, \mathbf{p}_m$ on $\mathbf{C}_1 \cap \mathbf{C}_2$. In [`erratum_alg2_line721_single_tangency`](Papers/arxiv_2403_08953/Algorithms.lean) on $C_1 = 2(x^2 - yz)$ and $C_2 = 10x^2 - 6xz - 8yz + 4z^2$ over $\mathbb{Q}$ (symmetric, nonsingular, tangent at $[0, 1, 0]$), every nonzero eigenvector of $C_2^{-1} C_1$ is a scalar multiple of $[0, 1, 0]$ or $[1, 3, 0]$, and $[1, 3, 0]$ lies on neither conic; thus no two projectively distinct eigenvectors lie on $C_1 \cap C_2$, and any three eigenvectors are linearly dependent (`det = 0`).
  2. **Fixed unit point $\mathbf{p}_3 = [1, 1, 1]^\top$ (line 733)**: Although Section 3.2 line 298 explicitly requires no three of $\mathbf{p}_0, \mathbf{p}_1, \mathbf{p}_2, \mathbf{p}_3$ to be collinear, line 733 hardcodes $\mathbf{p}_3 \propto [1, 1, 1]^\top$. In [`erratum_alg2_line733_collinear_unit_point`](Papers/arxiv_2403_08953/Algorithms.lean) on $C_1 = 4x^2 - 4y^2 + 16yz - 4z^2$ and $C_2 = 4x^2 - 4y^2 + 20yz - 4z^2$ over $\mathbb{Q}$ (symmetric, nonsingular, intersecting in four distinct points), *every* common self-polar triangle $(q_0, q_1, q_2)$ satisfies `¬ NoThreeCollinear4 q₀ q₁ q₂ ![1, 1, 1]` and gives `(frameHomography q₀ q₁ q₂ ![1, 1, 1]).det = 0`. Repaired by `exists_unitPoint_noThreeCollinear4` (e.g. $p_3 = p_0 + p_1 + p_2$).
  3. **Vanishing denominator $\Delta = a_2' c_1' - a_1' c_2'$ and points at infinity under double tangency (line 737, line 356)**: Not every common self-polar triangle in the infinite double-tangency family yields $\Delta \neq 0$ or keeps the intersections in the affine chart $z' \neq 0$. In [`erratum_alg2_line737_double_tangency_delta_zero`](Papers/arxiv_2403_08953/Algorithms.lean) on $C_1 = \mathrm{diag}(1, 1, -1)$ and $C_2 = \mathrm{diag}(1, 2, -1)$ over $\mathbb{Q}$ (doubly tangent at $[\pm 1, 0, 1]$), the eigenvector triangle $(e_0, e_2, e_1)$ has no vertex on either conic (line 721 condition false) and satisfies `NoThreeCollinear4` with $p_3 = [1, 1, 1]^\top$ (line 733 succeeds), yet $c_1' a_2' - a_1' c_2' = 0$ and both intersection points map under $H^{-1}$ to $z' = 0$, outside the affine ansatz $[\pm\sqrt{x'^2}, \pm\sqrt{y'^2}, 1]^\top$.

- **Amended formalization (`Algorithms.lean`, `SingleTangencyFallback.lean`)**: `coe_algCapDiagFinset_eq_inter` (explicit `NoThreeCollinear4` and $\Delta \neq 0$ guards), `coe_algCapSingleTangencyFinset_eq_inter` (with `a₂' + e₂' ≠ 0`), `mem_projectiveConicSet_inter_osculating_iff` (for the $a_2' + e_2' = 0$ osculating fallback, witnessed by `singleTangency_osculating_witness_rat`), and `alg_cap_sound_and_complete`.

---

### 5. Singular Cases in the Ferrari–Cardano Quartic Formulas (Appendix B, lines 759–773)

- **Compiled source (`arXiv:2403.08953v2`, `template.tex` lines 759–773)**:
  $$\Delta_0 = \sqrt[3]{\frac{s + \sqrt{s^2 - 4q^3}}{2}}, \qquad Q = \frac{1}{2}\sqrt{-\frac{2}{3}p + \frac{1}{3a}\left(\Delta_0 + \frac{q}{\Delta_0}\right)}$$
  followed by rotating $\Delta_0 \mapsto \Delta_0 e^{2\pi n i / 3}$ when $Q \simeq 0$ and dividing by $Q$ in $S / Q$ inside lines 769–773.

- **Statement discrepancies and Lean counterexamples (`QuarticFormula.lean`)**:
  1. **Case $q = 0, s < 0$ (lines 759–764)**: Under the standard principal square root, $\sqrt{s^2} = -s$, so $s + \sqrt{s^2 - 4q^3} = 0$ and $\Delta_0 = 0$. Rotating $0$ by $e^{2\pi n i / 3}$ leaves $\Delta_0 = 0$ for all $n \in \mathbb{Z}$, rendering $q / \Delta_0$ indeterminate ($0/0$). Moreover, setting $q / \Delta_0 = 0$ produces a value of $Q$ that does not satisfy the resolvent cubic, so none of $x_{1,2,3,4}$ is a root. [`erratum_appendixB_neg_s_zero_q`](Papers/arxiv_2403_08953/QuarticFormula.lean) proves this on $X^4 - 3X^2 + X - 3/4$ ($q = 0, s = -189$): for every $n \in \mathbb{Z}$, `printedFerrariDelta0Rot` is `0` and all four printed values `printedFerrariX1Of`–`X4Of` fail to evaluate to `0`.
  2. **Case $q = s = 0$ (lines 759–760)**: Both $s \pm \sqrt{s^2 - 4q^3}$ vanish, so every branch gives $\Delta_0 = 0$ and $q / \Delta_0 = 0/0$ is indeterminate. [`erratum_appendixB_triple_root`](Papers/arxiv_2403_08953/QuarticFormula.lean) exhibits $(X - 1)^3 (X + 3) = X^4 - 6X^2 + 8X - 3$, where every rotated branch gives $\Delta_0 = 0$, whereas the direct resolvent root $z = -2p/3 = 4$ yields $Q = 1$ and the exact roots $\{1, -3, 1, 1\}$.
  3. **Quadruple-root case $p = S = R = 0$ (lines 762–773)**: Every cube-root branch produces $Q = 0$, so $S / Q = 0/0$ is indeterminate in lines 769–773 and rotating $\Delta_0$ cannot yield $Q \neq 0$. [`erratum_appendixB_quadruple_root`](Papers/arxiv_2403_08953/QuarticFormula.lean) proves this on $X^4$.

- **Amended formalization (`QuarticFormula.lean`)**: `ferrariResolventZ` (picks the nonzero sign in $(s \pm \sqrt{s^2 - 4q^3})/2$ when $(q, s) \neq (0, 0)$ and uses $-2p/3$ when $q = s = 0$), `ferrariQ` (uses `exists_ferrariResolventBranch_ne_zero` whenever $p \neq 0 \lor S \neq 0 \lor R \neq 0$), and `ferrariRoots` (returns $-b/(4a)$ when $p = S = R = 0$), proved exact in `ferrariRoots_factorization`, `eval_eq_zero_iff_mem_ferrariRoots`, and `roots_quarticPoly_eq_ferrariRoots`.

## Source & Attribution

- **Title**: *On the Intersection of Two Conics*
- **Author(s)**: Michela Mancini, John A. Christian
- **Copyright**: Copyright © 2024 Michela Mancini, John A. Christian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.08953 (`arXiv:2403.08953v2`); arXiv math.AG (2024), Publication Date: 2024-03-13
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the compiled LaTeX body of `arXiv:2403.08953v2` (`template.tex`, lines 1–780 before `\end{document}`, excluding the `\begin{comment}` block at lines 191–208 and `%`-comment line 689). All declarations live inside `namespace Papers.arxiv_2403_08953` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), exported through the umbrella module [`Papers/arxiv_2403_08953.lean`](Papers/arxiv_2403_08953/).

The formalization uses canonical `Mathlib` and `PaperLib` types directly:
- Symmetric $3 \times 3$ conic matrices `C : Matrix (Fin 3) (Fin 3) K`, incidence `EuclideanGeometry.IsOnConic`, line tangency `EuclideanGeometry.IsTangentToConic`, and projective point sets `ProjectiveConicSet C : Set (ℙ K (Fin 3 → K))`.
- Projective frames `Projectivization.IsProjectiveFrame` (from `PaperLib.LinearAlgebra.Projectivization.Frame`), general-position predicate `NoThreeCollinear4`, and explicit frame homographies `frameHomography`.
- Univariate polynomial ring `K[X]` with quartic discriminant and resolvent cubic identities (`PaperLib.Algebra.Polynomial.QuarticDiscriminant` and `QuarticResolvent`), real intermediate-value root localization, and exact complex root factorizations.

Four figure files referenced in `template.tex` (`pole-polar.png`, `self-polar2.png`, `four-points.png`, `tangent.png`) are not included in the arXiv LaTeX source archive; their associated geometric constructions, polarity diagrams, and numerical conics are formalized directly from the definitions, equations, and matrices in `template.tex`. Five source-statement discrepancies and unguarded edge cases in `arXiv:2403.08953v2` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`template.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2.1–2.2 | [`ConicsAndFrames.lean`](Papers/arxiv_2403_08953/ConicsAndFrames.lean) | `conicMatrix`, `conicQuadratic`, `ProjectiveConicSet`, `polarLine`, `polarPoint`, `adjPolarPoint`, `isTangentToConic_polarLine_iff_isOnConic`, `NoThreeCollinear4`, `homographyScalars`, `frameHomography`, `isProjectiveFrame_iff_noThreeCollinear4`, `isOnConic_frameHomography_iff` |
| Section 3.1 (lines 162–209, `\eqref{eq:points-on-conic}`–`\eqref{eq:c1p-parabola}`) | [`CanonicalParabola.lean`](Papers/arxiv_2403_08953/CanonicalParabola.lean) | `canonicalPoint1`–`canonicalPoint3Minus`, `exists_three_points_on_conic_of_isAlgClosed`, `canonicalPole`, `canonical_noThreeCollinear4`, `canonicalParabolaMatrix`, `canonicalParabolaFrame`, `canonicalParabola_congruence`, `projectiveConicSet_canonical_transform` |
| Section 3.1 (lines 210–248, `\eqref{eq:c2Generic}`–`\eqref{eq:quartic-s}`) | [`CanonicalQuartic.lean`](Papers/arxiv_2403_08953/CanonicalQuartic.lean) | `canonicalQuarticPoly`, `canonicalIntersectionPoint`, `mem_projectiveConicSet_inter_canonical_iff`, `canonicalIntersectionEquiv`, `exists_finset_projectiveConicSet_inter_card_le_four`, `nonempty_projectiveConicSet_inter_of_isAlgClosed`, `canonicalQuarticPoly_natDegree_lt_four_iff`, `erratum_sec31_p0_and_p2_on_C2_degree_four` |
| Section 3.2 (lines 249–356, `\eqref{eq:c1p}`–`\eqref{eq:self-s}`) | [`SelfPolarTriangle.lean`](Papers/arxiv_2403_08953/SelfPolarTriangle.lean) | `IsSelfPolarTriangle`, `isSelfPolarTriangle_iff_frameHomography_diagonal`, `quadrangleDiag0`–`quadrangleDiag2`, `diagonalTriangle_isCommonSelfPolar_of_four_distinct_on_conics`, `common_selfPolar_eigenvector_eq`, `common_selfPolar_triangle_unique`, `doubleTangency_infinite_common_selfPolar`, `projectiveConicSet_commonSelfPolar_eq_algClosed` |
| Section 3.2 (lines 356–365, `\eqref{eq:quadratic}`, `\eqref{eq:quadratic-sol}`) | [`SingleTangencyFallback.lean`](Papers/arxiv_2403_08953/SingleTangencyFallback.lean) | `conicCoeffB_canonical_eq_zero_of_tangent`, `singleTangencyQuadraticPoly`, `mem_projectiveConicSet_inter_singleTangency_iff`, `singleTangency_quadratic_sol_iff`, `mem_projectiveConicSet_inter_osculating_iff`, `mem_projectiveConicSet_inter_singleTangency_complex_iff`, `singleTangency_no_common_selfPolar_triangle` |
| Appendix B (`\label{app:quarticsolution}`, lines 745–773) | [`QuarticFormula.lean`](Papers/arxiv_2403_08953/QuarticFormula.lean) | `quarticP`, `quarticS`, `quarticR`, `quarticQParam`, `quarticSParam`, `ferrariResolventBranch`, `ferrariResolventZ`, `ferrariQ`, `ferrariRoots`, `eval_eq_zero_iff_mem_ferrariRoots`, `erratum_appendixB_neg_s_zero_q`, `erratum_appendixB_triple_root`, `erratum_appendixB_quadruple_root` |
| Appendix A (`\label{alg:method2}`, lines 695–742) | [`Algorithms.lean`](Papers/arxiv_2403_08953/Algorithms.lean) | `canonicalMethodFinset`, `coe_canonicalMethodFinset_eq_inter`, `alg_method2_complete`, `algCapDiagFinset`, `algCapSingleTangencyFinset`, `exists_unitPoint_noThreeCollinear4`, `alg_cap_sound_and_complete`, `erratum_alg2_line721_single_tangency`, `erratum_alg2_line733_collinear_unit_point`, `erratum_alg2_line737_double_tangency_delta_zero` |
| Sections 4.1–4.2 (lines 370–685) | [`NumericalExamples.lean`](Papers/arxiv_2403_08953/NumericalExamples.lean) | `ex1C1`, `ex1C2`, `ex1GenMatNorm`, `ex1_complex_inter_iff_ferrariRoots`, `ex1_four_real_intersections`, `ex1_eigenvector_common_selfPolar`, `ex1_diagonalTriangle_matches_eigenvectors`, `erratum_sec42_matrix_entry_672`, `sec42C1`, `sec42C2`, `sec42_congruence_C1`, `sec42_congruence_C2`, `sec42_real_inter_eq`, `sec42_complex_inter_eq`, `sec42_complex_no_common_selfPolar` |
| Umbrella export | [`../arxiv-2403.08953.lean`](Papers/arxiv_2403_08953/) | Re-exports all eight modules above |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2403_08953'
lake exe axioms --module 'Papers.arxiv_2403_08953'
```
