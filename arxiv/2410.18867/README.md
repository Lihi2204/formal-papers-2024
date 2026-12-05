# Nonzero Constant Wronskians of Polynomials and Laurent Polynomials, and Geometric Consequences

Lean 4 formalization of Carlos Hermoso and Juan Gerardo Alcázar, *"Nonzero Constant Wronskians of Polynomials and Laurent Polynomials, and Geometric Consequences"* (`arXiv:2410.18867v1`), built on `Mathlib`, `TauCeti`, and `PaperLib` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars. While the polynomial and Laurent polynomial characterizations in Sections 2–3 hold in full, Theorem 22 (Section 4) and the Section 4 $n \ge 3$ multi-pole impossibility conjecture are formally refuted as stated over every characteristic-zero field, and Theorem 9 (Section 2.1) fails without ruling out isotropic denominator cancellation; sharp repaired theorems and jointly inhabited witnesses are formalized alongside the counterexamples.

## Source & Attribution

- **Title**: *Nonzero Constant Wronskians of Polynomials and Laurent Polynomials, and Geometric Consequences*
- **Author(s)**: Carlos Hermoso, Juan Gerardo Alcázar
- **Copyright**: Copyright © 2024 Carlos Hermoso, Juan Gerardo Alcázar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.18867 (`arXiv:2410.18867v1`); arXiv math.AG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, examples, lemmas, propositions, theorems, corollaries, remarks, and the multi-pole open conjecture in Sections 2, 3, and 4 of `Constant_Wronskian.tex` (`arXiv:2410.18867v1`). Section 5 consists of prose outlook on formal power series and contains no numbered mathematical results.
- **Discrepancies & Repairs**: Where compiled claims in `arXiv:2410.18867v1` fail as stated (Theorem 9, Remark 10, Section 3 opening example, Example 13, Theorem 22, and the Section 4 conjecture), both explicit compiling counterexamples/disproofs and sharp repaired positive theorems (with jointly inhabited witnesses) are provided; see [Formalization Notes](#formalization-notes).

## Refuted Key Results

- **Theorem 22** (Section 4, `Constant_Wronskian.tex:551–553`, `arXiv:2410.18867v1`): Refuted under all standing and local hypotheses by `Papers.arxiv_2410_18867.not_theorem22_as_stated` and `Papers.arxiv_2410_18867.not_theorem22_for_field` (explicit $n = 2$ counterexamples: `Papers.arxiv_2410_18867.theorem22_counterexample_split_poles`, `Papers.arxiv_2410_18867.theorem22_counterexample_shared_poles`, `Papers.arxiv_2410_18867.theorem22_counterexample_linear_poly_part`). Sharp repaired impossibility theorems under boundedness at infinity are proved in `Papers.arxiv_2410_18867.theorem22_repaired_proper` and `Papers.arxiv_2410_18867.theorem22_repaired_bounded_at_infty` with witness `Papers.arxiv_2410_18867.theorem22_repaired_nonvacuous_witness`. See [Formalization Notes](#formalization-notes).
  - Downstream results not formalized (depend on refuted Theorem 22): None (Theorem 22 has no downstream theorems in `Constant_Wronskian.tex`; the Section 4 $n \ge 3$ open conjecture is independently refuted below).
- **Section 4 Open Problem ($n \ge 3$)** (`Constant_Wronskian.tex:566`, `arXiv:2410.18867v1`): Refuted for every $n \ge 2$ over every characteristic-zero field by `Papers.arxiv_2410_18867.not_multiPoleConstantWronskianConjecture` and `Papers.arxiv_2410_18867.exists_multiPole_constant_wronskian_all_n`; repaired under boundedness at infinity by `Papers.arxiv_2410_18867.impossibility_bounded_at_infty_all_n`. See [Formalization Notes](#formalization-notes).
  - Downstream results not formalized (depend on refuted Section 4 Open Problem): None.

## Module Map

| File | Scope in `Constant_Wronskian.tex` | Main Declarations (`Papers.arxiv_2410_18867`) |
| :--- | :--- | :--- |
| [Papers/arxiv_2410_18867.lean](Papers/arxiv_2410_18867/) | Root export module | Re-exports all three paper submodules |
| [Papers/arxiv_2410_18867/PolynomialWronskian.lean](Papers/arxiv_2410_18867/PolynomialWronskian.lean) | Section 2 and Section 2.1: Examples, Prop. 1–2, Cor. 3, Thm. 4–5, Cor. 6, Rem. 7, Thm. 8–9, Rem. 10 | `example_poly_wronskian_neg_eight`, `proposition1_distinct_degrees`, `proposition2_wronskian_degree`, `corollary3_strictAnti_degrees`, `theorem4_constant_wronskian_iff`, `theorem5_degree_eq_and_hyperplane`, `corollary6_hyperplane_of_constant_wronskian`, `remark7_hyperplane_converse_false`, `rationalNormalCurveAffine`, `theorem8_hodograph_iff_affine_rationalNormalCurve`, `theorem9_planar_curvature_counterexample`, `theorem9_space_torsion_counterexample`, `theorem9_planar_repaired_wronskian`, `theorem9_planar_repaired_curvature`, `theorem9_planar_witness`, `theorem9_space_repaired_wronskian`, `theorem9_space_repaired_torsion`, `theorem9_space_witness`, `remark10_reparametrization`, `remark10_reparametrization_ne` |
| [Papers/arxiv_2410_18867/LaurentWronskian.lean](Papers/arxiv_2410_18867/LaurentWronskian.lean) | Section 3: Opening example, Prop. 12, Ex. 13, Prop. 14, Lem. 15, Prop. 16–17, Thm. 18, Ex. 19, Rem. 20 | `example11_laurent_wronskian_neg_fifty_six`, `example11_typo_one_over_t_cubed`, `proposition12_distinct_degrees`, `example13_laurent_reductions`, `proposition14_wronskian_degrees`, `lemma15_coupled_distinct_degrees`, `proposition16_sum_and_eq_degrees`, `proposition17_monomial_basis`, `proposition17_exists_monomial_basis`, `theorem18_constant_laurent_wronskian_iff`, `example19_laurent_exponent_sum`, `remark20_toric_unbounded_nonhyperplane` |
| [Papers/arxiv_2410_18867/RationalWronskian.lean](Papers/arxiv_2410_18867/RationalWronskian.lean) | Remark 21 & Section 4: Pole setup, translation invariance, Thm. 22 & $n \ge 3$ open problem | `HasPoleAt`, `rational_wronskian_translation_invariant`, `laurent_translation_wronskian_eq_of_eq_C`, `remark21_shifted_laurent_constant_wronskian_iff`, `theorem22_counterexample_split_poles`, `theorem22_counterexample_shared_poles`, `theorem22_counterexample_linear_poly_part`, `not_theorem22_as_stated`, `not_theorem22_for_field`, `theorem22_repaired_proper`, `theorem22_repaired_bounded_at_infty`, `theorem22_repaired_nonvacuous_witness`, `MultiPoleConstantWronskianConjecture`, `exists_multiPole_constant_wronskian_all_n`, `not_multiPoleConstantWronskianConjecture`, `impossibility_bounded_at_infty_all_n` |

## Upstream Reusable Library Modules

Paper-independent differential-algebraic theory and reusable carriers live in `PaperLib/`:

- `PaperLib.RingTheory.Derivation.PolynomialWronskian`: Vandermonde–Wronskian determinant formula, degree-reduction lemma, and characterization of nonzero constant polynomial Wronskians.
- `PaperLib.RingTheory.Derivation.LaurentDegree`: `LaurentPolynomial.minDegree`, `maxIntDegree`, `minIntDegree`, `leadingCoeff`, `trailingCoeff`, and monomial linear independence.
- `PaperLib.RingTheory.Derivation.LaurentWronskian`: Laurent Wronskian `degree`/`minDegree` bounds and exact formulas, coupled max/min degree reductions, and nonzero constant Laurent Wronskian characterization.
- `PaperLib.FieldTheory.RatFunc.Wronskian`: translation covariance under `RatFunc.translationAut`, differential covariance of `RatFunc.laurentPolyAlgHom`, `RatFunc.inftyOrder`, bounded-at-infinity obstruction, constructive $n \ge 2$ two-pole constant-Wronskian families, and sharpness witnesses.

## Formalization Notes

The following discrepancies were identified while formalizing `Constant_Wronskian.tex` (`arXiv:2410.18867v1`) in Lean 4 under standard Lean axioms. For each item, the formalization provides an explicit compiling counterexample on the source's exact mathematical objects together with sharp repaired theorems where applicable.

### 1. Theorem 9 (Section 2.1, `Constant_Wronskian.tex:363–369`)

**Compiled statement.** Parts (i) and (ii) assert that if a real polynomial curve $x(t)$ in $\mathbb{R}^2$ (respectively $\mathbb{R}^3$) has no real or complex parameter values $z \in \mathbb{C}$ where its curvature (respectively torsion) vanishes, then $x(t)$ is an affine image of the rational normal curve $(t, t^2)$ (respectively $(t, t^2, t^3)$).

**Discrepancy.** The denominator of planar curvature $\kappa(t)^2 = W(x'(t))^2 / \Vert x'(t) \Vert^6$ is $(\Vert x'(t) \Vert^2)^3$, and the denominator of space torsion $\tau(t) = W(x'(t)) / \Vert x'(t) \times x''(t) \Vert^2$ is $\Vert x'(t) \times x''(t) \Vert^2$. Complex roots of the hodograph Wronskian $W(x'(z))$ can coincide with complex isotropic roots of these denominators, so curvature/torsion can remain nonzero at every non-isotropic complex point (and strictly positive on $\mathbb{R}$) even when $W(x')$ is nonconstant:

- **Planar counterexample (`PolynomialWronskian.lean`: `theorem9_planar_curvature_counterexample`)**: $x(t) = (t - t^3/3, t^2)$ has hodograph Wronskian $W(x') = 2(1 + t^2)$ and squared speed $\Vert x' \Vert^2 = (1 + t^2)^2$. For every $z \in \mathbb{C}$ with $\Vert x'(z) \Vert^2 \ne 0$, $\kappa(z)^2 = 4 / (1 + z^2)^4 \ne 0$, and on $\mathbb{R}$ both $\Vert x'(t) \Vert^2 > 0$ and $\kappa(t) > 0$, yet $\deg(x_0) = 3$ and $x$ is not an affine image of $(t, t^2)$ (even up to polynomial reparametrization).
- **Space counterexample (`PolynomialWronskian.lean`: `theorem9_space_torsion_counterexample`)**: $x(t) = (t - t^3/3, t^2, t + 2t^3/3 + t^5/5)$ has hodograph Wronskian $W(x') = 12(1 + t^2)^2$ and binormal norm squared $\Vert x' \times x'' \Vert^2 = 4(1 + t^2)^2(t^2 + 2)(t^4 + t^2 + 1)$. At every non-isotropic $z \in \mathbb{C}$, $\tau(z) = 3 / ((z^2 + 2)(z^4 + z^2 + 1)) \ne 0$, and on $\mathbb{R}$ torsion is strictly positive, yet $\deg(x_2) = 5$ and $x$ is not an affine image of $(t, t^2, t^3)$ (even up to polynomial reparametrization).

**Sharp repair.** Requiring in addition that $W(x'(z)) \ne 0$ at every complex isotropic root of $\Vert x' \Vert^2$ (respectively $\Vert x' \times x'' \Vert^2$)—equivalently, requiring $W(x'(z)) \ne 0$ for all $z \in \mathbb{C}$—makes the theorem true; proved in `theorem9_planar_repaired_wronskian`, `theorem9_planar_repaired_curvature`, `theorem9_space_repaired_wronskian`, and `theorem9_space_repaired_torsion`, with jointly inhabited rational-normal-curve witnesses `theorem9_planar_witness` and `theorem9_space_witness`.

### 2. Remark 10 (Section 2.1, `Constant_Wronskian.tex:372`)

**Compiled statement.** States that for $y(t) = (t, t^2 - t, t^2 + 1)$, the Wronskian is $W(y(t)) = -2$.

**Discrepancy.** Evaluating the Wronskian determinant $\det(y, y', y'')$ gives $+2$ rather than $-2$, which is also consistent with the chain rule calculation $W(y \circ \phi)(t) = (\phi'(t))^3 W(y)(\phi(t)) = 8t^3 \cdot 2 = 16t^3$ for $\phi(t) = t^2$ stated immediately afterward. Formalized in `PolynomialWronskian.lean`: `remark10_reparametrization` and `remark10_reparametrization_ne`.

### 3. Section 3 Opening Example (Section 3, `Constant_Wronskian.tex:386`)

**Compiled statement.** The displayed equation writes $W(t^6, 1/t, 1/t^3) = -56$ on the left-hand side while populating the third column of the Wronskian matrix (lines 388–390) and Example 19 (line 520) with $1/t^2$.

**Discrepancy.** Formalized in `LaurentWronskian.lean`: `example11_laurent_wronskian_neg_fifty_six` proves $W(t^6, t^{-1}, t^{-2}) = -56$, whereas `example11_typo_one_over_t_cubed` proves $W(t^6, t^{-1}, t^{-3}) = -126 t^{-1} \ne -56$ over every characteristic-zero field.

### 4. Example 13 (Section 3, `Constant_Wronskian.tex:415`, `Constant_Wronskian.tex:418`)

**Compiled statement.** For $p_1(t) = t^2 - 1 + t^{-1}$, $p_2(t) = t^2 + t - t^{-2}$, $p_3(t) = t + t^{-2}$, the $(2, 2)$ entry of the Wronskian matrix is printed as $2t + 1 + 2t^{-2}$, and the determinant is printed as $2 - 3t^{-1} - 12t^{-2} - 8t^{-3} + 6t^{-5}$.

**Discrepancy.** The true first derivative of $p_2$ is $2t + 1 + 2t^{-3}$ (with second derivative $2 - 6t^{-4}$), and the true determinant is $2 - 6t^{-1} - 24t^{-2} - 16t^{-3} + 12t^{-5}$ (every nonconstant term in the printed formula is halved). Verified in `LaurentWronskian.lean`: `example13_laurent_reductions`.

### 5. Theorem 22 (Section 4, `Constant_Wronskian.tex:551`) and Section 4 Open Problem ($n \ge 3$, `Constant_Wronskian.tex:566`)

**Compiled statement.** Theorem 22 asserts that two linearly independent rational functions $p_1, p_2 \in K(t)$ with at least two distinct poles cannot have a nonzero constant Wronskian (`Constant_Wronskian.tex:551`–`553`); the Section 4 open problem (`Constant_Wronskian.tex:566`) conjectures the same impossibility for all $n \ge 3$.

**Discrepancy.** The proof of Theorem 22 assumes that elimination isolates poles without cancellation against positive-power polynomial parts. In fact, nonzero constant Wronskians occur both for $n = 2$ and for every $n \ge 2$ over any characteristic-zero field $K$ when polynomial growth at $\infty$ cancels polar singularities:

- **Split-pole $n = 2$ example (`RationalWronskian.lean`: `theorem22_counterexample_split_poles`)**: $f_1 = X^2 - X - 1 + X^{-1}$ (pole at $0$) and $f_2 = -X^2 + X + 1 + (X - 1)^{-1}$ (pole at $1$) are linearly independent and satisfy $W(f_1, f_2) = -6$.
- **Shared two-pole $n = 2$ example (`RationalWronskian.lean`: `theorem22_counterexample_shared_poles`)**: $p_1 = f_1 + f_2$ and $p_2 = f_1 - f_2$ are linearly independent, each has both poles $0$ and $1$, and $W(p_1, p_2) = 12$.
- **Linear-growth $n = 2$ example (`RationalWronskian.lean`: `theorem22_counterexample_linear_poly_part`)**: $h_1 = g_1 + g_2$ and $h_2 = g_1 - g_2$ with $g_1 = 1 + (3X(X - 1))^{-1}$ and $g_2 = X^2 / (X - 1)$ are linearly independent, each has both poles $0$ and $1$ with $\deg h_i.\mathrm{num} \le \deg h_i.\mathrm{denom} + 1$, and $W(h_1, h_2) = -2$.
- **General $n \ge 2$ constructive family and conjecture refutation (`RationalWronskian.lean`: `not_theorem22_as_stated`, `not_theorem22_for_field`, `exists_multiPole_constant_wronskian_all_n`, `not_multiPoleConstantWronskianConjecture`)**: for every $n \ge 2$, explicit $K$-linearly independent $n$-tuples exist in which every component has poles at both $0$ and $1$ and $W(p_0, \dots, p_{n-1}) = 1$, refuting both Theorem 22 (globally and over every characteristic-zero field $K$) and `MultiPoleConstantWronskianConjecture`.

**Sharp repair.** Requiring all components to be bounded at infinity ($\deg p_i.\mathrm{num} \le \deg p_i.\mathrm{denom}$, in particular for all proper rational functions with $\deg p_i.\mathrm{num} < \deg p_i.\mathrm{denom}$) yields the sharp impossibility theorems for $n = 2$ (`theorem22_repaired_proper`, `theorem22_repaired_proper_of_linearIndependent`, `theorem22_repaired_bounded_at_infty`, `theorem22_repaired_bounded_at_infty_of_linearIndependent`, with joint two-pole proper witness `theorem22_repaired_nonvacuous_witness`) and for every $n \ge 2$ (`impossibility_bounded_at_infty_all_n`, `impossibility_bounded_at_infty_all_n_of_linearIndependent`).
