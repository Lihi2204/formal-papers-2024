# Formalization of `arXiv:2406.07425v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the classification of symmetry-integrable second-order fully-nonlinear evolution equations, their first-order recursion operators, and their links via potentialisation to third-order fully-nonlinear evolution equations.

## Source & Attribution

- **Title**: *On 2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations*
- **Author(s)**: Marianna Euler, Norbert Euler
- **Copyright**: Copyright © 2024 the author(s) (Marianna Euler, Norbert Euler; source notice: `"The author(s). Distributed under a Creative Commons Attribution 4.0 International License"`).
- **Source**: https://arxiv.org/abs/2406.07425 (`arXiv:2406.07425v2`); DOI: https://doi.org/10.46298/ocnmp.13765; *Open Communications in Nonlinear Mathematical Physics*, Proceedings: OCNMP Conference, Bad Ems (Germany), 23–29 June 2024 (August 8, 2024), `ocnmp:13765`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (mathematical statements and proofs translated and formalized in Lean 4). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

Every declaration in this formalization resides inside `namespace Papers.arxiv_2406_07425` and is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on top of `PaperLib.Dynamics.Interval.Schwarzian` and `Mathlib` without custom axioms or external `megatheorem` pillars.

- **Section 2 (Proposition 1)**: Necessity of the vanishing Schwarzian derivative `schwarzianUxxExpr F = 0`, classification of $C^3$ non-degenerate solutions into Möbius-rational (`rationalSecondOrderRHS`) and singular affine forms (`eq_affine_or_moebius_of_schwarzian_eq_zero`), derivation of the general five-term third-order Lie-Bäcklund generator (`exists_generalThirdOrderGenerator_of_isLieBacklundSymmetryOn`), top-order cancellation, and a non-degenerate witness on Subcase 1.3a (`isLieBacklundSymmetryOn_subcase13a_witness`).
- **Section 2 (Proposition 2)**: General commutator characterizations for differential (`FirstOrderDiffOp`, `isDiffRecursionOpOn_iff_coeffs`, `IsDiffRecursionOpOn.maps_linearized_sol`) and integro-differential (`IntegroDiffOp`, `isIntegroRecursionOpOn_of_components`, `isIntegroRecursionOpOn_imp_local_coeffs`) recursion operators, followed by full iff/sufficiency classifications and concrete non-degenerate witnesses for Cases 1, 2, 3.1, 3.2, and 4.
- **Section 3 (Case 1 & Case 2 Links)**: All potentialisation links, second-order Lie-Bäcklund invariances, differential and integro-differential recursion operators, and first hierarchy flows $v_{t_1} = R[v](v_t)$ for Case 1 (Subcases 1.1, 1.2, 1.3a, 1.3b, 1.3c) and Case 2, including the real square-root branch analysis for Subcase 1.1 (`subcase11_potentialisation_link`, `subcase11_potentialisation_link_pos_branch`, `subcase11_potentialisation_link_witness`, `subcase11_printed_pos_branch_counterexample`). Two typographical errata in the source preprint (in Subcase 1.3b and Case 2) are disproved in printed form by explicit counterexamples and proved in repaired form; see [Formalization Notes](#formalization-notes).
- **Section 4 (Concluding Remarks)**: Zero-order potentialisation link (4.1) for $u_t = u_{xx}^6 / u_{xxx}^2$ together with formal non-existence theorems showing that no locally-$C^3$ second-order evolution equation admits (4.1) as a third-order Lie-Bäcklund symmetry (`sec4_no_second_order_equation_for_counterEx`, `sec4_no_nondegenerate_second_order_equation_for_counterEx`, witnessed on the Möbius-rational PDE $F = -v_x^2 / v_{xx}$ in `sec4_no_second_order_equation_rational_witness`); the external non-linkable example `sec4NonLinkableThirdOrderRHS` (stated in the paper by citing Euler & Euler 2024 without proof, and formalized here at the equation-definition level); the four-parameter logarithmic equation (4.2), integro-differential recursion operator (4.3), eight-term flow (4.4), $e^x$ witness, specialization (4.5), and multi-potentialisation link (4.6) (`sec4_multiPotentialisation_link` and `sec4_multiPotentialisation_link_deriv`).

## Module Map

- `Papers/arxiv_2406_07425.lean` — Top-level entrypoint importing all 18 concrete leaf modules.
- `Papers/arxiv_2406_07425/Defs.lean` — Core PDE evaluations, solution predicates, linearizations, Lie-Bäcklund invariance residuals, differential/integro-differential recursion operators, multivariable chain rules, and Taylor jet polynomials.
- `Papers/arxiv_2406_07425/LieBacklund/Jets.lean` — Directional derivatives, jet chain rules, and the fifth-order polynomial expansion of `lieBacklundResidual`.
- `Papers/arxiv_2406_07425/LieBacklund/Schwarzian.lean` — Proposition 1 item 1: affine $u_{xxx}$-structure, Schwarzian necessity (`schwarzianUxxExpr_eq_zero_of_isLieBacklundSymmetryOn`), and Möbius/affine sufficiency and ODE classification.
- `Papers/arxiv_2406_07425/LieBacklund/GeneratorPartials.lean` — Möbius-rational partial derivatives, integration of the leading $u_{xxx}$ coefficient ODE, and algebraic cancellation of the inhomogeneous drift.
- `Papers/arxiv_2406_07425/LieBacklund/Generator.lean` — Proposition 1 item 2: derivation and top-order verification of `generalThirdOrderGenerator`, plus the Subcase 1.3a domain and exponential witnesses.
- `Papers/arxiv_2406_07425/RecursionOperators/GeneralDiff.lean` — Differential commutator expansion (`diffCommCoeff{2,1,0}`), coefficient characterization, and local-regularity `IsDiffRecursionOpOn.maps_linearized_sol`.
- `Papers/arxiv_2406_07425/RecursionOperators/GeneralIntegro.lean` — Integration-by-parts commutator expansion (`integroCommCoeff0`, `integroSymmResidual`, `integroCosymmResidual`), sufficiency, and necessity.
- `Papers/arxiv_2406_07425/RecursionOperators/JetBasics.lean` — Rational (`ratJet`) and affine (`affJet`) second-order jet templates, partials, and flow derivatives.
- `Papers/arxiv_2406_07425/RecursionOperators/JetIdentities.lean` — Symbolic commutator reductions for Proposition 2 Cases 1–4.
- `Papers/arxiv_2406_07425/RecursionOperators/Cases12.lean` — Proposition 2 Cases 1 and 2 (`case1_isIntegroRecursionOpOn_iff`, `case2_isIntegroRecursionOpOn`) with explicit witnesses.
- `Papers/arxiv_2406_07425/RecursionOperators/Cases34.lean` — Proposition 2 Cases 3.1, 3.2, and 4 (`case31_isIntegroRecursionOpOn_iff`, `case32_isIntegroRecursionOpOn_iff`, `case4_isDiffRecursionOpOn_iff`) with explicit witnesses.
- `Papers/arxiv_2406_07425/ThirdOrderLinks/Common.lean` — Case 1 general RHS `fnThirdOrderG1RHS`, shared power templates (`negPowVxxRHS`, `powerDiffOp`, `genThirdOrder`), and potentialisation/symmetry lemmas.
- `Papers/arxiv_2406_07425/ThirdOrderLinks/Subcase11.lean` — Section 3 Subcase 1.1 potentialisation link on $\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) < 0$ (`subcase11_potentialisation_link`, witness `subcase11_potentialisation_link_witness`), positive-branch sign relation and counterexample, Lie-Bäcklund invariance, integro-differential recursion operator `subcase11RecursionOp`, closed-form primitive, hierarchy flow, and cubic witness.
- `Papers/arxiv_2406_07425/ThirdOrderLinks/Subcase12And13a.lean` — Section 3 Subcases 1.2 and 1.3a potentialisation links, Lie-Bäcklund invariances, differential recursion operators, and hierarchy flows.
- `Papers/arxiv_2406_07425/ThirdOrderLinks/Subcase13b.lean` — Section 3 Subcase 1.3b repaired $2^{-1/3}$ potentialisation links from $v$ and $u$, counterexamples refuting the printed exponent $2^{-1/2}$, Lie-Bäcklund invariance, integro-differential operator `subcase13bRecursionOp`, and hierarchy flows.
- `Papers/arxiv_2406_07425/ThirdOrderLinks/Subcase13cAndCase2.lean` — Section 3 Subcase 1.3c multi-potentialisation link and hierarchy, plus Case 2 potentialisation link, Lie-Bäcklund invariance, repaired recursion operator $G_1 = +1/v_{xx}$, and counterexample refuting printed $G_1 = -1/v_{xx}$.
- `Papers/arxiv_2406_07425/ConcludingExamples/CounterExample.lean` — Section 4 eq. (4.1) potentialisation link, locally-$C^3$ non-existence of any non-degenerate second-order counterpart (`sec4_no_second_order_equation_for_counterEx`, `sec4_no_nondegenerate_second_order_equation_for_counterEx`, rational witness `sec4_no_second_order_equation_rational_witness`), and `sec4NonLinkableThirdOrderRHS`.
- `Papers/arxiv_2406_07425/ConcludingExamples/LogHierarchy.lean` — Section 4 eqs. (4.2)–(4.6): four-parameter logarithmic equation, integro-differential operator, eight-term third-order flow, $e^x$ witness, specialization, and multi-potentialisation link.

## Formalization Notes

This document records typographical discrepancies identified during formal verification of Marianna Euler and Norbert Euler, *"On 2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations"* (`arXiv:2406.07425v2`, `DOI: 10.46298/ocnmp.13765`, `main.tex`). Each discrepancy is both refuted by an explicit counterexample and proved in repaired form in the Lean 4 modules.

---

### 1. Subcase 1.3b: Printed exponent $2^{-1/2}$ in logarithmic potentialisation links

- **Source location**: `arXiv:2406.07425v2`, Section 3, Item 1.3b, displayed equations (3.20) and (3.21) (`main.tex`, lines 916 and 920).
- **Printed statements**:
  Between (3.14) / (3.13) and the zero-order potentialisation (3.19),
  $$V_t = \frac{V_{xxx}}{V_{xx}^3} - 3 \cdot 2^{-2/3} \frac{1}{V_{xx}} - 2^{-1/3} x,$$
  the source prints
  $$V_x = 2^{-1/2} \ln(v_x) \quad \text{(line 916)} \qquad \text{and} \qquad V_x = 2^{-1/2} \ln|-u_{xx}| \quad \text{(line 920)}.$$
- **Mathematical discrepancy and counterexamples**:
  With $V_x = c \ln(v_x)$ (or $V_x = c \ln|-u_{xx}|$), matching the $V_{xxx}/V_{xx}^3$ term of (3.19) against $2 v_x^3 v_{xxx} / v_{xx}^3$ in (3.14) (and $u_{xx}^3 / u_{xxx}^2$ in (3.13)) requires $c^3 = 1/2$, i.e., $c = 2^{-1/3}$, not $2^{-1/2}$.
  - `Papers.arxiv_2406_07425.subcase13b_printed_exponent_counterexample` (`Papers/arxiv_2406_07425/ThirdOrderLinks/Subcase13b.lean`): for $v(s) = e^s$ and $V(s) = 2^{-1/2} s^2 / 2$, the relation $V_x(s) = 2^{-1/2} \ln(v_x(s))$ holds for every $s \in \mathbb{R}$, yet at $x = 0$,
    $$D_x\bigl(\mathrm{eval}_3(\Phi_{13b}, V)\bigr)(0) = -2^{-1/3} \ne -2^{-1/2} = 2^{-1/2} \frac{D_x\bigl(\mathrm{eval}_3(\Phi_{13a}, v)\bigr)(0)}{v_x(0)}.$$
  - `Papers.arxiv_2406_07425.subcase13b_printed_exponent_counterexample_from_u` (`Papers/arxiv_2406_07425/ThirdOrderLinks/Subcase13b.lean`): for $u(s) = e^s$ and $V(s) = 2^{-1/2} s^2 / 2$, the relation $V_x(s) = 2^{-1/2} \ln|u_{xx}(s)|$ holds for every $s \in \mathbb{R}$, yet at $x = 0$,
    $$D_x\bigl(\mathrm{eval}_3(\Phi_{13b}, V)\bigr)(0) = -2^{-1/3} \ne -2^{-1/2} = 2^{-1/2} \frac{D_x^2\bigl(\mathrm{eval}_3(\Phi_{13}, u)\bigr)(0)}{u_{xx}(0)}.$$
- **Repaired formalization**:
  Replacing $2^{-1/2}$ with $2^{-1/3}$ yields exact identities linking (3.14) and (3.13) to (3.19):
  - `Papers.arxiv_2406_07425.subcase13b_potentialisation_link_from_v` ($V_x = 2^{-1/3}\ln(v_x)$),
  - `Papers.arxiv_2406_07425.subcase13b_potentialisation_link_from_u` ($V_x = 2^{-1/3}\ln|u_{xx}|$).

---

### 2. Case 2: Printed sign error in the recursion-operator coefficient $G_1$

- **Source location**: `arXiv:2406.07425v2`, Section 3, Case 2, displayed equation (3.35a) (`main.tex`, line 1028).
- **Printed statement**:
  For the second-order equation (3.33) (`\label{vt-2nd-case14}`, $v_t = -1/v_{xx}$, `main.tex` line 1014), the source lists the first-order differential recursion operator $R_{14}[v] = G_1 D_x + G_0$ with
  $$G_1 = -\frac{1}{v_{xx}} \quad \text{(line 1028)}, \qquad G_0 = 0 \quad \text{(line 1030)},$$
  stating that the first hierarchy flow $v_{t_1} = R_{14}[v](v_t)$ is equation (3.31) (`\label{vt-3rd-case14}`, $v_t = v_{xxx}/v_{xx}^3$).
- **Mathematical discrepancy and counterexample**:
  Since $D_x(-1/v_{xx}) = v_{xxx}/v_{xx}^2$, multiplying by $G_1 = -1/v_{xx}$ produces $-v_{xxx}/v_{xx}^3$, which has the opposite sign from (3.31) (while Proposition 2, Case 4 at $F_1 = 1, F_2 = 0, b_1 = b_2 = 0, k_0 = 0$ gives $G_1 = k_1 / v_{xx}$ and requires $k_1 = +1$).
  - `Papers.arxiv_2406_07425.case2_printed_recursionOp_counterexample` (`Papers/arxiv_2406_07425/ThirdOrderLinks/Subcase13cAndCase2.lean`): taking the smooth non-degenerate profile $v(s) = s^3$ at $x = 1$ (so $v_{xx}(1) = 6 \ne 0$ and $v_{xxx}(1) = 6$), `case2RecursionOpPrinted` ($G_1 = -1/v_{xx}, G_0 = 0$) satisfies
    $$R_{14}^{\mathrm{printed}}[v](v_t)(1) = -\frac{1}{36} \ne \frac{1}{36} = \frac{v_{xxx}(1)}{v_{xx}(1)^3}.$$
- **Repaired formalization**:
  Using the positive sign $G_1 = +1/v_{xx}$ (`case2RecursionOpRep`) yields a valid differential recursion operator whose first hierarchy flow matches (3.31) identically:
  - `Papers.arxiv_2406_07425.case2_isDiffRecursionOp_rep`,
  - `Papers.arxiv_2406_07425.case2_hierarchyFlow_one_rep`.

---

### Verification Note on Section 3, Subcase 1.1 (Equations (3.1)–(3.3))

In Section 3 (`arXiv:2406.07425v2`, Subcase 1.1, `main.tex`, lines 739–757), substituting the zero-order potentialisation link (3.3),
$$v_x = -\frac{2}{\lambda_1^2}\sqrt{u_{xx}(\lambda_1 + \lambda_2 u_{xx})},$$
into $1 + \lambda_1^2 \lambda_2 v_x^2$ gives
$$1 + \lambda_1^2 \lambda_2 v_x^2 = \left(\frac{\lambda_1 + 2\lambda_2 u_{xx}}{\lambda_1}\right)^2.$$
Using the principal positive real square root in $(1 + \lambda_1^2 \lambda_2 v_x^2)^{3/2} = \left|\frac{\lambda_1 + 2\lambda_2 u_{xx}}{\lambda_1}\right|^3$ of (3.2) yields the exact compatibility identity $(v_t)_x = -\frac{\lambda_1 + 2\lambda_2 u_{xx}}{\lambda_1^2 \sqrt{u_{xx}(\lambda_1 + \lambda_2 u_{xx})}}(u_{xx})_t$ on the real branch $\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) < 0$ (`Papers.arxiv_2406_07425.subcase11_potentialisation_link`, inhabited at $\lambda_1 = -1, \lambda_2 = 1$ by `subcase11_potentialisation_link_witness`). On the opposite real branch $\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) > 0$, choosing the positive principal fractional power in (3.2) reverses the sign of $v_t$ relative to the negative algebraic square-root branch (`subcase11_potentialisation_link_pos_branch`, confirmed by `subcase11_printed_pos_branch_counterexample` at $\lambda_1 = \lambda_2 = 1$). Because fractional powers $(\cdot)^{3/2}$ in algebraic PDE links implicitly encode branch choice rather than an arithmetic typo, this is recorded as a branch verification note rather than a typographical erratum.

---

### Verification Note on Section 4, Equation (4.6) (Not an Erratum)

In Section 4 (`main.tex`, lines 1108–1111), the multi-potentialisation relation (4.6),
$$\frac{v_{xx}}{v_x} = \frac{3}{2} \frac{u_{xxx}}{u_{xx}},$$
links $u_t = -u_{xx}^3/u_{xxx}^2$ (3.13) to the specialized third-order equation $v_{t_1} = \frac{27}{4} \frac{v_x^3 v_{xxx}}{v_{xx}^3} - \frac{27}{4} \frac{v_x^2}{v_{xx}}$ (4.5): integrating once in $x$ after substituting $v_{xx}/v_x = \frac{3}{2} u_{xxx}/u_{xx}$ fixes a constant time-gauge offset $\frac{3}{2}$ (`sec4_multiPotentialisation_link`), and one further spatial differentiation eliminates that constant identically (`sec4_multiPotentialisation_link_deriv`). Thus (4.6) holds exactly as stated.
