# Partially Rigid Motions in the $n$-Body Problem (`arXiv:2407.17812v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers and labels refer to the staged compiled LaTeX source
`Unhinged8.tex` (`arXiv:2407.17812v1`). Every discrepancy below is a
localized typographical slip in Section 4 that leaves the paper's mathematical theorems intact once
corrected.

### 1. Index typo in entry $a_{22}$ of the normalized $5 \times 4$ matrix (Section 4, line 455)

- **Source statement**: In the display defining the entries of the $5 \times 4$ matrix $A$ for
  $\ddot{g}_{12}, \ddot{g}_{13}, \ddot{g}_{14}, \ddot{g}_{23}, \ddot{g}_{24}$ (rows 1–5,
  0-indexed `0..4`), the diagonal entry $a_{22}$ (row 2, $\ddot{g}_{13}$, column 2, $\rho_{13}$) is
  printed as
  $$a_{22} = m_1(1 - k_{23}^3) + k_{14}^3 - x^3.$$
- **Discrepancy and counterexample**: Direct expansion of Eq. (6) on $e_{13}$ under the
  normalizations $m_4 = 1$, $k_{12} = 1$, and $g_{12} = g_{13} = g_{14} = g_{23} = g_{24} = 0$
  yields $m_2(1 - k_{23}^3) + k_{14}^3 - x^3$ instead of $m_1(1 - k_{23}^3) + k_{14}^3 - x^3$.
  With $m = (1, 2, 1, 1)$ and an explicit collision-free configuration in $\mathbb{R}^3$ satisfying
  $\|q_0 - q_1\| = 1$, $g_{ij} = 0$, $\rho_{02} = -2$, and $k_{23}^3 \ne 1$, the true
  right-hand side `coordGDdotRHS m q v 0 2` differs strictly from twice the printed row-2 formula
  (`Papers.arxiv_2407_17812.errata_fourBody_a22_counterexample` in `FourBodyAlgebra.lean`).
- **Formalization**: `Papers.arxiv_2407_17812.fourBodySysMatrix` uses $a_{22} = m_2(1 - k_{23}^3) +
  k_{14}^3 - x^3$, which agrees identically with `coordGDdotRHS`
  (`Papers.arxiv_2407_17812.coordGDdotRHS_fourBody_eq_fourBodySysMatrix`), and the remainder of
  Section 4's elimination and Gröbner-basis factorization uses this corrected entry.

### 2. Step-1 row indices for eliminating $(\rho_{13}, \rho_{23})$ (Section 4, lines 479–482)

- **Source statement**: Step 1 states: *"For step 1, use the equations
  $\ddot{g}_{13} = \ddot{g}_{23} = 0$ whose coefficients are in rows 2 and 4 of $A$. If
  $x \ne k_{13}$ and $x \ne k_{23}$ then since these variables are real, the leading coefficients
  are nonzero and we can solve uniquely for $\rho_{13}, \rho_{23}$."* Step 2 then states that it
  eliminates $\rho_{13}, \rho_{23}$ from the remaining equations
  $\ddot{g}_{12} = \ddot{g}_{14} = \ddot{g}_{24} = 0$.
- **Discrepancy and counterexample**: In the matrix $A$ (`Unhinged8.tex:443-449`), rows 2 and 4
  ($\ddot{g}_{13}$ and $\ddot{g}_{23}$, 0-indexed rows 1 and 3) couple $\rho_{13}$ and $\rho_{23}$
  through both off-diagonal and diagonal entries and do not have leading pivots $m_3(x^3 -
  k_{13}^3)$ and $m_3(x^3 - k_{23}^3)$. With $m = (1, 1, 1, 1)$ and the genuine collision-free
  planar configuration $q = [(-1/2, 0), (1/2, 0), (0, -1/6), (0, 2/3)]$ in $\mathbb{R}^2$
  (`EuclideanSpace ℝ (Fin 2)`), one has $\|q_0 - q_1\| = 1$,
  $\|q_0 - q_2\|^2 = \|q_1 - q_2\|^2 = 10/36$ ($k_{13} = k_{23} = \sqrt{18/5}$), and
  $\|q_0 - q_3\| = \|q_1 - q_3\| = \|q_2 - q_3\| = 5/6$
  ($k_{14} = k_{24} = x = 6/5 \ne k_{13}, k_{23}$), so the $2 \times 2$ submatrix of 0-indexed
  rows 1 and 3 in columns $(\rho_{13}, \rho_{23})$ has determinant $0$, whereas rows 3 and 5
  ($\ddot{g}_{14}$ and $\ddot{g}_{24}$, 0-indexed rows 2 and 4) are diagonal in
  $(\rho_{13}, \rho_{23})$ with pivots $m_3(x^3 - k_{13}^3)$ and $m_3(x^3 - k_{23}^3)$ and
  determinant $(x^3 - k_{23}^3)^2 \ne 0$
  (`Papers.arxiv_2407_17812.errata_fourBody_rows24_singular_counterexample`).
- **Formalization**: `Papers.arxiv_2407_17812.fourBody_elim_rho13_rho23` and
  `eval_fourBodyPolys_eq_zero` solve 0-indexed rows 2 and 4 ($\ddot{g}_{14} = \ddot{g}_{24} = 0$) for
  $\rho_{13}, \rho_{23}$ and eliminate them from the remaining three equations
  $\ddot{g}_{12} = \ddot{g}_{13} = \ddot{g}_{23} = 0$.

### 3. Recap typo $5x^3 = 2$ for the $k_{ij} = 1$ case (Section 4, line 488)

- **Source statement**: After proving $x^3 = 4$ when all $k_{ij} = 1$ at `Unhinged8.tex:470`, the
  summary sentence at `Unhinged8.tex:488` writes: *"We have already seen that in that case we must
  have $5x^3 = 2$."* (Later, `Unhinged8.tex:500` again states $x^3 = 4$.)
- **Discrepancy and counterexample**:
  `Papers.arxiv_2407_17812.errata_fourBody_all_one_five_x3_eq_two_counterexample` explicitly
  constructs a collision-free configuration in $\mathbb{R}^3$ with the five fixed distances equal
  to $1$ and $5x^3 = 2$, while proving that no $x$ with $5x^3 = 2$ solves the $k_{ij} = 1$ system
  `fourBodySysMatrix 1 1 1 1 1 1 1 x *ᵥ ![ρ12, ρ13, ρ23, 1] = 0`, which holds if and only if
  $x^3 = 4$ (`exists_sol_fourBodySysMatrix_all_one_iff`).
- **Formalization**: Both `fourBody_all_one_eq_four` and `exists_nonzero_poly_constraint_fourBody` use the
  exact constraint $x^3 = 4$.

*(Formalization note on Section 3, `Unhinged8.tex:426-427`: the sentence `"The determinant is"` ends
without a displayed formula before line 428 writes $p = 0$. Since no false equation is printed,
this omission is not a discrepancy; the cleared polynomial is derived directly from
Eq. (7) in `Papers.arxiv_2407_17812.threeBodyDetPoly`.)*

## Source & Attribution

- **Title**: *Partially rigid motions in the n-body problem*
- **Author(s)**: Richard Moeckel
- **Copyright**: Copyright © 2024 Richard Moeckel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17812 (`arXiv:2407.17812v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) all mathematical definitions, lemmas, propositions, algebraic eliminations, and
theorems in Richard Moeckel, *Partially rigid motions in the $n$-body problem* (`arXiv:2407.17812v1`,
`Unhinged8.tex`), built directly on the shared `Dynamics` carriers
in `PaperLib.Dynamics.NBody.*` (`IsCollisionFree`, `IsNewtonianSolutionOn`,
`IsCentralConfigWith`, `IsCentralConfig`, `wintnerConleyMatrix`) and Mathlib's
`EuclideanSpace ℝ (Fin d)` and `Matrix.gram`:

- **Definitions, conjecture, and celestial rigidity problem (Section 1)**:
  - Hinged motions (`IsHingedOn`, `IsHingedSolutionOn`, `isHingedOn_threeBody_iff`), partially
    rigid motions (`IsPartiallyRigidOn`, `IsPartiallyRigidSolutionOn`), and mutual-distance relative
    equilibria (`IsRelativeEquilibriumDistOn`).
  - Moeckel's open conjecture that no positive-mass three-body Newtonian solution is partially rigid
    is represented as a named predicate `PartiallyRigidThreeBodyConjecture` (and dimensionwise
    `PartiallyRigidThreeBodyConjectureIn d`), together with the conditional implication
    `celestialRigidityNumber_three_le_one_of_conjecture`.
  - The celestial rigidity number `celestialRigidityNumber n d` ($\rho(n, d)$) and its defining
    witness property `fixesKDistancesForceRelEq_celestialRigidityNumber`.
  - Note on unproved remark: `Unhinged8.tex:273` mentions in prose that the planar circular
    restricted three-body problem is unhinged while explicitly stating *"But the proof will not be
    given here"*; that unproved remark is outside the proved results of the paper and is not
    formalized as a theorem here.
- **Lagrange–Albouy–Chenciner reduced equations (Section 2)**:
  - Hyperplane $\Delta^* = L^\perp$, canonical symmetric and antisymmetric representatives
    (Lemma 1), Gram matrices $B, C, D, G, R$, standard coordinates
    $(b_{ij}, g_{ij}, d_{ij}, \rho_{ij})$, and force matrix $A(q) = -W(m, q)$ (Eq. (1)) with
    $L^T A = 0$ and $\dot{V} = X A$.
  - Matrix ODEs (Eq. (2)), Proposition 1 (Eq. (3)) for the standard coordinates, balanced
    configurations (Eq. (4)) and inclusion of central configurations, $\dot{r}_{ij} = g_{ij}/r_{ij}$
    (Eq. (5)), second-derivative equation $\ddot{g}_{ij} = \mathrm{coordGDdotRHS}$ (Eq. (6)), and
    polynomial-root constancy on preconnected sets.
- **Three-body unhinged theorem and zero-mass counterexample (Section 3 & Section 1)**:
  - Explicit $2 \times 2$ linear system (Eq. (7)), determinant polynomial
    `threeBodyDetPoly`, and non-existence of positive-mass hinged three-body solutions across all
    ambient dimensions $d$ (`not_isHingedSolutionOn_threeBody`, `fixesKDistancesForceRelEq_three_two`,
    `celestialRigidityNumber_three_le_two`).
  - Explicit zero-mass circular-orbit counterexample (`exists_hingedSolutionOn_zero_mass_threeBody`)
    and positive-mass equilateral relative-equilibrium witness (`exists_positive_mass_relEq_threeBody`).
- **Four-body unhinged theorem and main theorem (Section 4 & Section 1)**:
  - Spatio-temporal-mass scaling reduction (`isNewtonianSolutionOn_rescale`), normalized
    $5 \times 4$ system `fourBodySysMatrix`, equal-distance solvability $x^3 = 4$
    (`exists_sol_fourBodySysMatrix_all_one_iff`), degree-9 elimination polynomials $f_1, f_2, f_3$,
    six-coefficient factorization forcing $k_{ij} = 1$ (`all_k_eq_one_of_six_coeffs_zero`), and
    master polynomial constraint `exists_nonzero_poly_constraint_fourBody_of_g23_ne_zero`.
  - Non-existence of positive-mass hinged four-body solutions (`not_isHingedSolutionOn_fourBody`,
    `fixesKDistancesForceRelEq_four_five`, `celestialRigidityNumber_four_le_five`), combined main
    theorem `th_unhinged` and `th_unhinged_relEq`, Section-4 formalization notes counterexamples, and positive-mass
    rotating regular-tetrahedron witnesses in $\mathbb{R}^4$ (`exists_positive_mass_relEq_fourBody`,
    `exists_fourBody_five_const_hypotheses_witness`).

No external megatheorems are used; all theorems are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`Unhinged8.tex:240-282, 439`) | [`Defs.lean`](Papers/arxiv_2407_17812/Defs.lean) | `IsHingedSolutionOn`, `IsPartiallyRigidSolutionOn`, `PartiallyRigidThreeBodyConjecture`, `celestialRigidityNumber`, `isNewtonianSolutionOn_comp_equiv`, `isNewtonianSolutionOn_rescale` |
| Section 2 (`Unhinged8.tex:287-347, 396`) | [`MatrixReps.lean`](Papers/arxiv_2407_17812/MatrixReps.lean) | `deltaStar`, `existsUnique_symmRep_equivOnDeltaStar`, `existsUnique_skewRep_equivOnDeltaStar`, `gramB`, `gramG`, `gramR`, `albouyChencinerA`, `coordGDdotRHS` |
| Section 2 (`Unhinged8.tex:308-400, 426-429, 500`) | [`ReducedODE.lean`](Papers/arxiv_2407_17812/ReducedODE.lean) | `hasDerivAt_coordB`, `hasDerivAt_coordG`, `hasDerivAt_coordD`, `hasDerivAt_coordRho`, `IsBalancedConfig`, `IsCentralConfig.isBalancedConfig`, `hasDerivAt_dist`, `hasDerivAt_deriv_coordG`, `hasConstantDistanceOn_of_eval_dist_eq_zero`, `hasConstantDistanceOn_of_eval_inv_dist_eq_zero` |
| Section 3 & Section 1 (`Unhinged8.tex:245-248, 405-429`) | [`ThreeBody.lean`](Papers/arxiv_2407_17812/ThreeBody.lean) | `coordGDdotRHS_threeBody_zero_one`, `coordGDdotRHS_threeBody_zero_two`, `threeBodyDetPoly`, `eval_threeBodyDetPoly_eq_zero_of_linRHS`, `not_isHingedSolutionOn_threeBody`, `celestialRigidityNumber_three_le_two`, `exists_hingedSolutionOn_zero_mass_threeBody` |
| Section 4 (`Unhinged8.tex:438-500`) | [`FourBodyAlgebra.lean`](Papers/arxiv_2407_17812/FourBodyAlgebra.lean) | `fourBodySysMatrix`, `coordGDdotRHS_fourBody_eq_fourBodySysMatrix`, `exists_sol_fourBodySysMatrix_all_one_iff`, `eval_fourBodyPolys_eq_zero`, `all_k_eq_one_of_six_coeffs_zero`, `exists_nonzero_poly_constraint_fourBody_of_g23_ne_zero`, `errata_fourBody_a22_counterexample` |
| Section 4 & Section 1 (`Unhinged8.tex:245-247, 438-500`) | [`FourBody.lean`](Papers/arxiv_2407_17812/FourBody.lean) | `hasConstantDistanceOn_of_five_const_fourBody`, `not_isHingedSolutionOn_fourBody`, `fixesKDistancesForceRelEq_four_five`, `celestialRigidityNumber_four_le_five`, `th_unhinged`, `th_unhinged_relEq`, `exists_positive_mass_relEq_fourBody` |
| Umbrella export | [`Papers/arxiv_2407_17812.lean`](Papers/arxiv_2407_17812/) | Re-exports all six submodules |

See `## Formalization Notes` for documented Section-4 typographical discrepancies and repairs.

## Verification

Build and check from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2407_17812
```
