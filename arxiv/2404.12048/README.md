# Symbolic Computation for All the Fun (`arXiv:2404.12048`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Symbolic Computation for All the Fun*
- **Author(s)**: Chad E. Brown, Mikoláš Janota, Mirek Olšák
- **Copyright**: Copyright © 2024 by its authors (Chad E. Brown, Mikoláš Janota, Mirek Olšák). Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.12048 (`arXiv:2404.12048v2`, 9th International Workshop on Satisfiability Checking and Symbolic Computation, SC² 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, verification methods, functional-equation proofs, quantifier-elimination equivalences, and the solved-form postprocessing algorithm from *Symbolic Computation for All the Fun* (`arXiv:2404.12048`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where applicable, quantifier elimination over inlined polynomial templates is formulated directly on the upstream real-arithmetic carrier `Cslib.Logic.RealArithmetic.Formula` (specifically `Formula.solutionSet` and `Formula.existsForallSolutionSet` from `CslibFrontier.Logics.RealArithmetic.Basic`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2404_12048.lean`](Papers/arxiv_2404_12048/) | Umbrella module re-exporting all submodules |
| [`Defs.lean`](Papers/arxiv_2404_12048/Defs.lean) | `find`/`prove`/`check` SMT query decomposition, five polynomial templates (Variant 1 and Variant 2), Variant 1 ↔ Variant 2 equivalences, template hierarchy, soundness of Template-and-QE, Waldmeister ring transfer, and Lazy Verification |
| [`SelectedProblems.lean`](Papers/arxiv_2404_12048/SelectedProblems.lean) | Motivational example (Sections 1–2), Problems U24 (Baltic Way 1998-7), C12 (IMO 1992-2), and U2 (Cauchy equation), plus Table 1(a) template verdicts |
| [`WaldmeisterAndQE.lean`](Papers/arxiv_2404_12048/WaldmeisterAndQE.lean) | Commutative-ring proofs and real characterizations for Problems U25 and U87, QE illustration, explicit `Cslib.Logic.RealArithmetic.Formula` QE and characterizations for U91 (Z3 & Tarski), U3, and C1 (lazy verification), plus Table 1(a) template verdicts |
| [`Postprocessor.lean`](Papers/arxiv_2404_12048/Postprocessor.lean) | Section 3.3 solved-form postprocessor (syntax, partial evaluation, Phase 1 decomposition, Phase 2 Cases 1–4, soundness theorem, worked examples, and explicit failure proofs) |

## Formalized Results

All declarations live in `namespace Papers.arxiv_2404_12048`.

### Sections 1 & 2: Functional Equation Framework and Motivational Example

- **SMT query decomposition** (`main.tex:139-155, 805-806`): `FindQuery`, `ProveFormula`, `ProveUnsat`, `CheckFormula`, `CheckUnsat`, `proveUnsat_iff`, `checkUnsat_iff`, `solution_biconditional_iff_prove_and_check`, and `checkUnsat_of_empty_proposed` (the Section 4 remark on `U79`).
- **Motivational example** (`main.tex:105-118`, eqs. (1)–(2); `main.tex:144, 148, 154`): `motivationalSpec`, `motivational_eq_mul_zero`, `motivational_zero`, `motivational_iff`, `motivational_find_sat`, `motivational_prove_unsat`, `motivational_check_unsat`.

### Section 2.1: Solutions of Selected Problems

- **Problem U24 (Baltic Way 1998-7)** (`main.tex:208-225`): `u24Spec`, `u24_range_add_closed`, `u24_exists_double_quadruple`, `u24_iff`, `u24_all_templates` (Table 1(a), `main.tex:660`).
- **Problem C12 (IMO 1992-2)** (`main.tex:236-258`): `c12Spec`, `c12_comp_self`, `c12_bijective`, `c12_zero`, `c12_involutive`, `c12_strictMono`, `c12_iff`, `c12_templates` (Table 1(a), `main.tex:649`).
- **Problem U2 (Cauchy equation)** (`main.tex:262-284`): `u2Spec`, `additive_zero`, `additive_nat_mul`, `additive_neg`, `additive_int_mul`, `additive_rat_mul`, `u2_iff`, companion `u2MonotoneSpec` / `u2Monotone_iff`, and `u2_templates` (Table 1(a), `main.tex:651`).

### Section 3.1: Polynomial Templates and Verification Soundness

- **Five templates (Variants 1 & 2)** (`main.tex:327-361, 386-393`): `IsConstTemplate`/`V2`, `IsMonomialLinearTemplate`/`V2`, `IsLinearTemplate`/`V2`, `IsMonomialQuadraticTemplate`/`V2`, `IsQuadraticTemplate`/`V2`.
- **Variant 1 ↔ Variant 2 equivalences**: `isConstTemplate_iff_v2`, `isMonomialLinearTemplate_iff_v2`, `isLinearTemplate_iff_v2` (`main.tex:343`), `isMonomialQuadraticTemplate_iff_v2`, `isQuadraticTemplate_imp_v2`, `isQuadraticTemplate_iff_v2` (over any commutative ring with `IsUnit (2 : R)`), `isQuadraticTemplate_iff_v2_real`, and the characteristic-2 sharpness counterexample `exists_quadraticTemplateV2_not_quadraticTemplate_charTwo`.
- **Template hierarchy & method soundness** (`main.tex:305-313, 328-395, 454-463, 599-626`): `IsConstTemplate.toLinear`, `IsMonomialLinearTemplate.toLinear`, `IsLinearTemplate.toQuadratic`, `IsMonomialQuadraticTemplate.toQuadratic`, `template_verification_sound`, `template_and_qe_sound`, `template_and_qe_realArithmetic`, `ring_template_verification_sound`, `lazy_verification_sound`, `lazy_verification_realArithmetic`.

### Section 3.1.1: Waldmeister Commutative-Ring Proofs

- **Problem U25** (`main.tex:409-426`): `u25Spec`, `u25_surjective`, `u25_involutive`, `u25_sq`, `u25_zero`, `u25_add_sq`, `u25_add_one`, `u25_ring_monomialLinear` (Waldmeister's goal `f d = f 1 * d` proved over an arbitrary `CommRing R`), `u25_iff_domain`, `u25_iff`, `u25_real_isMonomialLinear`, `u25_templates` (Table 1(a), `main.tex:661`).
- **Problem U87** (`main.tex:428-437`): `u87Spec`, `u87_zero_zero`, `u87_zero`, `u87_idempotent`, `u87_ring_monomialLinear` (Waldmeister's goal `f d = f 1 * d` proved over an arbitrary `CommRing R`), `u87_iff_domain`, `u87_iff`, `u87_templates` (Table 1(a), `main.tex:680`).

### Sections 3.2 & 3.3.1: Quantifier Elimination and Lazy Verification

- **QE illustration** (`main.tex:443`): `qe_between_iff`.
- **Problem U91** (`main.tex:483-491`): `u91Spec`, `u91_isLinear`, `u91_linear_qe_z3`, `u91_linear_qe_tarski`, `u91InlinedFormula`, `u91Z3Formula`, `u91TarskiFormula`, `u91_inlined_iff`, `u91_qe_z3_realArithmetic`, `u91_qe_tarski_realArithmetic`, `u91_iff`, `u91_templates` (Table 1(a), `main.tex:682`).
- **Problem U3** (`main.tex:494-501`): `u3Spec`, `u3_isLinear`, `u3_linear_qe`, `u3InlinedFormula`, `u3QEFormula`, `u3_inlined_iff`, `u3_qe_realArithmetic`, `u3_iff`, `u3_templates` (Table 1(a), `main.tex:652`).
- **Problem C1 (Lazy Verification)** (`main.tex:610-625`): `c1Spec`, `c1_monomialQuadratic_qe`, `c1InlinedFormula`, `c1QEFormula`, `c1_inlined_iff`, `c1_qe_realArithmetic`, `c1_lazy_prove_unsat`, `c1_iff`, `c1_templates`.

### Section 3.3: Postprocessor to Obtain Solved Forms

- **Data types & semantics** (`main.tex:505-548`): `CoeffTerm` (with bridge `CoeffTerm.ofRealArithmetic` and `CoeffTerm.eval_ofRealArithmetic` from `Cslib.Logic.RealArithmetic.Term`), `EqAtom`, `IneqOp`, `IneqAtom`, `QFFormula`, `AssignmentAtom`, `Assignment`, `SolvedForm`, `lookupAssignment`, `CoeffTerm.evalPartial`, `IneqAtom.evalPartial`, `evalIneqs`.
- **Algorithm & soundness** (`main.tex:510-592`): `trySolveSpecial`, `extractPartnerEq`, `solveEquations` (Cases 1–4), `decompose`, `postprocess`, and full logical equivalence `postprocess_sound`.
- **Worked examples & explicit failures** (`main.tex:486-491, 498-501, 525, 532-534, 575-583, 597, 618`): `postprocess_u91_z3`, `postprocess_u91_tarski`, `postprocess_u3`, `postprocess_c1`, `postprocess_sq_eq_one`, `postprocess_case4_linear_system`, `postprocess_unsat_ineq`, `postprocess_cube_fails` (`c ^ 3 = 1`), `postprocess_two_c_plus_d_fails` (`2 * c + d = 2 ∧ c + d = 1`), and `postprocess_not_fails`.

## Formalization Notes

- **Scope of Section 4 benchmark tables (`main.tex:629-807`)**: Tables 1(a) and 1(b) summarize empirical SMT/ATP runs over 87 external benchmark files hosted in the authors' separate `FuncProbs` repository; only the equations explicitly stated in `main.tex` (Motivational Example, U24, C12, U2, U25, U87, U91, U3, and C1) are formalized, together with every applicable template membership/refutation entry from Table 1(a) and the Section 4 remark on `U79` (`checkUnsat_of_empty_proposed`).
- **Strict monotonicity in Problem U2 (`main.tex:263, 283`)**: The paper states Problem U2 for "increasing" functions and explicitly deduces $c = f(1) > 0$ on `main.tex:283` before dividing by $c$. Accordingly `u2Spec` formalizes "increasing" as `StrictMono f` (yielding $c > 0$ in `u2_iff`), and `u2MonotoneSpec` / `u2Monotone_iff` is additionally provided for non-decreasing (`Monotone f`, $c \ge 0$) solutions.
- **Distinct variables in Postprocessor Case 4 (`main.tex:575-583`)**: In Case 4 (`c + s₁ * d = t` paired with `c + d = t'`), the implementation requires `c ≠ d` so that assigning both `c` and `d` updates two distinct unassigned coefficients and preserves semantic equivalence (`solveEquations_sound`).
