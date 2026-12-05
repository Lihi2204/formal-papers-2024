# Efficient compilation of expressive problem space specifications to neural network solvers

Lean 4 formalization of Matthew L. Daggitt, Wen Kokke, and Robert Atkey,
*Efficient compilation of expressive problem space specifications to neural network solvers* (`arXiv:2402.01353v1`).

All definitions, theorems, and proofs live inside `namespace Papers.arxiv_2402_01353` and compile
with zero `sorry`s strictly under standard Lean axioms.

## Source & Attribution

- **Title**: *Efficient compilation of expressive problem space specifications to neural network solvers*
- **Author(s)**: Matthew L. Daggitt, Wen Kokke, Robert Atkey
- **Copyright**: Copyright © 2024 Matthew L. Daggitt, Wen Kokke, Robert Atkey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01353 (`arXiv:2402.01353v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper presents a complete compilation algorithm that translates expressive problem-space
neural network specifications written in the Vehicle DSL into low-level embedding-space VNN-LIB
queries suitable for neural network verifiers. This formalization models the full pipeline end to
end and proves soundness and equisatisfiability for every stage:

1. **Source & Target Languages (Section 2, Figures 1–2):** Well-typed computational fragment of
   Vehicle (`Syntax.lean`) with denotational semantics, and the target linear-assertion query
   language together with Figure 1 VNN-LIB syntax and satisfiability (`Query.lean`).
2. **Blocking Theory (Section 3.3, Lemmas 1–2):** Structural characterization of blocked
   expressions (`Blocking.lean`), including complete proofs of Lemma 1 (Blocked vectors and
   indices) and Lemma 2 (Non-compilable booleans), plus non-vacuity and sharpness witnesses.
3. **Evaluation, Unblocking & Negation Elimination (Sections 3.1–3.2, 3.4–3.7, 3.10):**
   Context management (`Context.lean`), normal-form evaluation (`Eval.lean`), `if`-lifting,
   network-application elimination, vector-variable unblocking, and negation elimination
   (`Unblocking.lean`).
4. **Constraint Collection & Variable Elimination (Sections 3.8, 3.10):** Linear constraint
   extraction (`Constraints.lean`), Gaussian substitution, and Fourier-Motzkin elimination over
   mixed strict/non-strict inequalities (`Elimination.lean`, reusing
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin.exists_smul_add_le_iff`).
5. **Assertion & Property Compilation (Sections 3.8–3.9):** Compilation of scalar and vector
   assertions (`Assertions.lean`) and top-level boolean properties (`Compiler.lean`), culminating
   in `compileProperty_sound`.
6. **Post-Processing & Paper Specifications (Section 3.11, Section 2.3):** Lowering vector
   equalities to scalar assertions and translating into Figure 1 VNN-LIB queries with two-way
   equisatisfiability (`PostProcessing.lean`), semantic network-application deduplication,
   verified encodings of Examples 4–9 and the autonomous braking specification, and an end-to-end
   VNN-LIB pipeline witness (`Examples.lean`).

## Module Structure

- [Papers/arxiv_2402_01353.lean](Papers/arxiv_2402_01353/): Umbrella module re-exporting all 12
  submodules.
- [Papers/arxiv_2402_01353/Syntax.lean](Papers/arxiv_2402_01353/Syntax.lean): Figure 2 Vehicle syntax (`Ty`, `Expr`, `Value`), typing judgments,
  denotational semantics, head reduction, and context definitions.
- [Papers/arxiv_2402_01353/Blocking.lean](Papers/arxiv_2402_01353/Blocking.lean): `IsCompilable`, `IsBlockedBy`, Lemma 1, Lemma 2, and blocking
  witnesses.
- [Papers/arxiv_2402_01353/Query.lean](Papers/arxiv_2402_01353/Query.lean): `LinearExpr`, `Assertion`, `Tree`, `Query`, `QuerySet`, `Property`,
  `MaybeTrivial`, and Figure 1 `VnnQuery` / `VnnQuery.Satisfiable`.
- [Papers/arxiv_2402_01353/Constraints.lean](Papers/arxiv_2402_01353/Constraints.lean): `ConstrainedQuery`, `findConstraintsReal`,
  `findConstraintsVec`, scoping, and semantic equivalence.
- [Papers/arxiv_2402_01353/Elimination.lean](Papers/arxiv_2402_01353/Elimination.lean): Gaussian elimination, Fourier-Motzkin elimination,
  `solveRealVariable`, `solveRealVariables`, and `solveVectorVariable`.
- [Papers/arxiv_2402_01353/Context.lean](Papers/arxiv_2402_01353/Context.lean): Context extensions (`CtxExt`), coherence (`CtxCoherent`),
  valuation restriction/weakening, and `TransformSound`.
- [Papers/arxiv_2402_01353/Eval.lean](Papers/arxiv_2402_01353/Eval.lean): Normal-form evaluator (`evalExpr`, `applyVal`, `evalMap`, `evalFold`)
  and soundness (`evalExpr_sound`).
- [Papers/arxiv_2402_01353/Unblocking.lean](Papers/arxiv_2402_01353/Unblocking.lean): `liftIf`, `elimNetworkApplication`, `elimVectorVariable`,
  `unblock`, `tryUnblockBool`, `eliminateNotEqual`, `eliminateVectorNotEqual`, `eliminateIf`,
  and `eliminateNot` (literal disproof + repaired soundness).
- [Papers/arxiv_2402_01353/Assertions.lean](Papers/arxiv_2402_01353/Assertions.lean): `Ctx.CompilerInv`, `compileRealExpr`, `compileEq`,
  `compileIneq`, `compileVecExpr`, and `compileVecEq`.
- [Papers/arxiv_2402_01353/Compiler.lean](Papers/arxiv_2402_01353/Compiler.lean): `compileIndexList`, `compileQueries`, `compilePropertyVal`,
  `compileProperty`, and `compileProperty_sound`.
- [Papers/arxiv_2402_01353/PostProcessing.lean](Papers/arxiv_2402_01353/PostProcessing.lean): `lowerVectorEqualities`, `toVnnQuery`, and
  `toVnnQuery_satisfiable_iff`.
- [Papers/arxiv_2402_01353/Examples.lean](Papers/arxiv_2402_01353/Examples.lean): `dedupNetworkAppQuery`, `dedupNetworkApp_equisat`, paper
  Examples 4–9 and braking specification, and `end_to_end_vnn_pipeline_witness`.

## Formalization Mapping

All declarations below are in `namespace Papers.arxiv_2402_01353`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Figure 1 (`main.tex:569-584`): VNN-LIB query syntax & semantics | `VnnVar`, `VnnRel`, `VnnAssertion`, `VnnQuery`, `VnnQuery.eval`, `VnnQuery.Satisfiable` (`Query.lean`) |
| Figure 2 (`main.tex:597-647`): Vehicle DSL syntax, typing & semantics | `Ty`, `Expr`, `Value`, `TypingExpr`, `TypingValue`, `denoteExpr`, `denoteValue` (`Syntax.lean`) |
| Section 3.1 (`main.tex:729-761`): Variables & compiler context | `Ctx`, `NetworkAppRecord`, `Ctx.WellFormed`, `CtxExt`, `CtxCoherent` (`Syntax.lean`, `Context.lean`) |
| Section 3.2 (`main.tex:763-824`): Normalising Vehicle expressions | `evalExpr`, `evalExpr_sound`, `evalMap_sound`, `evalFold_sound` (`Eval.lean`) |
| Definition (Compilable) (`main.tex:830-832`) | `IsCompilable` (`Blocking.lean`) |
| Definition (Blocked) (`main.tex:835-837`) | `IsBlockedBy`, `IsBlocked` (`Blocking.lean`) |
| Lemma 1 (`main.tex:839-861`): Blocked vectors and indices | `blocked_vectors_and_indices` (`Blocking.lean`) |
| Lemma 2 (`main.tex:863-874`): Non-compilable booleans | `non_compilable_booleans`, `non_compilable_booleans_no_finite_vars`, `nonvacuity_blocking_lemmas` (`Blocking.lean`) |
| Section 3.4 (`main.tex:883-892`): Handling blocking `If`s | `liftIf`, `liftIf_sound` (`Unblocking.lean`) |
| Section 3.5 (`main.tex:894-909`): Handling blocking `NetworkApplication`s | `elimNetworkApplication`, `elimNetworkApplication_sound` (`Unblocking.lean`) |
| Section 3.6 (`main.tex:911-940`): Handling blocking `Var` of type `Vector` | `elimVectorVariable`, `elimVectorVariable_sound` (`Unblocking.lean`) |
| Section 3.7 (`main.tex:942-996`): Unblocking | `unblock`, `unblock_sound`, `tryUnblockBool`, `tryUnblockBool_equisat` (`Unblocking.lean`) |
| Section 3.8 (`main.tex:998-1029`): Queries & assertion compilation | `compileRealExpr_sound`, `compileEq_sound`, `compileIneq_sound`, `compileVecExpr_sound`, `compileVecEq_sound` (`Assertions.lean`); `compileQueries_sound` (`Compiler.lean`) |
| Section 3.9 (`main.tex:1031-1110`): Compiling properties | `Property.Scoped`, `Property.eval`, `compilePropertyVal_sound`, `compileProperty_sound` (`Compiler.lean`) |
| Section 3.10 (`main.tex:1112-1145`): Elimination of `!=`, `If`, `Not` | `eliminateNotEqual_sound`, `eliminateVectorNotEqual_sound`, `eliminateIf_sound`, `eliminateNot_sound` (`Unblocking.lean`) |
| Section 3.10 (`main.tex:1146-1252`): Variable elimination (Gaussian & Fourier-Motzkin) | `findConstraintsReal_eval_iff`, `findConstraintsVec_eval_iff` (`Constraints.lean`); `substRealQuery_equisat`, `substVecQuery_equisat`, `fourierMotzkinElimination_equisat`, `solveRealVariable_equisat`, `solveRealVariables_equisat`, `solveVectorVariable_equisat` (`Elimination.lean`) |
| Section 3.11 (`main.tex:1254-1267`): Post-processing (vector lowering, VNN-LIB translation, deduplication) | `lowerVectorEqualities_eval_iff`, `toVnnQuery_satisfiable_iff` (`PostProcessing.lean`); `dedupNetworkApp_equisat` (`Examples.lean`) |
| Section 1 & Section 2.3 (`main.tex:544-546, 692-719, 1027, 1264`): Paper examples | `brakingSpec_typed`, `example4_typed`–`example9_typed`, `example5_nonvacuous`, `example8_nonvacuous`, `end_to_end_vnn_pipeline_witness` (`Examples.lean`) |

## Formalization Notes

- **Negation elimination catch-all clause (`eliminateNot`, Section 3.10, `main.tex:1144`,
  `arXiv:2402.01353v1`):** In the source presentation of `eliminateNot`, the catch-all arm for
  non-compilable boolean expressions calls `tryUnblockBool expr eliminateNot IMPOSSIBLE`. Because
  `tryUnblockBool` conjoins the writer-emitted network-application input equalities `eqs` onto the
  unblocked expression *before* invoking its continuation, passing `eliminateNot` directly as that
  continuation causes De Morgan's law (`And x y -> Or (eliminateNot x) (eliminateNot y)`) to
  negate the fresh network-input binding equalities into disjunctive disequalities. On a concrete
  well-typed closed instance (`f([x]) = [1]` and
  `e = fold (\a r -> a >= 0 and r) true (f [0])`), the true denotation of `Not e` is `False`, yet
  the literal catch-all clause produces a satisfiable formula in the extended coherent context;
  this is formalized under standard Lean axioms in
  `Papers.arxiv_2402_01353.eliminateNotLiteral_unsound_counterexample`. The sharp repair keeps
  the emitted equalities outside the recursive negation, returning
  `conjoinValues (eliminateNot unblocked) eqs`, which is proved equisatisfiable for all well-typed
  boolean values in `Papers.arxiv_2402_01353.eliminateNot_sound` and verified on the exact
  counterexample in `Papers.arxiv_2402_01353.eliminateNot_counterexample_repaired`. All
  downstream compiler passes (`compileQueries_sound`, `compileProperty_sound`) use this repaired
  `eliminateNot`.

## Upstream Reuse

- **`CslibFrontier`:** `Elimination.lean` directly imports and reuses
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.FourierMotzkin.exists_smul_add_le_iff` (via
  `fourierMotzkin_nonstrict_cslib_bridge`) to bridge non-strict Fourier-Motzkin elimination into
  the paper's mixed strict/non-strict real-constraint solver.
- **`Mathlib`:** Reuses `Finsupp` for sparse linear expressions and VNN-LIB assertions, `Fin`
  tuple/fold operations (`Fin.cons`, `Fin.foldr`), `Function.update`, `List.Nodup`, and standard
  ordered-ring / linear-arithmetic lemmas.
