# Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear) Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, symmetry detection graph (SDG) constructions,
matrix and lexicographic symmetry-handling methods, and structured optimization models from
`arXiv:2405.08379v1`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing
Christopher Hojny, *"Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
Programming"*, `arXiv:2405.08379v1` (`preprint_reflection_symmetries.tex`).
Each item below affects a compiled mathematical claim under the paper's stated assumptions and is
accompanied by a compiling counterexample and an amended statement in
`namespace Papers.arxiv_2405_08379`.

### 1. Integrality Preservation under Variable-Type Invariance (Section 4)

- **Source location**: Section 4 (lines 1170–1188), used in Theorem 4.2 and Proposition 4.3 of
  `arXiv:2405.08379v1`.
- **Note**: For `i ∈ [n]` with bounds `ℓ_i, u_i ∈ ℝ ∪ {±∞}` and reflection center
  `ξ_i`, the relative variable types `t(x_i)` and `t(x_{-i})` record the shifted interval bounds
  `(ℓ_i - ξ_i, u_i - ξ_i)` (or `(ξ_i - u_i, ξ_i - ℓ_i)`) together with membership in the integer
  index set `ℐ`. When `i ∈ ℐ` has non-integral finite bounds, `t(x_i) = t(x_{-i})` ensures box-bound
  invariance under `x_i ↦ 2 ξ_i - x_i` (`2 ξ_i = ℓ_i + u_i`), but `2 ξ_i` need not be an integer,
  so reflecting an integer feasible point can leave `ℤ`. For example, a single integer variable
  `x_1 ∈ [0, 1/2] ∩ ℤ` has center `ξ_1 = 1/4` and identical reflected variable types
  `t(x_1) = t(x_{-1})`, yet `x_1 = 0` maps to `2 ξ_1 - 0 = 1/2 ∉ ℤ`.
- **Counterexample and formalization**: `counterexample_varType_eq_without_intBounds`
  (`Papers/arxiv_2405_08379/VarTypes.lean`) proves this counterexample on `MINLP 1 1`. Adding the
  integral-bound condition `MINLP.IntegralBoundsOnIntVars` (matching mixed-integer bound tightening
  after presolving in Section 7.1, line 2850) yields integrality invariance in
  `MINLP.intVars_reflAction_iff_of_intBounds`, `isSDGCore_of_varColorCompatible`, `thm_buildSDG`,
  and `prop_basicSDG`.

### 2. Alignment-Aware Signed Constraint Compatibility in Theorem 4.2 (Section 4)

- **Source location**: Section 4 (lines 1203–1206 and Theorem 4.2, lines 1208–1260; cf. Section 5.1,
  Principle (P3) and Remark 5.1, lines 2014–2065) of `arXiv:2405.08379v1`.
- **Note**: Lines 1203–1206 define two single-constraint SDGs `G_k` and `G_{k'}`
  to be constraint compatible if they are not color-preserving isomorphic or `g_k(x) = g_{k'}(π(x))`
  for some unsigned permutation `π ∈ S_n` (`ArePaperConstraintCompatible`), without tying the
  color-preserving isomorphism `φ : G_k ≃ G_{k'}` to the signed permutation `γ ∈ S_n^±` induced on
  the distinguished variable nodes `v^k_i` (`i ∈ [±n]`).
  1. On the continuous two-variable linear program `min {0 : x_0 ≤ 0, x_1 ≤ 0, x ∈ [-1, 1]^2}`,
     there exist connected, strongly anchored, variable-color compatible single-constraint SDGs
     `G_0, G_1` with reflected-only variable edges satisfying `ArePaperConstraintCompatible`
     (via `π = swap 0 1`), yet `G_0` and `G_1` are isomorphic via the signed variable map
     `(0 ↦ -1, 1 ↦ -0)`, so the glued graph `buildSDG` admits a color-preserving automorphism
     mapping the feasible point `(-1, -1)` to the infeasible point `(1, 1)`.
  2. Conversely, on `min {0 : x_0 ≤ 0, -x_1 ≤ 0, x ∈ [-1, 1]^2}`, the natural star-graph SDGs for
     `g_0(x) = x_0` and `g_1(x) = -x_1` are color-preserving isomorphic and their glued graph
     `buildSDG` satisfies `IsSDGCore`, even though no unsigned permutation `π ∈ S_n` satisfies
     `g_0(x) = g_1(π(x))` for all `x`.
- **Counterexample and formalization**: `counterexample_thm_buildSDG_literal` and
  `counterexample_paperConstraintCompatible_signed_constraints`
  (`Papers/arxiv_2405_08379/SDGDiscrepancies.lean`) formalize both examples. `GluedSDG.lean`
  introduces `AreSignedConstraintCompatible` (requiring `g_{k'}(γ(x)) ≤ 0 ↔ g_k(x) ≤ 0` whenever a
  color-preserving isomorphism `G_k ≃ G_{k'}` acts on distinguished variable nodes by `γ ∈ S_n^±`),
  under which `thm_buildSDG`, `thm_buildSDG_connected`, `prop_basicSDG`, and `sumExprSDG` hold.

### 3. Combining Column-Reflection Handling with Column-Lexicographic Sorting (Sections 6.3, 6.4, and 7.2)

- **Source location**: Section 6.3 (Proposition 6.1, lines 2659–2675), Section 6.4 (lines 2712–2714),
  and Section 7.2 (setting `sym6`, lines 3221–3232) of `arXiv:2405.08379v1`.
- **Note**: For a variable matrix `M ∈ ℝ^{p × q}` admitting row permutations,
  column permutations, and individual column reflections around `0`, Section 6.4 (lines 2712–2714)
  states that row-symmetry handling can be replaced by Proposition 6.1 (recursive upper-half column
  restrictions `M_{i,j} ≥ ξ_j` on `i ∈ [n_j]` together with blockwise lexicographic row sorting on
  `[1, n_q]` and `[n_j + 1, n_{j-1}]` for `j ∈ [q]`, clarifying the printed index `j ∈ [q] ∪ {0}`
  in lines 2672–2673) while retaining lexicographic column sorting, and Section 7.2 (`sym6`,
  line 3231) combines `sym1` (`M_{1,1} ≥ ... ≥ M_{1,q}`) with `sym5` (`M_{i,j} ≥ 0` for `j ∈ [q]`,
  `i ∈ [n_j]`). For `M = [[-1, 1, 2], [2, 1, -1], [-1, -2, -1]] ∈ ℝ^{3 × 3}`, every element of the
  `(S_3 × S_3) ⋉ (ℤ/2ℤ)^3` orbit has a unique row containing entries of magnitude `2` in two
  columns; placing that row first to sort columns lexicographically (`[2, 1, ±1]`) forces the two
  remaining column-1 entries to equal `-1`, violating `M'_{2,1} ≥ 0` (`n_1 = ⌈3/2⌉ = 2`), whereas
  placing both `+1` entries of another column in rows 1 and 2 makes `M'_{1,1} = 1 < 2 = |M'_{1,j}|`,
  violating `M'_{1,1} ≥ M'_{1,2} ≥ M'_{1,3}` and `ColsLexSorted`.
- **Counterexample and formalization**:
  `not_exists_satisfiesColReflHandling_and_colsLexSorted_counterexampleMat3` and
  `not_exists_colRefl_and_firstRow_sorted_counterexampleMat3`
  (`Papers/arxiv_2405_08379/ColumnReflections.lean`) together with
  `not_exists_symSetting6_counterexampleMat3`
  (`Papers/arxiv_2405_08379/StructuredPackingModels.lean`) establish this `3 × 3` counterexample.
   Proposition 6.1 without column permutations is proved in `prop_handlerefl`, and the valid
  combined normal form under simultaneous row permutations, column permutations, and column
  reflections (`RowsLexSorted`, `ColsLexSorted`, and `c ≤ M' 0 j` across the entire first row,
  corresponding to `sym3`) is proved in `exists_rowPerm_colPerm_colRefl_sorted_firstRow_nonneg` and
  `exists_rowPerm_colPerm_colRefl_symSetting3`.

## Source & Attribution

- **Title**: *Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear) Programming*
- **Author(s)**: Christopher Hojny
- **Copyright**: Copyright © 2024 Christopher Hojny (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08379 (`arXiv:2405.08379v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live inside `namespace Papers.arxiv_2405_08379` and are re-exported by `Papers/arxiv_2405_08379.lean`.
- **Canonical carriers**: Built on `SignedPerm n` (`PaperLib.Combinatorics.SignedPermutation.Basic`), `SimpleGraph V`, `SimpleGraph.Walk`, `SimpleGraph.Connected`, and `G ≃g G` (`Mathlib.Combinatorics.SimpleGraph`), `Matrix (Fin p) (Fin q) ℝ` (`Mathlib.LinearAlgebra.Matrix.Defs`), `WithBot ℝ` and `WithTop ℝ` (`Mathlib.Order.WithBot`), `Lex` (`Mathlib.Order.PiLex`), `Subgroup`, and `MulAction`.
- **Mathematical vs. empirical boundary**: Formalizes the mathematical definitions, lemmas, propositions, theorems, remarks, concrete illustrative programs, and structured application formulations across Sections 1–7.2 of `arXiv:2405.08379v1`. Solver timing tables, benchmark instance statistics, C array layout discussions, and SCIP callback listings in Section 5.3, Section 7.1, Section 7.3, Appendix A, and Appendix B are computational and software-engineering material outside theorem-proving scope. Statement discrepancies noted during formalization (with compiling counterexamples and amended formulations) are recorded in `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Mathematical Content |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 1–2, 4 | Signed variable indices `SignedIdx n`, sign-commuting bijection equivalence `equivSignedBijection` for `SignedPerm n`, `MINLP` and `epigraphMINLP`, reflection centers `MINLP.centeredSet` / `MINLP.center`, `reflAction` (Definition 2.2), reflection symmetry subgroups (Definition 2.3), and the left `MulAction` of `SignedPerm n` on `Fin n → ℝ` via Equations (1)–(2) (Lemma 2.4). |
| `VarTypes.lean` | Section 4 | Extended-real bound shifts on `WithBot ℝ` and `WithTop ℝ`, relative variable types `VarType` / `MINLP.varType`, invariance of linear objectives, box bounds, and integer-variable constraints (`MINLP.IntegralBoundsOnIntVars`), counterexample `counterexample_varType_eq_without_intBounds`, and shifted MINLP symmetry witness. |
| `ColoredGraphSDG.lean` | Sections 3, 4, 5.1, 5.3 | `ColoredGraph`, `ColoredGraphIso`, `ColoredGraphAut`, edge-subdivision post-processing `ColoredGraph.subdivideEdges` and group isomorphism `ColoredGraph.subdivideEdgesAutMulEquiv`, abstract SDGs `IsSDGCore` and `IsConnectedSDG` (Definition 4.1), induced homomorphisms `inducedSignedPermHom` / `autToSymmetryHom`, `IsVarColorCompatible`, `HasOnlyReflectedVarEdges` (`(P1)`), `IsAnchored`, and `IsStronglyAnchored`. |
| `GluedSDG.lean` | Sections 4, 5.1 | Alignment-aware signed constraint compatibility `AreSignedConstraintCompatible` (`(P3)`, Remark 5.1), glued graph `buildSDG`, soundness theorem `thm_buildSDG`, and connected gluing theorem `thm_buildSDG_connected` (Theorem 4.2). |
| `SDGDiscrepancies.lean` | Sections 4, 5.1 | Unsigned constraint-compatibility predicate `ArePaperConstraintCompatible`, counterexamples `counterexample_thm_buildSDG_literal` and `counterexample_paperConstraintCompatible_signed_constraints`, and non-degenerate shifted mixed-integer witness `exists_connected_buildSDG_nontrivial_shifted`. |
| `ExpressionTreeSDG.lean` | Sections 3, 4.1 | Raw and domain-centered preprocessed commutative and ordered expression trees (`RawExprTree`, `PreprocTree`, `OrdPreprocTree`, `preprocess`, `evalComm_preprocess`), derived graphs `exprTreeSDG` and `orderedExprTreeSDG`, Proposition 4.3 (`prop_basicSDG`, `prop_basicSDG_buildSDG`, `prop_basicSDG_buildSDG_connected`), and Remark 4.4 (`prop_basicSDG_ordered`, `prop_basicSDG_ordered_buildSDG`). |
| `EnhancedSDG.lean` | Sections 4.1–4.2 | Basic vs. enhanced symmetry detection on Equation (4) (`fig5BasicSDG_inducedSignedPerm_iff` vs. `sdgExampleEnhancedSDG_inducedSignedPerm_iff`, Figures 5–6) and enhanced SDG gadgets for linear sums (`sumExprSDG`), squared differences (`sqDiffSDG`), bilinear products (`bilinearProdSDG`), and univariate even functions (`evenFuncSDG`). |
| `MatrixSymmetries.lean` | Sections 6, 6.1–6.2, 6.4 | Matrix actions `rowPermAction`, `colPermAction`, and `colReflAction`, pairwise commutation laws, lexicographic order `LexGe` / `LexGt`, and simultaneous row/column sorting `exists_rowPerm_colPerm_rowsLexSorted_colsLexSorted`. |
| `ColumnReflections.lean` | Sections 6.3–6.4, 7.2 | Recursive ceiling-halving block sizes `reflBlockSize`, column-reflection handling `SatisfiesColReflHandling` and Proposition 6.1 (`prop_handlerefl`, `prop_handlerefl_two`), `3 × 3` counterexample `counterexampleMat3` refuting simultaneous Proposition 6.1 and column-lexicographic sorting (`sym6`), and sharp combined normal form `exists_rowPerm_colPerm_colRefl_sorted_firstRow_nonneg`. |
| `LexicographicReduction.lean` | Section 6.5 | Full-variable reflection `fullReflection`, Equation (5) (`sum_fullRefl_ge_iff`, `exists_fullRefl_sum_ge`), `n ≥ 3` vs. `n ≤ 2` comparison with lexicographic order, and generalized linear-time lexicographic bound reduction (`lexReduction`, `lexReduction_sound`, `lexReduction_infeasible`). |
| `DiskPackingExamples.lean` | Sections 1–3, 4.1, 6 | Rectangular-box disk packing (`boxDiskPackingMINLP`, `shiftedDiskPackingMINLP`, Examples 1.1 and 2.1), MILP formulation symmetries (`milpMINLP_isPermSymmetry_of_formulationSymmetry`), Equation (3) (`illustrMILP`), SAT reflection (`satClauseMINLP`), and Equation (4) (`sdgExampleMINLP_isReflectionSymmetry_iff`). |
| `StructuredPackingModels.lean` | Sections 6.3, 7.2 | Matrix-plus-scalar `MINLP` bridge, `ℓ₁`-ball geometric packing (`geomPackingMINLP`), kissing number (`kissingNumberMINLP`), and the `sym1`–`sym6` symmetry-handling hierarchy (`SymSetting1`–`SymSetting6`). |
| `EnergyAndMaxCutModels.lean` | Sections 5.2, 6.3, 6.5, 7.2 | Spherical energy minimization (`energyMinMINLP`, `energyMinMINLP_three_two_obj_ge`, `energyMinMINLP_three_two_exists_feasible`), maximum-cut (`maxCutMINLP`, `maxCut_exists_refl_sum_ge`), and maximum-weight stable set (`stableSetMINLP`) models and their symmetry groups. |
