# Formalization of *You Wouldn't Permutahedron* (`arXiv:2407.10891`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Astra Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`).
All definitions, theorems, worked examples, coherence computations, and appendix calculus
derivations from the compiled paper are formalized in `namespace Papers.arxiv_2407_10891`
under standard Lean axioms (zero `sorry`s, zero external axioms or megatheorems).

## Source & Attribution

- **Title**: *You Wouldn't Permutahedron*
- **Author(s)**: Astra Kolomatskaia
- **Copyright**: Copyright © 2024 Astra Kolomatskaia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10891 (`arXiv:2407.10891v2`); arXiv math.CT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2407.10891` (submitted 2024-07-15; compiled source
  `main.tex`, including Figure 1 `\label{fig:net}` at lines
  465–560 and the inline Prelude diagram `permute_adj.png` at line 346).
- **Canonical shared carriers**:
  - `TauCeti.MoorePath` (`TauCeti.Topology.PathSpace.Moore`), homeomorphically bridged to
    cubical Moore paths via `MooreCubePath.moorePathHomeomorph`.
  - `BooleanChain.IsOrderedPartition` (`PaperLib.Combinatorics.Enumerative.BooleanChainSum`),
    backing permutahedron facets `PermFacet n`.
  - `Equiv.Perm (Fin n)` and compact-open mapping spaces `C(·, ·)` from `Mathlib`.
- **Source divergences**: One verified misprinted base path in equation `\label{eq:dep-assoc}`
  (`main.tex`, line 675: `a A B C` instead of `a B C D`), with counterexamples and sharp repair
  documented in [Formalization Notes](#formalization-notes).
- **External Racket repository note**: The appendix links to an external GitHub repository with
  Racket code generating permutahedron coherences up to the 9-permutahedron. The Lean 4
  formalization implements the complete Displayed Type Theory term calculus, normalization,
  display, and décalage rules from the appendix directly in Lean 4 (`DttCalculus.lean`,
  `DttVerification.lean`), proves exact correspondence between `X₀`–`X₄` and the explicit
  coherence types `(Perm X μ)₀`–`(Perm X μ)₄` printed in the paper, and develops the general
  all-orders framework for every dimension `n : ℕ` (`FacetPasting.lean`, `AllOrdersPerm.lean`,
  `PermSST.lean`).

## Module Map

All modules are re-exported by `Papers/arxiv_2407_10891.lean`.

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `MooreInterval.lean` | Interlude (`main.tex`:565–615) | `MooreInterval`, `MooreCube`, `MooreInterval.zero`, `MooreInterval.last`, `MooreInterval.inl`, `MooreInterval.inr`, `MooreInterval.castHomeomorph` |
| `MooreCubePath.lean` | Interlude (`main.tex`:565–615) | `MooreCubePath`, `MooreCubePath.comp`, `MooreCubePath.comp_assoc_apply`, `MooreCubePath.symm`, `MooreCubePath.map`, `MooreCubePath.moorePathHomeomorph`, `IsStrictlyAssociativeMul` |
| `MoorePathP.lean` | Interlude (`main.tex`:565–615) | `HasAmbientSpace`, `MoorePathP`, `MoorePathP.comp`, `MoorePathP.compOver`, strict associativity and whiskering distributivity |
| `PreludeSST.lean` | Prelude (`main.tex`:264–352) | `IndexedSST3`, `coskeletal`, `singularSST3`, `singularSST3_A₃_nonempty_distinct`, `FaceCoherenceSystem`, `hexagonTopPath`, `hexagonBotPath`, `coskeletalHexagonCoherence` |
| `PermFacet.lean` | Part I (`main.tex`:358–450) | `permEncodingEquiv`, `PermFacet` (over `BooleanChain.IsOrderedPartition`), `PermFacet.leftCount`, `PermFacet.activeWidth`, `PermFacet.region`, `PermFacet.closedRegion`, `PermFacet.Refines` |
| `Combinatorics.lean` | Part I (`main.tex`:380–455) | `enclosingFacet`, `existsUnique_permFacet_mem` (Part I Theorem, `main.tex`:410–412), `PermFacet.restrictToBlock`, `PermFacet.blockLocalPoint`, `blockLocalPoint_mem_restrictToBlock` |
| `CombinatoricsExamples.lean` | Part I & Fig. 1 (`main.tex`:390–560) | `examplePerm5`, `facet5_BD_C_AE`, `facet5_BC_ADE`, Idea point `(1, 1.7, 2, 0.5) → [AE][BCD]`, exhaustive verification of all 14 2-cells / 36 1-cells / 24 0-cells / 1 top cell of Figure 1 (`fig:net`), tatami vs. `2×3` guillotine-cut proofs |
| `PermCoherence.lean` | Part II (`main.tex`:625–718) | `Perm0`, `Perm1`, `mulDeriv`, `mulDeriv_assoc`, `Perm2Gen`, `Perm2`, `Perm3Gen`, `Perm3` |
| `PermFive.lean` | Part II (`main.tex`:719–764) | `continuous_eval_perm2Gen`, `perm3GenHalf_assoc_apply` (higher dependent associativity of `μ''`), `Perm4` |
| `PermWitnesses.lean` | Part II (`main.tex`:661–684) | `WeakAssociator`, `WeakPathExpr`, `weakMulDeriv`, `weakMulDerivExpr`, `WeakDepAssoc`, `weakDepAssocLHSExpr`, `weakDepAssocRHSExpr`, `weakDepAssocTopExpr`, `weakDepAssocBotExpr`, `weakDepAssoc_boundary_count`, `depAssoc_printed_base_ne`, `depAssoc_printed_base_ne_leftProj`, `commPerm1`–`commPerm4`, `commWeakDepAssoc`, `leftProjMul`, `leftProjPerm1`–`leftProjPerm4`, `leftProjWeakDepAssoc` |
| `DttCalculus.lean` | Appendix (`main.tex`:787–1150) | `DttExpr`, `rename`, `subst`, `shift`, `evens`, `display`, `decalage`, `eval`, `NormRel`, `normFuel_sound`, `NormRel.deterministic`, `ItrRel`, `XnRel` |
| `DttVerification.lean` | Appendix (`main.tex`:1150–1215) | `xnRel_zero`–`xnRel_four` matching `Perm0`–`Perm4`, `HasPermPathTowerShape`, `display_pathP_eta` |
| `FacetPasting.lean` | Interlude & Finale (`main.tex`:568–614, 752–766) | `mulList`, `mulList_append`, `mulList_flatten`, `mulList_perm`, `mulFinset`, `mulList_mulFinset_blocks`, `restrictTuple`, `facetEval`, `facetEval_eq_of_refines` |
| `AllOrdersPerm.lean` | Prelude & Finale (`main.tex`:351–352, 752–766) | `InfinitelyCoherentComm`, `InfinitelyCoherentComm.toPerm1`, `InfinitelyCoherentComm.toPerm2`, `commInfinitelyCoherentComm`, `leftProjEval`, `leftProjInfinitelyCoherentComm`, `leftProjInfinitelyCoherentComm_nonconst` |
| `PermSST.lean` | Part II Finale (`main.tex`:766) | `PermSimplex`, `PermSimplex.face`, `PermSimplex.face_comp_eq`, `PermSimplex.proj`, `PermSimplex.proj_face`, `PermSSTSection`, `infinitelyCoherentCommEquivSection`, `commPermSSTSection`, `leftProjPermSSTSection` |

## Formalization Notes

This document records verified mathematical discrepancies in the compiled source
`main.tex` of Astra Kolomatskaia, *You Wouldn't Permutahedron*
(`arXiv:2407.10891`, submitted 2024-07-15), together with formal counterexamples and sharp repairs
proved under standard Lean axioms in `Papers/arxiv_2407_10891/`.

### 1. Misprinted base path in the dependent associator equation `\label{eq:dep-assoc}`

* **Location**: `main.tex`, line 675, equation `(\dagger)`, in Part II (*Type Theory*).
* **Printed statement**: Under a weak associator `a : (x y z : X) → Path X (μ x (μ y z)) (μ (μ x y) z)`
  and five-factor dependent multiplication `μ'` (line 669), the type of the dependent associator
  `a' B AB C AC D AD` is printed as:
  ```
  PathP (λ i. X' (a A B C i))
        (μ' B AB (μ C D) (μ' C AC D AD))
        (μ' (μ B C) (μ' B AB C AC) D AD)
  ```
  where `X' Y := Path X (μ A Y) (μ Y A)`.
* **Discrepancy**: The left-hand endpoint `μ' B AB (μ C D) (μ' C AC D AD)` is a path between
  `μ A (μ B (μ C D))` and `μ (μ B (μ C D)) A`, so it lies in the fiber `X' (μ B (μ C D))`.
  The right-hand endpoint `μ' (μ B C) (μ' B AB C AC) D AD` lies in the fiber
  `X' (μ (μ B C) D)`. The printed base path `a A B C` runs from `μ A (μ B C)` to
  `μ (μ A B) C`, so its endpoints do not match the fiber basepoints of the two endpoints in
  general.
* **Formal counterexamples** (in `Papers/arxiv_2407_10891/PermWitnesses.lean`, proved under
  standard Lean axioms):
  * `Papers.arxiv_2407_10891.depAssoc_printed_base_ne`: on `(ℝ, +)` with the canonical strict
    associator `W = WeakAssociator.ofStrict (· + ·)` and `(A, B, C, D) = (1, 0, 0, 0)`,
    `W.assoc 1 0 0 0 ≠ 0 + (0 + 0)` and `W.assoc 1 0 0 1 ≠ (0 + 0) + 0`.
  * `Papers.arxiv_2407_10891.depAssoc_printed_base_ne_leftProj`: on the non-commutative
    strictly associative topological semigroup `(ℝ, fun x _ ↦ x)` with `(A, B, C, D) = (1, 0, 0, 0)`,
    the printed base path again has both endpoints equal to `1 ≠ 0`.
* **Sharp repair**: Replace the base path `a A B C` with `a B C D`, whose endpoints are
  `μ B (μ C D)` and `μ (μ B C) D`, matching the fiber basepoints of both endpoints identically.
  This is formalized as `Papers.arxiv_2407_10891.WeakDepAssoc` in
  `Papers/arxiv_2407_10891/PermWitnesses.lean`, with the 14-associator boundary count
  (`main.tex`, line 682) proved in `weakDepAssoc_boundary_count` over the syntactic path algebra
  `WeakPathExpr` (`6 + 6 + 1 + 1 = 14` across the four rectangle boundary expressions
  `weakDepAssocLHSExpr`, `weakDepAssocRHSExpr`, `weakDepAssocTopExpr`, `weakDepAssocBotExpr`,
  shown via `weakDepAssocLHSExpr_eval_eq`, `weakDepAssocRHSExpr_eval_eq`,
  `weakDepAssocTopExpr_eval_eq`, and `weakDepAssocBotExpr_eval_eq` to evaluate to the four edges
  of any `p : WeakDepAssoc W A B AB C AC D AD`) and genuine inhabitants constructed in
  `commWeakDepAssoc` (for every commutative topological semigroup) and `leftProjWeakDepAssoc`
  (for the non-commutative semigroup `(ℝ, leftProjMul)`).

*(Note: line 757 of `main.tex` also prints `μ' B C` in place of `μ B C` inside the first
argument of the right-hand side of the unexpanded strict dependent associativity display, and
immediately expands it correctly as `μ (μ B C)` on line 762; this purely typographical slip
does not affect the mathematical statement formalized in `mulDeriv_assoc`.)*
