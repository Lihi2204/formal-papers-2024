# Formalization of *Optimization of the Context-Free Language Reachability Matrix-Based Algorithm* (`arXiv:2401.11029`)

This directory contains a Lean 4 (`v4.36.0`) formalization of the mathematical definitions,
matrix-based Context-Free Language Reachability (CFL-r) algorithm, algebraic optimization
equivalences, and Context-Free Grammar (CFG) to Weak Chomsky Normal Form (WCNF) transformations
from Ilia Muravev's preprint `arXiv:2401.11029`.

Every mathematical result in this formalization is proved unconditionally under standard Lean
axioms using canonical upstream carriers: Mathlib's `ContextFreeGrammar`, `ContextFreeRule`, and
`Matrix`, together with Cslib's `Cslib.LTS` (labeled transition systems for edge-labeled directed
graphs) and `CslibFrontier`'s derivation lemmas. Empirical timing and memory measurements in
Section 4 and Appendix A (`Table 1`, `Table 2`, `Table 3`) are hardware benchmarks rather than
mathematical theorems and are therefore outside the formal proof scope.

## Source & Attribution

- **Title**: *Optimization of the Context-Free Language Reachability Matrix-Based Algorithm*
- **Author(s)**: Ilia Muravev
- **Copyright**: Copyright © 2023–2024 Ilia Muravev (`\copyrightyear{2023}` in `main.tex`)
- **Source**: https://arxiv.org/abs/2401.11029 (`arXiv:2401.11029`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2401_11029` and are re-exported by
`Papers/arxiv_2401_11029.lean`:

- **`Papers/arxiv_2401_11029/Defs.lean`**:
  - Definition 1 (`main.tex:84-85`): `IsWCNFRule`, `IsWCNF`, and recursive derivation decomposition
    `IsWCNF.derives_terminal_iff`.
  - Definition 2 (`main.tex:87-89`): reachability semiring multiplication `reachMul`, GraphBLAS
    semiring distributivity and zero-absorption laws (`reachMul_union_left`,
    `reachMul_union_right`, `reachMul_empty_left`, `reachMul_empty_right`), and Footnote 1
    (`main.tex:88`) counterexamples showing `R_{Gr}` is neither associative
    (`exists_reachMul_not_assoc`) nor unital (`exists_reachMul_no_identity`) in general.
  - Matrix operations (`matEmpty`, `matUnion`, `matDiff`, `matSub`, `reachMatMul`) and exact
    CFL-reachability specification `cflReachable` over `Cslib.LTS`.
- **`Papers/arxiv_2401_11029/DerivationInduction.lean`**:
  - Structural induction and rule-introduction principles (`RhsHolds`, `languageFrom_induction`,
    `mem_languageFrom_of_rule`, `mem_languageFrom_{nil,terminal,unary,binary}`) over terminal-word
    derivations `w ∈ languageFrom g A` for arbitrary Mathlib `ContextFreeGrammar`s.
- **`Papers/arxiv_2401_11029/MatrixAlgorithm.lean`**:
  - Algorithm 1 (`main.tex:91-109`): literal initialization `initMatrixLit`, repaired
    `ε`-aware initialization `initMatrix`, closure step `closureStep`, iterates `closureIter`,
    and monotone limit `closureLimit`.
  - Soundness and completeness for all WCNF grammars (`matrix_cflr_correct`), finite-graph
    termination within `|V|² · |P|` iterations (`exists_closureIter_fixed`,
    `matrix_cflr_terminates_correct`), exactness of literal Algorithm 1 on `ε`-free grammars
    (`literal_algorithm1_correct_of_no_epsilon`), counterexample for literal Algorithm 1 with
    `ε`-productions (`literal_algorithm1_incomplete_with_epsilon`), and non-degenerate 3-vertex
    witness (`matrix_cflr_nonvacuity_witness`).
- **`Papers/arxiv_2401_11029/Optimizations.lean`**:
  - Optimization 1 (`main.tex:115`): delta semi-naive iteration `deltaStep` / `deltaIter`,
    decomposition identity `delta_mul_decomposition`, exact iteration-by-iteration equivalence
    `deltaIter_snd_eq_closureIter`, stopping characterization `delta_empty_iff_fixed`, and
    end-to-end correctness `delta_cflr_correct`.
  - Optimization 2 (`main.tex:116`): active nonterminal sets `leftActiveNT` / `rightActiveNT`,
    projection invariances `reachMatMul_filterNT_left` / `reachMatMul_filterNT_right`, filtered
    delta equivalence `deltaStepFiltered_eq_deltaStep` / `deltaFilteredIter_snd_eq_closureIter`,
    and row-by-row / column-by-column sparse Boolean multiplication equivalences
    `rowByRowMul_eq_boolMatMul` / `colByColMul_eq_boolMatMul`.
  - Optimization 3 (`main.tex:117-118`): nonzero count `nnz`, bucket union `bucketUnion`,
    literal and strict geometric bucket invariants `BucketInvLit` / `BucketInvStrict`, merge
    reduction `mergeStep`, strict cardinality decrease `mergeStep_card_lt`, exact union
    preservation `bucketUnion_mergeStep`, termination of merge closure
    (`exists_bucketMerge_lit`, `exists_bucketMerge_strict`), exponential `nnz` lower bound
    `bucket_card_exponential_bound`, distributivity over `reachMatMul`
    (`reachMatMul_bucketUnion_left`, `reachMatMul_bucketUnion_right`), and non-degenerate witness
    `optimization3_nonvacuity_witness`.
  - Optimization 4 (`main.tex:119`): Boolean matrix multiplication `boolMatMul`, horizontal /
    vertical / diagonal block matrices `horizBlock` / `vertBlock` / `diagBlock`, block-matrix
    compression theorems (`boolMatMul_horizBlock`, `boolMatMul_vertBlock`,
    `boolMatMul_horizBlock_vertBlock`, `boolMatMul_diagBlock`), and slice correspondence
    `mem_reachMatMul_iff_exists_boolMatMul`.
- **`Papers/arxiv_2401_11029/GrammarEquivOpt5.lean`**:
  - Optimization 5 (`main.tex:120, 236`) and Appendix B Figures 1–2 (`main.tex:256-319`):
    - FSJPT (`fig:cfg:fsjpt` ↔ `fig:wcnf:fsjpt`): `fsjptWcnfGrammar_isWCNF`,
      `fsjpt_language_PT_eq`, `fsjpt_language_FT_eq`, `fsjpt_cflr_equiv`.
    - FICA (`fig:cfg:fica` ↔ `fig:wcnf:fica` and Footnote 5 `main.tex:120`):
      `ficaWcnfGrammar_isWCNF`, `fica_language_M_eq`, `fica_cflr_equiv`, and
      `ficaWcnf_no_value_alias_nonterminal` proving no nonterminal of the transformed FICA grammar
      generates the value-alias language `V`.
- **`Papers/arxiv_2401_11029/GrammarEquivBench.lean`**:
  - Appendix B Figures 3–4 (`main.tex:321-376`):
    - FSCA (`fig:cfg:fsca` ↔ `fig:wcnf:fsca`): `fscaStrictWcnfGrammar_isWCNF`,
      `fsca_language_M_eq`, `fsca_language_V_eq`, `fsca_language_A_eq`, `fsca_language_ABar_eq`,
      `fsca_cflr_equiv`.
    - CSCVF (`fig:cfg:cscvf` ↔ `fig:wcnf:cscvf`): `cscvfWcnfGrammar_isWCNF`, `cscvf_language_eq`,
      `cscvf_cflr_equiv`.

## Formalization Notes

1. **Diagonal `ε`-initialization in Algorithm 1 (`main.tex:95-107`, `arXiv:2401.11029`)**:
   Definition 1 (`main.tex:84-85`) permits `ε`-productions `A → ε` in WCNF grammars, and
   Algorithm 1 (`main.tex:95`) specifies the output as
   `M_{ij} = { x ∈ N | ∃ path from i to j derivable from x }`. However, the pseudocode in
   `main.tex:99-102` initializes `M` only from graph edges `(i, x, j) ∈ E` and omits the diagonal
   `ε`-initialization `M_{ii} ← M_{ii} ∪ { A | (A → ε) ∈ P }` present in Azimov and Grigorev's
   original algorithm.
   - `Papers.arxiv_2401_11029.literal_algorithm1_incomplete_with_epsilon` gives a compiling
     counterexample on a 2-vertex directed graph with edge `0 → 1` and WCNF grammar
     `S → A B, A → (), B → ε`, where `S` derives the edge label from `0` to `1` yet never enters
     the closure of `initMatrixLit`.
   - `Papers.arxiv_2401_11029.literal_algorithm1_correct_of_no_epsilon` proves that the literal
     initialization is exact for every `ε`-free WCNF grammar.
   - `Papers.arxiv_2401_11029.matrix_cflr_correct` and `matrix_cflr_terminates_correct` prove
     that adding the diagonal initialization (`initMatrix`) yields exact CFL-reachability for every
     WCNF grammar (with or without `ε`-productions).

2. **Pre-terminal lifting and Figure 3(b) unit rule (`main.tex:256-376`, `arXiv:2401.11029`)**:
   In the Appendix B WCNF displays (Figures 1(b), 2(b), 3(b), and 4(b)), terminals appear directly
   in binary rules such as `PT → assign PT` or `AR_i → A ret_i`, following the standard matrix
   CFL-r convention of lifting each terminal `t ∈ Σ` to a dedicated pre-terminal nonterminal
   `term t → t`. Our WCNF definitions incorporate these pre-terminals explicitly so that
   `fsjptWcnfGrammar`, `ficaWcnfGrammar`, `fscaStrictWcnfGrammar`, and `cscvfWcnfGrammar` satisfy
   `IsWCNF` literally. In addition, Figure 3(b) (`fig:wcnf:fsca`, `main.tex:340`) retains the unit
   production `V → M`, which lies outside Definition 1 (`main.tex:84-85`); we formalize both the
   literal Figure 3(b) grammar (`fscaWcnfGrammar`) and the unit-free strict WCNF variant
   (`fscaStrictWcnfGrammar`, replacing `V → M` with `V → DV d`) and prove that all three FSCA
   grammars generate identical languages (`fsca_language_M_eq`, `fsca_language_V_eq`,
   `fsca_language_A_eq`, `fsca_language_ABar_eq`).

3. **Strict vs. literal `nnz` bucket invariant in Optimization 3 (`main.tex:117-118`,
   `arXiv:2401.11029`)**:
   Optimization 3 writes `∀ A, B ∈ M̃, nnz(A) < nnz(B) → b · nnz(A) < nnz(B)` (`BucketInvLit`),
   whose merge procedure terminates and preserves `⋃ M̃` (`exists_bucketMerge_lit`). To also obtain
   a logarithmic upper bound on `|M̃|` in terms of `nnz(⋃ M̃)`, distinct matrices of equal `nnz`
   must also be merged (`BucketInvStrict`), for which `exists_bucketMerge_strict` and
   `bucket_card_exponential_bound` prove termination, union preservation, and
   `b ^ (|M̃| - 1) ≤ nnz(⋃ M̃)`.
