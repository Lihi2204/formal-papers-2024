# Constructions of Self-Orthogonal and LCD Subspace Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dean Crnković, Keita Ishizuka, Hadi Kharaghani, Sho Suda, and Andrea Švob,
*Constructions of self-orthogonal and LCD subspace codes* (`arXiv:2407.05695`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Constructions of self-orthogonal and LCD subspace codes*
- **Author(s)**: Dean Crnković, Keita Ishizuka, Hadi Kharaghani, Sho Suda, Andrea Švob
- **Copyright**: Copyright © 2026 Dean Crnković, Keita Ishizuka, Hadi Kharaghani, Sho Suda, Andrea Švob (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.05695v1 (`arXiv:2407.05695v1`); DOI: https://doi.org/10.1016/j.disc.2026.115066; Discrete Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, theorems, lemmas, propositions, corollaries, and
examples in the compiled LaTeX source `code.tex` (the uncompiled
orphan file `dezagraph.tex` is excluded). All proofs rely strictly on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms.

Where the compiled source states a claim requiring a sharpened hypothesis or corrected wording,
both a compiling counterexample to the literal statement and the repaired theorem are formalized
and documented in [Formalization Notes](#formalization-notes). Minor notational misprints in the source examples are
handled directly on their mathematically intended objects: Example 5 uses `I_m ⊗ J_n` (the source
writes `I_m ⊗ J_m` on an `mn × mn` matrix), Example 8 uses `λ` (the source prints `λ₁, λ₂`), and
Example 11 uses the actual intersection numbers of the 8-class Bush-type Hadamard scheme (the
source prints the first eigenmatrix in place of `B₁` and a `6 × 6` matrix in place of `B₄`).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv-2407.05695.lean`](Papers/arxiv_2407_05695/) | Umbrella export | Imports all modules below |
| [`Defs.lean`](Papers/arxiv_2407_05695/Defs.lean) | Section 2 (Definitions 1–2, eq. (2), generator-matrix criteria) | `injectionDist`, `subspaceCodeDual`, `IsSelfOrthogonalSubspaceCode`, `IsLCDSubspaceCode`, `isSelfOrthogonalSubspaceCode_range_generatedBy_iff`, `isLCDSubspaceCode_range_generatedBy_of_det_ne_zero`, `rowSpaceCode`, `augmentedRowSpaceCode` |
| [`MatrixConstructions.lean`](Papers/arxiv_2407_05695/MatrixConstructions.lean) | Section 3 (Theorem 1, Examples 1–5, Tables 1–4) | `theorem_1_selfOrthogonal`, `theorem_1_lcd`, `theorem_1_nonvacuous_witness`, `IsQuasiUnbiasedWeighing.param_eq`, `example_1_mquwm_{selfOrthogonal,lcd}`, `example_2_unbiasedOD_four_squares`, `not_exists_four_pos_squares_two`, `example_{3,4,5}_*`, `table_{1,2,3,4}_divisibility` |
| [`EquitableQuotients.lean`](Papers/arxiv_2407_05695/EquitableQuotients.lean) | Section 3 (Theorem 2, Examples 7–9) | `charMat`, `isEquitablePartition_iff_mul_charMat`, `theorem_2_literal_counterexample`, `theorem_2_selfOrthogonal`, `theorem_2_lcd`, `theorem_2_nonvacuous_witness`, `example_7_*`, `example_8_*`, `example_9_*` |
| [`AssociationSchemeExamples.lean`](Papers/arxiv_2407_05695/AssociationSchemeExamples.lean) | Section 3 (Corollary 1, Examples 10–12) | `assocIntAdj`, `corollary_1_assocScheme_selfOrthogonal`, `IsBushTypeHadamard`, `IsBushTypeHadamard.{row,col}_sum_eq`, `example_10_bush_5class_selfOrthogonal`, `example_11_bush_8class_selfOrthogonal`, `example_12_hadamard_4class_selfOrthogonal` |
| [`DezaShift.lean`](Papers/arxiv_2407_05695/DezaShift.lean) | Appendix A (Lemma 1, Kronecker shift/back-identity algebra) | `shiftMat`, `backIdMat`, `lemma_UR_conj`, `lemma_UR_symm`, `kronShift`, `kronBackId` |
| [`DezaAuxiliary.lean`](Papers/arxiv_2407_05695/DezaAuxiliary.lean) | Appendix A (`C_{a,α}`, `D_{a,α}`, `P_a`, `N_α`, Lemma 2) | `matC`, `matD`, `matP`, `matN`, `lemma_CD_transpose_C`, `lemma_CD_transpose_D`, `lemma_CD_mul`, `lemma_CD_sum_alpha`, `lemma_CD_sum_D`, `lemma_CD_sum_P_mul_P`, `coordwise_matC_mul_counterexample` |
| [`DezaGraphs.lean`](Papers/arxiv_2407_05695/DezaGraphs.lean) | Appendix A (Theorem 3, Proposition 1) & Section 3 (Example 6) | `dezaGraph`, `theorem_3_isDezaGraphWith`, `theorem_3_decomposition`, `theorem_3_not_complete_graph_decomp`, `theorem_3_not_pairwise_isomorphic`, `proposition_1_commute_iff`, `example_6_deza_{digraph,graph}_{selfOrthogonal,lcd}` |

## Formalization Notes

All line references below refer to the compiled LaTeX source
`code.tex` of Dean Crnković, Keita Ishizuka, Hadi Kharaghani,
Sho Suda, and Andrea Švob, *Constructions of self-orthogonal and LCD subspace codes*
(`arXiv:2407.05695`, DOI: `10.1016/j.disc.2026.115066`).

### 1. Theorem 2 (lines 346 and 355–371): Commutation of `C Cᵀ` with `M_iᵀ`

- **Compiled source claim**: Theorem 2 assumes only that `Π` is an equitable partition of
  `S = {M_1, ..., M_m}` with `t` cells of equal length `n / t` (i.e., `M_i C = C M'_i`), and the
  preceding derivation (line 346) asserts that `C Cᵀ` commutes with each `M_iᵀ`.
- **Counterexample**: For non-symmetric matrices, row-equitability with equal cell sizes does not
  imply that `C Cᵀ` commutes with `M_iᵀ`, and both conclusions of Theorem 2 can fail. In
  `EquitableQuotients.lean`, `theorem_2_literal_counterexample` exhibits the `4 × 4` integer matrix
  `M = [[1, 0, 1, -1], [1, 0, 1, -1], [0, 0, 0, 0], [0, 0, 0, 0]]` with the equal-cell-size
  partition `Π = {{0, 1}, {2, 3}}` (`t = 2`, cell length `2`) and quotient `M' = [[1, 0], [0, 0]]`
  over `F_3` (`p = 3`). Here `3` divides every entry of `M Mᵀ`, yet `M'` reduces to a nonzero
  matrix over `F_3` whose row space is neither self-orthogonal nor does `[M' | α I_2]` yield an
  LCD subspace code.
- **Repair**: Add the commutation condition `C Cᵀ M_iᵀ = M_iᵀ C Cᵀ` (equivalently, `Π` is also
  equitable for `M_iᵀ`), proved in `theorem_2_quotient_mul_transpose_dvd`,
  `theorem_2_selfOrthogonal`, and `theorem_2_lcd`. As proved in `EquitableQuotients.lean`, this
  condition holds automatically for symmetric matrices (`charMat_mul_transpose_comm_of_isSymm`),
  equal-length automorphism orbit partitions (`charMat_mul_transpose_comm_of_orbit_action`), and
  commutative association schemes (`Corollary 1`), so Examples 7, 8, 10, 11, 12 and Corollary 1
  require no additional assumption.

### 2. Appendix A (`C_{a,α}`, `D_{a,α}`, and Lemma 2, lines 848–865 and 901–917)

- **Compiled source claim**: In lines 854 and 863, `C_{a,α}` and `D_{a,α}` are written with
  coordinatewise exponents `a_i c_i + α_i` (`i = 1, ..., m`) after identifying the additive group
  of `F_q` with `F_p^m`. In addition, Lemma 2(4) (line 914) places `\otimes_{i=1}^m` outside
  `J_q - I_q + U^{α_i}`.
- **Counterexample**: When `m ≥ 2`, coordinatewise multiplication `a_i c_i` has zero divisors in
  `F_p^m`, so Lemma 2(2) fails for distinct `a, b ∈ F_q`. In `DezaAuxiliary.lean`,
  `coordwise_matC_mul_counterexample` shows that for `q = 4` (`p = 2, m = 2`), `a = (1, 0)`, and
  `b = (0, 0)` (`a ≠ b`), the `(0, 0)` entry of `C_{a,0}^{\text{coord}} C_{b,0}^{\text{coord}}` is
  `2 ≠ 1 = (J_{16})_{0,0}`.
- **Repair**: Replace coordinatewise `a_i c_i + α_i` by the `F_p`-coordinates `(a c + α)_i` of
  field multiplication `a c + α` in `F_q` (`matC` and `matD` in `DezaAuxiliary.lean`), and write
  Lemma 2(4) as
  `∑_{a ∈ F_q ∪ {y}} D_{a,α} = q I_q ⊗ U^α + (J_q - I_q + U^α) ⊗ J_q`
  (matching the proof in lines 992–994). All five parts of Lemma 2 then hold for every finite field
  `F_q` (`lemma_CD_transpose_C`, `lemma_CD_transpose_D`, `lemma_CD_mul`, `lemma_CD_sum_alpha`,
  `lemma_CD_sum_D`, `lemma_CD_sum_P_mul_P`).

### 3. Appendix A, Theorem 3 (lines 844 and 1011–1041): Graph Decomposition and Isomorphism

- **Compiled source claim**: The second sentence of Theorem 3 (and line 844) states that
  `N_0, N_1, ..., N_{q-1}` decompose the complete graph `K_{q^2(2q+3)}` into `q - 1` disjoint Deza
  graphs, each isomorphic to `D`.
- **Counterexamples**:
  1. There are `q = |F_q|` graphs `N_α` (`α ∈ F_q`), not `q - 1`, and as shown by line 1039
     (`∑_{α ∈ F_q} N_α + I_{2q+3} ⊗ J_{q^2} = J_{q^2(2q+3)}`), their sum omits all intra-block
     edges `I_{2q+3} ⊗ (J_{q^2} - I_{q^2})`, so `∑_{α ∈ F_q} N_α ≠ J_{q^2(2q+3)} - I_{q^2(2q+3)}`
     (`theorem_3_not_complete_graph_decomp` in `DezaGraphs.lean`).
  2. The graphs `N_α` are not pairwise isomorphic in general: for `q = 2` (`p = 2, m = 1`, order
     `28`), `theorem_3_not_pairwise_isomorphic` in `DezaGraphs.lean` proves
     `IsEmpty (dezaGraph ... 0 ≃g dezaGraph ... 1)` via `tr(N_0^7) ≡ 2 ≠ 1 ≡ tr(N_1^7) (mod 3)`.
- **Repair**: Each `N_α` (`α ∈ F_q`) is the adjacency matrix of a Deza graph with parameters
  `(q^2(2q+3), 2q(q+1), 3q, 2q)` (`theorem_3_isDezaGraphWith`), and the `q` edge-disjoint Deza
  graphs `{N_α | α ∈ F_q}` decompose the complete `(2q + 3)`-partite graph with parts of size `q^2`
  (`theorem_3_sum_matN`, `theorem_3_decomposition`, `theorem_3_disjoint_edges`,
  `theorem_3_complete_multipartite_iff`).

### 4. Section 3, Example 2 (line 242): Positive vs. Nonnegative Four-Square Decomposition

- **Compiled source claim**: Line 242 states that by Lagrange's four-square theorem, for any prime
  `p` there exist *positive* integers `n_1, ..., n_4` with `p = n_1^2 + n_2^2 + n_3^2 + n_4^2`.
- **Counterexample**: `not_exists_four_pos_squares_two` in `MatrixConstructions.lean` proves that
  `p = 2` has no representation as a sum of four positive squares (and similarly for `p = 3, 5`).
- **Repair**: Lagrange's four-square theorem provides *nonnegative* integers `n_1, ..., n_4` with
  `n_1^2 + n_2^2 + n_3^2 + n_4^2 = p`, which suffices without change for substituting into the
  unbiased orthogonal design (`example_2_unbiasedOD_four_squares`).

### 5. Section 3, Example 3, Table 2 (lines 259 and 266): Parity Condition for `2 ∣ σ, τ`

- **Compiled source claim**: Example 3 and Table 2 list the parameter family
  `(v, k, λ, σ, τ) = (4n^2, 2n^2 - n, n^2 - n, n^2 - n/2, n^2 - 3n/2)` with `p = 2` dividing
  `k, λ, σ, τ` without stating a congruence condition on `n`.
- **Counterexample**: For odd `n`, `n/2` is not an integer; for even `n` with `4 ∤ n`, both `σ`
  and `τ` are odd. In `MatrixConstructions.lean`, `table_2_not_dvd_two_at_two` verifies at `n = 2`
  (corresponding to the `(16, 6, 2)` linked system of symmetric designs) that `σ = 4 - 1 = 3` and
  `τ = 4 - 3 = 1` are not divisible by `2`.
- **Repair**: For even `n`, all four parameters `k, λ, σ, τ` are divisible by `2` if and only if
  `4 ∣ n` (`table_2_divisibility` and `table_2_divisibility_iff` in `MatrixConstructions.lean`).
