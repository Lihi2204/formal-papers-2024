# Formalization of `arXiv:2403.11825`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Beyond directed hypergraphs: heterogeneous hypergraphs and spectral centralities*  
**Authors**: Gonzalo Contreras-Aso, Regino Criado, Miguel Romance  
**Source**: [arXiv:2403.11825v2](https://arxiv.org/abs/2403.11825)  
**Lean umbrella**: `Papers.arxiv_2403_11825` (`Papers/arxiv_2403_11825.lean`)

## Formalization Notes

The notes below record every formalization note identified in the source paper
(*Beyond directed hypergraphs: heterogeneous hypergraphs and spectral centralities*, Gonzalo
Contreras-Aso, Regino Criado, and Miguel Romance, `arXiv:2403.11825`), following the four-point
formalization notes: (1) exact source location, (2) mathematical counterexample, (3) compiling
Lean 4 disproof satisfying all remaining original hypotheses, and (4) sharp amended Lean
formalization.

---

### Note 1: Exponent and index typo in the componentwise HEC equation

1. **Source location**: `Sections/preliminaries.tex`, line 78,
   eq. (II.4) inside Definition 2.5.
2. **Counterexample**: The displayed componentwise expansion prints
   `λ c_{i_1}^m = ∑_{i_2 … i_m} (T_{i_1 … i_m})^t c_{i_2} … c_{i_k}`, writing exponent `m` on
   `c_{i_1}` and index `i_k` instead of `m - 1` and `i_m`, contradicting both the left-hand
   equation `λ c^{[m-1]} = T^t c … c` on the same line and the rescalability claim on line 64.
   For `m = 3`, the all-ones tensor `T = Hypermatrix.allOnesTensor 3 (Fin 2)` (over `ℝ`) and
   `λ = 4`, the vector `c = ![1, 1]` satisfies both `4 * c_i^2 = (T c^2)_i` and `4 * c_i^3 = (T c^2)_i`, whereas the
   positive rescaling `2 • c` satisfies the homogeneous `H`-eigenproblem `4 * (2 c_i)^2 = 16`
   while failing the literal exponent-`3` equation `4 * (2 c_i)^3 = 32 ≠ 16`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2403_11825.eq_II_4_literal_not_rescalable` in
   `Papers/arxiv_2403_11825/Preliminaries.lean`.
4. **Amended formalization**:
   `Papers.arxiv_2403_11825.IsHEigenvectorCentrality` (built on `Hypermatrix.IsEigenvector` with
   entrywise power `m - 1`), `Papers.arxiv_2403_11825.isHEigenvectorCentrality_smul`, and
   `Papers.arxiv_2403_11825.existsUnique_isHEigenvectorCentrality_unitSphereNonneg` in
   `Papers/arxiv_2403_11825/Preliminaries.lean`.

---

### Note 2: Parity of total index reversal for cyclical hypergraphs (`m ≡ 0, 1 (mod 4)`)

1. **Source location**: `Sections/cyclical_hypergraphs.tex`,
   lines 31–34 (and lines 41, 43).
2. **Counterexample**: The text states that reversing the order of `m` indices
   `(T_{i_1 … i_m})^t = T_{i_m … i_1}` maps even permutations to odd permutations and vice versa.
   Because `Fin.revPerm` on `Fin m` is a product of `⌊m / 2⌋` disjoint transpositions, its sign is
   `(-1)^{⌊m / 2⌋}`, which equals `-1` if and only if `m ≡ 2` or `3 (mod 4)`. At `m = 4`,
   `Fin.revPerm` is an even permutation (`sign = 1`). On the canonical cyclical 4-hyperedge tensor
   `cyclicalFourWitness` (`Fin 4`), `cyclicalFourWitness` is cyclical and non-symmetric, yet
   `cyclicalFourWitness.transposeTensor Fin.revPerm = cyclicalFourWitness` and
   `cyclicalFourWitness + cyclicalFourWitness.transposeTensor Fin.revPerm` is still not symmetric.
   Additionally, at `m = 4`, `cyclicalFourWitness.bensonDigraph` is the complete loopless digraph
   `K_4` rather than a single directed 4-cycle `C_4`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2403_11825.sign_revPerm_four`,
   `Papers.arxiv_2403_11825.transposeTensor_revPerm_cyclicalFourWitness`,
   `Papers.arxiv_2403_11825.not_isSymmetric_add_revPerm_cyclicalFourWitness`, and
   `Papers.arxiv_2403_11825.cyclicalFourWitness_bensonDigraph_adj` in
   `Papers/arxiv_2403_11825/Cyclical.lean`.
4. **Amended formalization**:
   Exact reversal sign theorem `Papers.arxiv_2403_11825.sign_revPerm` and
   `Papers.arxiv_2403_11825.sign_revPerm_eq_neg_one_iff`, together with
   `Papers.arxiv_2403_11825.undirectedCounterpart` parameterized by any odd permutation `τ`
   (`Equiv.Perm.sign τ = -1`), `Papers.arxiv_2403_11825.isSymmetric_undirectedCounterpart`,
   `Papers.arxiv_2403_11825.eq_unique_pos_eigenvector_undirectedCounterpart`, and
   `Papers.arxiv_2403_11825.isStronglyConnected_bensonDigraph_transposeTensor_iff_of_isCyclical`
   (all valid for every `m ≥ 3` and every mode permutation `σ`) in
   `Papers/arxiv_2403_11825/Cyclical.lean`.

---

### Note 3: Factorial denominator `1 / (m - 1)!` vs `1 / (m - 2)!` for `F`-hypergraphs

1. **Source location**: `Sections/directed_hypergraphs.tex`,
   lines 114–118, eq. (IV.7).
2. **Counterexample**: In an `m`-uniform `F`-hypergraph (`|t(e)| = 1`, `|h(e)| = m - 1`), fixing
   the tail `i` and one head vertex `j ∈ h(e)` leaves `m - 2` remaining head vertices
   `j_3, …, j_m` in `h(e) \ {j}`, which admit `(m - 2)!` orderings rather than `(m - 1)!`.
   Dividing by `(m - 1)!` undercounts every `m`-uniform `F`-hyperedge by `1 / (m - 1)` whenever
   `m ≥ 3`. For the single 3-uniform `F`-hyperedge `e = ({0}, {1, 2})` on `Fin 3` and
   `c = ![1, 1, 1]`, the exact combinatorial sum `∑_{i → {1, …}} c_i` equals `1`, whereas
   `(1 / (3 - 1)!) * ∑_{j_3, i} T^t_{1 j_3 i} c_i = 1 / 2 ≠ 1`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2403_11825.fHyperedge_factorial_erratum` in
   `Papers/arxiv_2403_11825/Directed.lean`.
4. **Amended formalization**:
   `Papers.arxiv_2403_11825.fHypergraphMatrix` (exact unweighted count via
   `DirectedHypergraph.bUniformReductionTensor 1 mF` with denominator `(m - 2)! = m'!` for head
   size `m' + 1`), `Papers.arxiv_2403_11825.fHypergraphMatrix_apply_of_isFHypergraph_of_isUniform`,
   `Papers.arxiv_2403_11825.contract_bUniformReductionTensor_one_eq_mulVec`, and
   `Papers.arxiv_2403_11825.existsUnique_fHypergraph_centrality` in
   `Papers/arxiv_2403_11825/Directed.lean`.

---

### Note 4: Head/tail swap and tensor order in `B`-uniformity and directed HEC

1. **Source location**: `Sections/directed_hypergraphs.tex`,
   lines 70–72 (Definition 4.4) and lines 130, 134–142 (Definition 4.5).
2. **Counterexample**: Definition 4.2 (lines 7–9) and eqs. (IV.1)–(IV.5) identify `tail` as the
   input vertex set and `head` as the output vertex set (`|h(e)| = 1` for a `B`-hyperedge).
   Definitions 4.4 and 4.5 then swap `head` and `tail`, writing `m_B = |h(e)|` and
   `m_F = max |t(e)|` while contracting `c_{i_1} … c_{i_{m_B}}` over the tail indices in eq. (IV.8)
   and describing the resulting tensor on line 142 as having order `m_B` instead of `m_B + 1`.
   A directed hypergraph satisfying literal `1`-head-uniformity (`|h(e)| = 1` for all `e`) need not
   have uniform tail size: on `Fin 4`, the `B`-hypergraph with edges `({0}, {1})` (tail size `1`)
   and `({1, 2}, {3})` (tail size `2`) is `1`-head-uniform yet fails `IsTailUniform mB` for every
   `mB : ℕ`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2403_11825.eq_IV_8_head_tail_swap_not_uniform` in
   `Papers/arxiv_2403_11825/Directed.lean`.
4. **Amended formalization**:
   `DirectedHypergraph.IsTailUniform` and `DirectedHypergraph.bUniformReductionTensor` of order
   `mB + 1` in `PaperLib/Combinatorics/Hypergraph/Directed.lean`, together with
   `Papers.arxiv_2403_11825.IsDirectedHEC`, `Papers.arxiv_2403_11825.isDirectedHEC_iff_sum_edges`,
   and `Papers.arxiv_2403_11825.existsUnique_isDirectedHEC_unitSphereNonneg` in
   `Papers/arxiv_2403_11825/Directed.lean`.

---

### Note 5: Factorial denominator `1 / m!`, bound index `j_1`, and missing exponent `m_B` in eq. (IV.8)

1. **Source location**: `Sections/directed_hypergraphs.tex`,
   line 137, eq. (IV.8) inside Definition 4.5.
2. **Counterexample**: Eq. (IV.8) prints
   `λ c_{j_1} = ∑_{i_1 … i_{m_B}} ∑_{m=1}^{m_F} (1 / m!) ∑_{j_1 … j_m} T_{j_1 … j_m i_1 … i_{m_B}} c_{i_1} … c_{i_{m_B}}`.
   Three literal defects occur: (a) summing over the free output index `j_1` instead of the `m - 1`
   remaining head indices `j_2, …, j_m`; (b) dividing by `m!` instead of `(m - 1)!`, which
   undercounts every head-size-`m` edge by `1 / m` for `m ≥ 2` (on `tailUniformFinFour` at
   `mB = 2, mF = 2`, the edge `({0, 1}, {2, 3})` contributes `1 / 2 ≠ 1` under `1 / 2!`); and
   (c) writing `λ c_{j_1}` instead of `λ c_{j_1}^{m_B}`, which breaks positive rescalability
   whenever `m_B ≥ 2` (any positive solution `c` of the literal degree-1 equation on
   `tailUniformFinFour` fails after rescaling to `2 • c`, whereas degree-`2` solutions are
   rescalable).
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2403_11825.eq_IV_8_factorial_and_exponent_erratum` in
   `Papers/arxiv_2403_11825/Directed.lean`.
4. **Amended formalization**:
   `DirectedHypergraph.bUniformReductionTensor_cons_of_injective` and
   `DirectedHypergraph.contract_bUniformReductionTensor_apply` in
   `PaperLib/Combinatorics/Hypergraph/Directed.lean`, together with
   `Papers.arxiv_2403_11825.IsDirectedHEC`, `Papers.arxiv_2403_11825.isDirectedHEC_iff_sum_edges`,
   `Papers.arxiv_2403_11825.isDirectedHEC_smul`, and
   `Papers.arxiv_2403_11825.existsUnique_isDirectedHEC_unitSphereNonneg` in
   `Papers/arxiv_2403_11825/Directed.lean`.

---

### Note 6: Missing exponent `2` in the 2-step centrality equation

1. **Source location**: `Sections/kstep_hypergraphs.tex`, line 8,
   eq. (IV.9) inside Definition 4.6.
2. **Counterexample**: Eq. (IV.9) prints `λ c_i = ∑_{j,k=1}^N T_{ijk} c_j c_k` for the order-3
   2-step tensor `T_{ijk} = a_{ij} a_{jk}`, omitting the exponent `2` on `c_i` required by the
   order-3 `H`-eigenproblem `λ c_i^2 = ∑_{j,k} T_{ijk} c_j c_k`. For the complete graph `K_2` on
   `Fin 2` (`a_{ij} = 1` iff `i ≠ j`), `c = ![1, 1]` solves both `1 * c_i^2 = (T c^2)_i` and
   `1 * c_i = (T c^2)_i`, while the positive rescaling `2 • c` solves the homogeneous
   `H`-eigenproblem `1 * (2 c_i)^2 = 4` yet fails the literal equation `1 * (2 c_i) = 2 ≠ 4`.
3. **Lean 4 counterexample and formalization**:
   `Papers.arxiv_2403_11825.eq_IV_9_literal_not_rescalable` in
   `Papers/arxiv_2403_11825/KStep.lean`.
4. **Amended formalization**:
   `Papers.arxiv_2403_11825.kStepTensor`, `Papers.arxiv_2403_11825.kStepTensor_three_apply`,
   `Papers.arxiv_2403_11825.existsUnique_kStep_hec`, and
   `Papers.arxiv_2403_11825.eq_spectralRadius_of_kStep_hec` (using `Hypermatrix.IsEigenvector`
   with exponent `k - 1 = 2` at `k = 3`) in `Papers/arxiv_2403_11825/KStep.lean`.

## Source & Attribution

- **Title**: *Beyond directed hypergraphs: heterogeneous hypergraphs and spectral centralities*
- **Author(s)**: Gonzalo Contreras-Aso, Regino Criado, Miguel Romance
- **Copyright**: Copyright © 2024 Gonzalo Contreras-Aso, Regino Criado, Miguel Romance (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.11825 (`arXiv:2403.11825`); DOI: https://doi.org/10.1093/comnet/cnae037
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Supporting `PaperLib` Modules

Three reusable, paper-independent `PaperLib` modules support the paper on canonical carriers:

1. [`PaperLib/LinearAlgebra/NonnegativeTensor/WeakPerron.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/NonnegativeTensor/WeakPerron.lean):
   Mode-permutation transposition (`Hypermatrix.transposeTensor`), Benson projected matrix and
   connectivity digraphs (`Hypermatrix.bensonMatrix`, `Hypermatrix.bensonDigraph`,
   `Hypermatrix.fghDigraph`), strong-connectivity/weak-irreducibility bridge, and the standard Lean
   axioms Brouwer fixed-point weak Perron–Frobenius theorem for general (non-symmetric) nonnegative
   order-`r` hypermatrices (`r ≥ 2`).
2. [`PaperLib/Combinatorics/Hypergraph/Directed.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Hypergraph/Directed.lean):
   Gallo–Longo–Pallottino–Nguyen directed hyperedges and hypergraphs (`DirectedHyperedge`,
   `DirectedHypergraph`), reversal duality, block-swap transposition and block symmetry
   (`Hypermatrix.blockTranspose`, `Hypermatrix.IsBlockSymmetric`), block adjacency tensors
   (`DirectedHypergraph.blockAdjTensor`) with exact reversal–transposition duality, and the
   `B`-uniform reduction tensor (`DirectedHypergraph.bUniformReductionTensor`) with exact
   combinatorial multiplicity, contraction, and Perron–Frobenius uniqueness theorems.
3. [`PaperLib/Analysis/InnerProductSpace/OrderedHypergraph/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/InnerProductSpace/OrderedHypergraph/Basic.lean):
   Ordered hypergraphs (`OrderedHypergraph`, `OrderedHypergraph.IsUniform`), ordered `m`-uniform
   hypergraphs (`OrderedUniformHypergraph`, `OrderedUniformHypergraph.equivUniform`), real `0`-`1`
   adjacency tensors (`OrderedUniformHypergraph.adjTensor`), strong connectivity via the Benson
   digraph and projected matrix (`OrderedUniformHypergraph.IsStronglyConnected`), and H-eigenvector
   centrality (`Hypermatrix.IsHEigenvectorCentrality`,
   `OrderedUniformHypergraph.IsHEigenvectorCentrality`, positive rescalability, weak
   Perron–Frobenius existence and uniqueness, and `Hypermatrix.unitHec`).

## Paper Modules (`Papers/arxiv-2403.11825/`)

| Module | Source section | Core formalized results |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2403_11825/Preliminaries.lean) | Section 2 (`preliminaries.tex`) | Recalls of `OrderedHypergraph`, `OrderedUniformHypergraph`, `adjTensor`, `IsStronglyConnected`, `IsHEigenvectorCentrality`, positive rescalability, weak Perron–Frobenius HEC existence/uniqueness, `unitHec`, `finThreeCycleHypergraph`, and eq. (II.4) disproof |
| [`Heterogeneous.lean`](Papers/arxiv_2403_11825/Heterogeneous.lean) | Section 3 (`heterogeneous.tex`) | Matrix transposition uniqueness (`m = 2`) vs. tensorial non-uniqueness (`m ≥ 3`), `OrderedUniformHypergraph.transpose` & unique algebraic bridge, `IsUndirected` & transposition-invariant HEC, `MultistageHyperedge` & Figure 2 witnesses, order-3 separating witnesses |
| [`Cyclical.lean`](Papers/arxiv_2403_11825/Cyclical.lean) | Section 4.1 (`cyclical_hypergraphs.tex`) | `IsCyclical` (`alternatingGroup` equivalence), exact reversal sign `(-1)^(m/2)` & `m = 4` formalization note disproof, orientation blindness of `contract` & exact undirected-counterpart HEC equivalence (`m ≥ 3`, sharp at `m = 2`), strong-connectivity invariance under all permutations (`m ≥ 3`) |
| [`Directed.lean`](Papers/arxiv_2403_11825/Directed.lean) | Section 4.2 (`directed_hypergraphs.tex`) | Proposition 4.3 block-transposition duality & uniqueness, `B`-hypergraph contraction & HEC uniqueness, `F`-hypergraph projection matrix `fHypergraphMatrix` reducing to linear eigenvector centrality without head-size uniformity, `IsDirectedHEC` operational edge-sum equivalence & Perron–Frobenius uniqueness, eqs. (IV.7)–(IV.8) formalization notes disproofs, and `Fin 3`/`Fin 4` intended-domain witnesses |
| [`KStep.lean`](Papers/arxiv_2403_11825/KStep.lean) | Section 4.3 (`kstep_hypergraphs.tex`) | `matrixDigraph`, `kStepTensor`, mode-reversal/matrix-transpose duality, Theorem 4.8 strong connectivity preservation (unweighted Benson domination + positively weighted generalization) for both `kStepTensor` and its transpose, `k`-step HEC existence/uniqueness, eq. (IV.9) disproof, and `directedCycleThreeMatrix` witness |
