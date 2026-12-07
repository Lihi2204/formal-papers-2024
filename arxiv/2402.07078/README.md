# Quantum Pair State Transfer on Isomorphic Branches

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of:

> Hiranmoy Pal and Sarojini Mohapatra, *"Quantum pair state transfer on isomorphic branches"*,
> `arXiv:2402.07078`, DOI `10.1016/j.laa.2026.03.026` (*Linear Algebra and its Applications*).

All declarations in `Papers/arxiv_2402_07078/` are placed inside `namespace Papers.arxiv_2402_07078`,
re-exported through `Papers/arxiv_2402_07078.lean`, and proved entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *Quantum pair state transfer on isomorphic branches*
- **Author(s)**: Hiranmoy Pal, Sarojini Mohapatra
- **Copyright**: Copyright © 2026 Hiranmoy Pal, Sarojini Mohapatra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07078 (`arXiv:2402.07078v3`); DOI: https://doi.org/10.1016/j.laa.2026.03.026; Linear Algebra and its Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Formalization (`Papers/arxiv_2402_07078/`)

| Module | Source Location | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2402_07078.lean` | Umbrella | Public umbrella re-exporting all eight submodules |
| `Papers/arxiv_2402_07078/Basic.lean` | §1–§2.1 (`L117-182`) | Weighted/simple quantum walks, pair states, PPST, pair periodicity, pair-PGST, strong cospectrality (`2c1`), and automorphism/Cayley obstructions (`al1`–`al3`) |
| `Papers/arxiv_2402_07078/EquitablePart.lean` | §2.2 (`L183-194`) | Equitable partitions, normalized characteristic matrices, symmetrized quotients (`ep1`), and negative-weight counterexample |
| `Papers/arxiv_2402_07078/Periodicity.lean` | §2 (`L141-155`) | Integer-or-quadratic characterization of pair periodicity (`2t_1`) and support bound `≤ 4` in `(-2, 2)` |
| `Papers/arxiv_2402_07078/IsomorphicBranches.lean` | §3 (`L195-290`, `352-369`, `582-590`) | Isomorphic branches, anti-symmetric projection (`2t1` / `e00`), transfer theorem (`2c2`, `2l4`), sedentariness (`3c3`), and pair fractional revival (`P_9`) |
| `Papers/arxiv_2402_07078/BranchFamilies.lean` | §3 (`L280-369`) | Infinite tree/unicyclic PPST families (`fig1`), 12-vertex graph (`2Fig_2`), `K_n` & `K_n \ disjoint C_4`'s, `Cay(Z_{4m} × Z_4, S)`, `K_n` sedentariness, and `K_n + K_1 + K_n` |
| `Papers/arxiv_2402_07078/Paths.lean` | §4.1 (`L374-506`) | Support lemmas (`2l1`, `2l2`), `P_n` PPST iff `n ∈ {3, 5, 7}`, `P_6` (`fig2`) & `P_n` (`≤ 4` edges), van Bommel PGST (`bom`), pair-PGST (`4c1`), and products/joins/coronas |
| `Papers/arxiv_2402_07078/Cycles.lean` | §4.2 (`L507-603`) | `C_n` PPST iff `n ∈ {4, 6, 8}`, `C_{10}` (`2fig3`) & `C_n` (`≤ 4` edges), antipodal lemma (`2l3`), pair-PGST (`2c4`, `2c9`, `ct1`), and products/joins/coronas |
| `Papers/arxiv_2402_07078/MultiStateTransfer.lean` | §5 (`L604-728`) | `(m, L)`-states, multi-branch transfer (`2t3`), book graphs `K_{1,l} □ P_2` (`Fig2`), vector branch lift (`2t9`), and 27-vertex graph (`2Fig7`) |

### Reusable Library Prerequisites (`PaperLib/`)

| Module | Summary |
| :--- | :--- |
| `PaperLib/NumberTheory/Cyclotomic/CosineAlgebraic.lean` | Algebraic degree of `2 cos(2π k / m)` over `ℚ`, totient thresholds, zero-sum cosine identity, and `ℚ`-linear independence of cosine families |
| `PaperLib/Combinatorics/SpectralGraph/PathSpectrum.lean` | Orthonormal eigenbasis, spectral projections, eigenvalue support, fractional revival, and exact quantum walk evaluations on `P_n` and `C_4` |
| `PaperLib/Combinatorics/SpectralGraph/PathPGST.lean` | Continuous Kronecker approximation and van Bommel's characterization of pretty good state transfer on `P_n` |
| `PaperLib/Combinatorics/SpectralGraph/CyclePGST.lean` | Pal–Bhattacharjya characterization of pretty good state transfer on `C_n` |

## Main Formalized Results

- **Pair Periodicity & Automorphism Obstructions (`Basic.lean`, `Periodicity.lean`)**:
  - `ArePairStronglyCospectral.card_neighborFinset_union_sub_inter_eq` (Proposition `2c1`)
  - `HasWeightedPairPGST.map_aut`, `HasWeightedPairPGST.aut_fix_iff`, `HasWeightedPairPGST.aut_pair_set_eq_iff` (Lemma `al1`)
  - `not_hasPrettyGoodPairStateTransfer_addCayley_of_odd_card` (Lemma `al2`)
  - `not_hasPrettyGoodPairStateTransfer_of_unique_fixed_point` (Lemma `al3`)
  - `isPairPeriodic_iff_forall_int_or_quadratic` (Theorem `2t_1`) and `IsPairPeriodic.card_pairEigenvalueSupport_le_four_of_abs_lt_two`
- **Isomorphic Branches & Fractional Revival (`IsomorphicBranches.lean`, `BranchFamilies.lean`)**:
  - `IsIsomorphicBranches.quantumWalk_mulVec_pairDiffVec_eq_sub_perm_sum_spectralProj` (Lemma `2t1` / Eq. `e00`)
  - `IsIsomorphicBranches.hasPerfectPairStateTransferAt`, `IsIsomorphicBranches.hasPrettyGoodPairStateTransfer`, and `IsIsomorphicBranches.exists_hasPrettyGoodStateTransfer_of_pair` (Theorem `2c2` & Lemma `2l4`)
  - `IsIsomorphicBranches.not_hasPrettyGoodPairStateTransfer_of_sedentary` (Corollary `3c3`), `isSedentaryVertex_completeGraph`, and `not_hasPerfectPairStateTransfer_completeJoinApexComplete`
  - `IsIsomorphicBranches.hasPairFractionalRevivalAt` and `hasPairFractionalRevivalAt_pathGraph_nine`
  - `infinite_card_isTree_hasPerfectPairStateTransfer`, `infinite_card_unicyclic_hasPerfectPairStateTransfer` (`fig1`), `hasPerfectPairStateTransferAt_fig2Graph`, `hasPrettyGoodPairStateTransfer_fig2Graph`, `not_hasPerfectPairStateTransfer_fig2Graph_one_three` (`2Fig_2`), `hasPerfectPairStateTransferAt_completeGraphMinusFourCycles`, and `hasPerfectPairStateTransferAt_cayley_zmod`
- **Paths & Cycles (`Paths.lean`, `Cycles.lean`)**:
  - `mem_pairEigenvalueSupport_pathEigenvalue_one_of_even`, `mem_pairEigenvalueSupport_pathEigenvalue_one_of_odd` (Lemma `2l1`), and `five_le_card_pairEigenvalueSupport_pathGraph_of_odd` (Lemma `2l2`)
  - `hasPerfectPairStateTransfer_pathGraph_iff` (`P_n` admits PPST iff `n ∈ {3, 5, 7}`) and `exists_supergraph_pathGraph_hasPerfectPairStateTransfer_le_four_edges` (`fig2`)
  - `hasPrettyGoodPairStateTransfer_pathGraph_of_dyadic` (Theorem `4c1`)
  - `hasPerfectPairStateTransfer_cycleGraph_iff` (`C_n` admits PPST iff `n ∈ {4, 6, 8}`) and `exists_supergraph_cycleGraph_hasPerfectPairStateTransfer_le_four_edges` (`2fig3`)
  - `not_hasPrettyGoodPairStateTransfer_cycleGraph_antipodal` (Lemma `2l3`), `hasPrettyGoodPairStateTransfer_cycleGraph_two_pow_iff` (Theorem `2c4`), `hasPrettyGoodPairStateTransfer_cycleGraph_of_dyadic` (Theorem `2c9`), and `hasPrettyGoodPairStateTransfer_cycleGraph_iff` (Theorem `ct1`)
  - Cartesian product (`P_3 □ G`, `C_4 □ G`), join (`H + G`), and corona (`H ∘ G`) pair-PGST families for `G = P_n` and `G = C_n`
- **Multi-State Transfer (`MultiStateTransfer.lean`)**:
  - `IsMultiIsomorphicBranches.hasPerfectMultiStateTransferAt` (Theorem `2t3`)
  - `quantumWalk_bookGraph_multiState` and `hasPerfectMultiStateTransferAt_bookGraph` (`K_{1,l} □ P_2`, `Fig2`)
  - `IsIsomorphicBranches.hasPerfectVecStateTransferAt` (Theorem `2t9`) and `hasPerfectVecStateTransferAt_twentySevenGraph` (`2Fig7`)

## Formalization Notes

Every compiled definition, construction, lemma, proposition, theorem, corollary, and figure
construction in `QPST_on_isomrphic_branches.tex` (`arXiv:2402.07078`)
is formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Two minor source points are documented with compiling counterexamples and proved repairs:

1. **Unsigned vs. signed symmetrized equitable quotient matrix (`QPST_on_isomrphic_branches.tex:183-190`)**:
   Section 2 introduces weighted graphs with arbitrary symmetric real weights $w(a,b) \in \mathbb{R}$,
   and Section 2.2 defines $(A_\Pi)_{j,k} = \sqrt{c_{jk} c_{kj}}$ and states
   $A \mathcal{C} = \mathcal{C} A_\Pi$ in Proposition 2. When $c_{jk} < 0$,
   $\sqrt{c_{jk} c_{kj}} \ge 0$ loses the negative sign of $(\mathcal{C}^T A \mathcal{C})_{j,k} =
   \sqrt{|V_j| / |V_k|}\, c_{jk}$. A counterexample on the $2 \times 2$ symmetric matrix with
   off-diagonal weight $-1$ is proved in `Papers.arxiv_2402_07078.ep1_unsigned_quotient_counterexample`
   (`Papers/arxiv_2402_07078/EquitablePart.lean`). Using the signed quotient
   `Matrix.symmetrizedEquitableQuotient` establishes `mul_equitableCharMatrix` for all real weights,
   and `symmetrizedEquitableQuotient_eq_sqrt_mul_of_nonneg` proves exact agreement with
   $\sqrt{c_{jk} c_{kj}}$ whenever $c_{jk} \ge 0$ (covering all simple and non-negatively weighted graphs).

2. **Proof step in Case 2 of Theorem `ct1` (`QPST_on_isomrphic_branches.tex:593-598`)**:
   In Case 2 of the proof of Theorem `ct1` (`QPST_on_isomrphic_branches.tex:598`), when $a, b$
   have odd distance in $C_n$ and $f$ is a rotation with $f(a) = b$, the text cites Lemma `al1` to
   deduce pair-PGST from $(a, f(b))$. In fact, Lemma `al1` transports pair-PGST from $(a, b)$ to
   $(f(a), f(b)) = (b, f(b))$; on $C_4$ with $(a, b) = (0, 1)$ and $f(x) = x + 1$, $(a, f(b)) = (0, 2)$
   is antipodal and admits no pair-PGST (`Papers.arxiv_2402_07078.ct1_case2_rotation_counterexample`
   in `Papers/arxiv_2402_07078/Cycles.lean`). The statement of Theorem `ct1` itself holds and is
   proved in full in `Papers.arxiv_2402_07078.hasPrettyGoodPairStateTransfer_cycleGraph_iff` via
   Fourier eigenvector projections and cosine-shift cancellation.
