# A Schur--Weyl duality analogue based on a commutative bilinear operation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of John M. Campbell's preprint *"A Schur--Weyl duality analogue based on a
commutative bilinear operation"*.

## Formalization Notes

Source: John M. Campbell, *"A Schur--Weyl duality analogue based on a commutative bilinear
operation"*, `arXiv:2406.02478` (`CommutativeTensorV91.tex`,
2024-06-04; all line citations refer to compiled content prior to `\end{document}` on line 1422).

### 1. Matching Formula and `k ≥ 3` Diagram Enumeration

- **Source locations**: Theorem 3 (`CommutativeTensorV91.tex`, lines 886--894; Eq. (29) on lines
  888--892), Example 8 (`CommutativeTensorV91.tex`, lines 940--1388), and Eq. (31)
  (`CommutativeTensorV91.tex`, lines 1392--1395).
- **Note**: Under Theorem 3's hypotheses (`k` a positive integer and `2 * k ≤ n`),
  the preprint asserts that $\dim \mathrm{End}_{S_n}(V^{\boxtimes k})$ equals
  ```math
  \sum_{\substack{(\lambda, \mu) \in \mathcal{P}^2 \\ \lambda, \mu \vdash k \\
    P \in \mathrm{match}(\mathrm{distinct}(\lambda), \mathrm{distinct}(\mu)')}}
  \prod_{e \in E_P} \min\{ m_{e_{\mathrm{distinct}(\lambda)}}(\lambda),
    m_{e_{\mathrm{distinct}(\mu)}}(\mu) \},
  ```
  reporting sequence values `(2, 9, 29, 94, 275, 768, 2055, ...)` in Eq. (31) for
  `k = 1, 2, 3, 4, ...` and listing 29 orbit classes for `k = 3` in Example 8.
- **Mathematical cause**: In a bipartite partial matching `P ∈ match(distinct(λ), distinct(μ)')`,
  each distinct part size in `λ` can pair with at most one distinct part size in `μ` and vice
  versa, and each matched pair `(s, t)` selects a positive count at most `min(m_s(λ), m_t(μ))`.
  Thus Eq. (29) counts only bounded nonnegative integer contingency tables on
  `distinct(λ) × distinct(μ)` whose nonzero entries form a partial matching (at most one nonzero
  entry per row and per column). However, general `\wasylozenge`-orbits in `SP(k, k') / \wasylozenge`
  correspond bijectively (`blockTypeMultisetEquivContingency`) to **all** bounded integer
  contingency tables `BoundedContingencyTable lam mu` whose row sums are bounded by `m_s(λ)` and
  whose column sums are bounded by `m_t(μ)`. Whenever a part size has multiplicity `≥ 2` in one
  partition and intersects two distinct part sizes of the other partition, the resulting table
  does not have matching support.
- **Lean counterexamples (satisfying all standing and local hypotheses)**:
  - `campbell_formula_counterexample_k3` (`MatchingFormula.lean`): for `k = 3`, `n = 6`, and
    `V = Fin 6 → ℂ` with standard basis `Pi.basisFun ℂ (Fin 6)` (satisfying `0 < 3` and
    `2 * 3 ≤ 6`),
    `Module.finrank ℂ (centralizerAlg v 3) = 31`, whereas `campbellFormula 3 = 29` (`31 ≠ 29`).
  - `missingSetPartitionK3A`, `missingSetPartitionK3B`, `missingSetPartitionK3A_not_lozenge_K3B`
    (`MatchingFormula.lean`, `Examples.lean`): the two omitted `k = 3` set partitions
    `{{1, 2, 1'}, {3, 2'}, {3'}}` (block types `{(2, 1), (1, 1), (0, 1)}`, upper partition
    `(2, 1)`, lower partition `(1, 1, 1)`) and `{{1, 1', 2'}, {2, 3'}, {3}}` (block types
    `{(1, 2), (1, 1), (1, 0)}`, upper partition `(1, 1, 1)`, lower partition `(2, 1)`) belong to
    distinct `\wasylozenge`-orbits omitted from Example 8.
  - `campbell_formula_counterexample_k4` (`Examples.lean`): for `k = 4`, `n = 8`, and
    `V = Fin 8 → ℂ` (satisfying `0 < 4` and `2 * 4 ≤ 8`),
    `Module.finrank ℂ (centralizerAlg v 4) = 109`, whereas `campbellFormula 4 = 94` (`109 ≠ 94`).
- **Amended statements**:
  - `finrank_centralizerAlg_eq_campbellFormula_of_le_two` (`MatchingFormula.lean`): Campbell's
    bipartite partial-matching formula holds whenever `k ≤ 2` and `2 * k ≤ n` (yielding `1, 2, 9`
    for `k = 0, 1, 2`, since partitions of `k ≤ 2` have at most one distinct part size).
  - `finrank_centralizerAlg_eq_sum_contingency` (`DimensionFormula.lean`): for all `k : ℕ` and
    `2 * k ≤ n`,
    `Module.finrank ℂ (centralizerAlg v k) = ∑ lam : Nat.Partition k, ∑ mu : Nat.Partition k, Fintype.card (BoundedContingencyTable lam mu)`,
    yielding `1, 2, 9, 31, 109` for `k = 0, 1, 2, 3, 4` (`finrank_centralizerAlg_k0`--`k4`).

## Source & Attribution

- **Title**: *A Schur-Weyl duality analogue based on a commutative bilinear operation*
- **Author(s)**: John M. Campbell
- **Copyright**: Copyright © 2024 John M. Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.02478v1 (`arXiv:2406.02478v1`, `CommutativeTensorV91.tex`,
  2024-06-04); arXiv math.RT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) from the compiled LaTeX source `CommutativeTensorV91.tex`
(stopping at `\end{document}`, line 1422).

The formalization covers all definitions, lemmas, theorems, and concrete examples in Section 2
(`CommutativeTensorV91.tex`, lines 115--1401; Section 3 contains informal concluding remarks only):

- Construction of the commutative tensor quotients `V ⊠ V` and `V^{⊠ k}` as quotients of tensor
  powers and explicit `ℂ`-linear equivalences with symmetric tensor powers `Sym[ℂ]^2 V` and
  `Sym[ℂ]^k V`.
- Partition-indexed basis `{v_λ}` and dimension `Nat.choose (n + k - 1) (n - 1)` for `Sym[ℂ]^k V`.
- Place-permutation `S_k`-action on `Sym[ℂ]^k V` and its trivial centralizer invariance property
  `End_{S_k}(Sym[ℂ]^k V) = End(Sym[ℂ]^k V)`, contrasted with the nontrivial diagonal `S_n`-action
  from `GL_n(ℂ)`.
- Analogue of Jones' lemma characterizing `End_{S_n}(Sym[ℂ]^k V)` by orbit-constant matrix entries,
  the orbit-sum basis `{T^C}` of `End_{S_n}(Sym[ℂ]^k V)`, and the tensor-power centralizer
  `End_{S_n}(⨂[ℂ]^k V)` (`tensorCentralizerAlg`) with its orbit-sum basis `tensorOrbitBasis`
  (yielding `dim End_{S_4}(Sym[ℂ]^2 V) = 9 < 15 = dim End_{S_4}(⨂[ℂ]^2 V)`).
- Equivalence classes `SP(k, k') / \wasylozenge` of set partitions and partition diagrams under
  `S_k × S_k`-relabeling, component labeling matrices `M(S)`, row partitions `(λ(S), μ(S))`, and
  the bijection `DiagramOrbit k ≃ OrbitClass k n` for `2 * k ≤ n`, proving
  `dim End_{S_n}(Sym[ℂ]^k V) = |SP(k, k') / \wasylozenge|`.
- Formalization of the preprint's bipartite partial-matching formula (`campbellFormula`), together
  with explicit Lean counterexamples at `k = 3, n = 6` (`31 ≠ 29`) and `k = 4, n = 8`
  (`109 ≠ 94`), the sharp restriction to `k ≤ 2`, and the general bounded integer
  contingency-table dimension formula valid for all `k` with `2 * k ≤ n`. See
  `## Formalization Notes`.

## Source-to-Module Mapping

| Source location (`CommutativeTensorV91.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Bounded partitions, `v_λ`, `∼` (lines 152--247, 346--490) | `Partitions.lean` | `BoundedPartition`, `boundedPartitionEquivSym`, `card_boundedPartition_eq_choose`, `pairSim`, `OrbitClass`, `orbitMultisetPos` |
| `V ⊠ V`, `V^{⊠ k}`, `S_k` invariance, `S_n` action, Lemma 1, Theorem 1, Examples 1--3 (lines 115--567) | `SymmetricTensorCentralizer.lean` | `CommTensorSquare`, `CommTensorPower`, `commTensorPowerEquivSym`, `boxBasis`, `placeAction`, `invariance_property`, `permBoxRep`, `centralizerAlg`, `permTensorRep`, `tensorCentralizerAlg`, `mem_centralizerAlg_iff_endMatrix_eq_on_orbits`, `elemUnit`, `orbitSum`, `orbitBasis`, `tensorOrbitBasis`, `finrank_centralizerAlg_two_four`, `finrank_tensorCentralizerAlg_two_four`, `finrank_centralizerAlg_two_four_lt_tensorCentralizerAlg` |
| `SP(k, k')`, partition diagrams, `\wasylozenge`, orbit counts `k ≤ 3` (lines 569--678) | `DiagramOrbits.lean` | `SetPartition`, `PartitionDiagram`, `setPartitionEquivPartitionDiagram`, `relabelSetPartition`, `LozengeRel`, `DiagramOrbit`, `blockTypeMultiset`, `diagramOrbitEquivBlockType`, `card_diagramOrbit_zero`--`three` |
| Component matrix `M(S)`, `λ(S)`, `μ(S)`, Examples 4--7 (lines 589--775) | `ComponentMatrices.lean` | `orderedBlocks`, `componentLabel`, `componentMatrix`, `upperRowPartition`, `lowerRowPartition`, `exampleK2_lozenge`, `exampleK5_lozenge`, `exampleK5First_componentMatrix`, `exampleK5Second_componentMatrix` |
| Theorem 2 and repaired bounded contingency-table formula (lines 777--865, 1390--1401) | `DimensionFormula.lean` | `diagramOrbitEquivOrbitClass`, `diagramOrbitBasis`, `finrank_centralizerAlg_eq_card_diagramOrbit`, `BoundedContingencyTable`, `finrank_centralizerAlg_eq_sum_contingency`, `finrank_centralizerAlg_k0`--`k4`, `intended_domain_witness_k3_n6` |
| Theorem 3, Example 8, Eq. (31), `k = 3` refutation, and `k ≤ 2` restriction (lines 867--1401) | `MatchingFormula.lean` | `IsBipartitePartialMatching`, `campbellFormula`, `campbellFormula_zero`--`four`, `missingSetPartitionK3A`, `missingSetPartitionK3B`, `campbell_formula_counterexample_k3`, `finrank_centralizerAlg_eq_campbellFormula_of_le_two` |
| Concrete `k = 2, 3, 4, 5` benchmark checks (Examples 1, 3, 7, 8) | `Examples.lean` | `exampleK2N4_endMatrix_elemUnit_p21_p11`, `exampleK2N4Rep9Basis`, `exampleK5_pairSim_ten`, `exampleK5_orbitSum_eq_ten`, `missingSetPartitionK3A_not_lozenge_K3B`, `campbell_formula_counterexample_k4` |
| Umbrella export | `Papers/arxiv_2406_02478.lean` | Re-exports all seven submodules |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2406_02478
lake exe axioms --module Papers.arxiv_2406_02478
```
