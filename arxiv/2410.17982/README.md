# An Explicit Construction of Orthogonal Basis in $p$-adic Fields (`arXiv:2410.17982`)

Complete, sorry-free, megatheorem-free Lean 4 formalization of **Chi Zhang and Yingpu Deng**,
*"An Explicit Construction of Orthogonal Basis in $p$-adic Fields"*, *Communications in
Mathematical Research* (2025), `arXiv:2410.17982`, DOI `10.4208/cmr.2025-0025`.

## Source & Attribution

- **Source paper:** Chi Zhang, Yingpu Deng, *"An Explicit Construction of Orthogonal Basis in
  $p$-adic Fields"*, [arXiv:2410.17982v1](https://arxiv.org/abs/2410.17982v1),
  DOI: [10.4208/cmr.2025-0025](https://doi.org/10.4208/cmr.2025-0025).
- **Source license:** `CC-BY-4.0` ([Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/)).
- **Formalization license:** `Apache-2.0`.
- **Attribution notice:** Adapted (AI-generated Lean 4 formalization) from the original paper
  copyright (c) 2025 the author(s), licensed under CC BY 4.0, provided without warranties.
  Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement
  by the original authors is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_17982.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2410_17982/Defs.lean` | Section 2 definitions (`IsOrthogonalFamily`, `IsOrthogonalBasis`, `IsOrthogonalSubspaces`, `IsOrthogonalSubspaceFamily`), Definition 2.3 & Theorem 2.4 (`e * f = n`), `minpolyModP`, and Section 2.3 $p$-adic lattices (`padicLattice`, `IsFullRankLattice`) |
| `Papers/arxiv_2410_17982/EquivCriterion.lean` | Proposition 2.1 (Weil's orthogonal basis existence), Lemmas 3.1 & 3.2, Theorem 3.3 (residue linear independence criterion), and Remark 3.4 |
| `Papers/arxiv_2410_17982/BasisConstruction.lean` | Section 4 constructions: Lemma 4.1, Example 4.2 (with `p = 2, l = 1` boundary counterexample and sharp `2 < p ^ l` theorem), Theorem 4.3, Remark 4.4, Corollary 4.5, Lemma 4.6, Theorem 4.7, Lemma 4.9, and Theorem 4.10 |
| `Papers/arxiv_2410_17982/CyclotomicPrimitive.lean` | Section 5 cyclotomic cosets (Definition 5.3, Lemma 5.4), Sophie Germain primitive-root criterion (Lemma 5.5), constructive primitive element theorem & root-of-unity distance (Lemmas 5.6–5.8), and resultant minimal polynomial formula `resultantShiftPoly_eq_minpoly_add` |
| `Papers/arxiv_2410_17982/RootsOfUnity.lean` | Theorem 5.1 (roots of unity of order prime to `p`) and the Section 5 orthogonal-basis construction algorithm (`AlgorithmInput`, `section_5_algorithm_correctness`, `section_5_algorithm_exists_output`) |
| `Papers/arxiv_2410_17982/Examples.lean` | Worked Examples 5.2 (`ℚ_3(i)`) and 4.8 (`ℚ_3(√3 + i) = ℚ_3(√3, i)`), orthogonal subspace decompositions, and concrete Section 5 Algorithm witnesses |

## Paper-to-Lean Mapping

| Paper Item | TeX Label / Location | Lean File | Lean Declaration(s) |
| :--- | :--- | :--- | :--- |
| Proposition 2.1 | Section 2.1, L102 | `EquivCriterion.lean` | `proposition_2_1`, `proposition_2_1_basis` |
| Definition 2.2 | Section 2.1, L106 | `Defs.lean` | `IsOrthogonalBasis`, `IsOrthogonalFamily`, `IsOrthogonalSubspaces`, `IsOrthogonalSubspaceFamily`, `isOrthogonalSubspaces_of_norm_add_eq_max`, `isOrthogonalBasis_iff_directSum_lines` |
| Definition 2.3 | Section 2.2, L128 | `Defs.lean` | `finrank_zmod_residueField`, `ramificationIndex_eq_valueGroup_index` |
| Theorem 2.4 | `th-0.4`, L135 | `Defs.lean` | `ramificationIndex_mul_inertiaDegree_eq_finrank` |
| Section 2.3 Lattices | Section 2.3, L141 | `Defs.lean` | `padicLattice`, `IsFullRankLattice`, `mem_padicLattice_self`, `isFullRankLattice_of_basis`, `IsOrthogonalBasis.isFullRankLattice` |
| Lemma 3.1 | `le-1.1`, L155 | `EquivCriterion.lean` | `lemma_3_1`, `lemma_3_1_basis` |
| Lemma 3.2 | `le-1.2`, L175 | `EquivCriterion.lean` | `lemma_3_2` |
| Theorem 3.3 | `th-1.3`, L190 | `EquivCriterion.lean` | `theorem_3_3` |
| Remark 3.4 | Section 3, L204 | `EquivCriterion.lean` | `remark_3_4` |
| Lemma 4.1 | `le-2.1`, L210 | `BasisConstruction.lean` | `lemma_4_1` |
| Example 4.2 | Section 4, L219 | `BasisConstruction.lean` | `example_4_2_norm_sub_one`, `example_4_2_counterexample_p2_l1`, `example_4_2` |
| Theorem 4.3 | `th-2.3`, L224 | `BasisConstruction.lean` | `theorem_4_3` |
| Remark 4.4 | Section 4, L237 | `BasisConstruction.lean` | `remark_4_4` |
| Corollary 4.5 | `co-2.6`, L245 | `BasisConstruction.lean` | `corollary_4_5` |
| Lemma 4.6 | `le-2.7`, L255 | `BasisConstruction.lean` | `lemma_4_6`, `lemma_4_6_subspaceFamily` |
| Theorem 4.7 | `th-2.8`, L277 | `BasisConstruction.lean` | `theorem_4_7` |
| Example 4.8 | Section 4, L289 | `Examples.lean` | `TriadicBiquadratic`, `example_4_8`, `example_4_8_structures` |
| Lemma 4.9 | `le-2.10`, L293 | `BasisConstruction.lean` | `lemma_4_9` |
| Theorem 4.10 | `th-2.11`, L302 | `BasisConstruction.lean` | `theorem_4_10`, `theorem_4_10_of_eisenstein` |
| Theorem 5.1 | `th-3.1`, L317 | `RootsOfUnity.lean` | `theorem_5_1`, `theorem_5_1_orderOf` |
| Example 5.2 | Section 5, L324 | `Examples.lean` | `TriadicGaussian`, `example_5_2`, `example_5_2_structures` |
| Definition 5.3 | Section 5, L329 | `CyclotomicPrimitive.lean` | `cyclotomicCosetLen`, `cyclotomicCoset`, `cyclotomicCosetOrbitSet`, `cyclotomicCosetPoly` |
| Lemma 5.4 | `le-3.2`, L337 | `CyclotomicPrimitive.lean` | `lemma_5_4_minpoly`, `lemma_5_4_factorization`, `lemma_5_4` |
| Lemma 5.5 | `le-3.3`, L345 | `CyclotomicPrimitive.lean` | `lemma_5_5`, `lemma_5_5_nat` |
| Lemma 5.6 | `le-3.4`, L358 | `CyclotomicPrimitive.lean` | `lemma_5_6` |
| Lemma 5.7 | `le-3.5`, L364 | `CyclotomicPrimitive.lean` | `lemma_5_7`, `norm_sub_eq_one_of_rootsOfUnity_coprime` |
| Lemma 5.8 | `le-3.6`, L368 | `CyclotomicPrimitive.lean` | `lemma_5_8` |
| Resultant Formula | Section 5, L379 | `CyclotomicPrimitive.lean` | `resultantShiftPoly`, `resultantShiftPoly_monic_and_natDegree`, `aeval_add_resultantShiftPoly_eq_zero`, `resultantShiftPoly_eq_minpoly_add` |
| Construction Algorithm | Section 5, L384 | `RootsOfUnity.lean`, `Examples.lean` | `AlgorithmInput`, `algorithmInput_of_primitiveRoot`, `algorithmCanonicalEisenstein`, `section_5_algorithm_correctness`, `section_5_algorithm_exists_output`, `example_algorithmInput_p3_q5`, `example_algorithmInput_p2_q5`, `example_algorithm_p2_q5_exists` |

## Formalization Notes

### Example 4.2 Boundary Case (`p = 2, l = 1`)

In `An_Explicit_Construction_of_Orthogonal_Basis_in_p-adic_Fields.tex:L219-L221`,
Example 4.2 considers a primitive $p^l$-th root of unity $\theta$ generating $K = \mathbb{Q}_p(\theta)$
of degree $n = \varphi(p^l) = p^{l-1}(p - 1)$, notes that $|\theta - 1| = |p|^{1/\varphi(p^l)} < 1$,
and states that $1, \theta, \theta^2, \dots, \theta^{n-1}$ is not an orthogonal basis of $K$ over
$\mathbb{Q}_p$ because $1$ and $\theta$ are linearly dependent modulo $p$.

- **Unrestricted total-ramification and norm identity (`l >= 1`):** `example_4_2_norm_sub_one` in
  `Papers/arxiv_2410_17982/BasisConstruction.lean` proves for every prime $p$ and every $l \ge 1$
  that $[K : \mathbb{Q}_p] = \varphi(p^l) = p^{l-1}(p - 1)$, $K/\mathbb{Q}_p$ is totally ramified,
  and $\|\theta - 1\| = \|p\|^{1/\varphi(p^l)} < 1$.
- **Boundary counterexample at `p = 2, l = 1`:** When $p = 2$ and $l = 1$, $\theta = -1 \in \mathbb{Q}_2$
  is a primitive $2^1$-th root of unity, $K = \mathbb{Q}_2(-1) = \mathbb{Q}_2$ has degree
  $n = \varphi(2) = 1$, and the $1$-element family $(\theta^0) = (1)$ contains no $\theta^1$ term
  and **is** an orthogonal basis of $\mathbb{Q}_2$ over $\mathbb{Q}_2$. This is proved as a
  compiled refutation of the unguarded universal claim in
  `Papers.arxiv_2410_17982.example_4_2_counterexample_p2_l1`
  (`Papers/arxiv_2410_17982/BasisConstruction.lean`).
- **Sharp non-orthogonality implication (`2 < p ^ l`):** Whenever $2 < p^l$ (equivalently
  $\varphi(p^l) \ge 2$, i.e. either $p \ge 3$ and $l \ge 1$, or $p = 2$ and $l \ge 2$), the term
  $\theta^1 = \theta$ is present in $(1, \theta, \dots, \theta^{n-1})$ and `example_4_2` in
  `Papers/arxiv_2410_17982/BasisConstruction.lean` proves the `2 < p ^ l` implication:
  `minpolyModP θ` is reducible and the power family fails to be an orthogonal basis of $K$ over
  $\mathbb{Q}_p$ (while `example_4_2_counterexample_p2_l1` handles the `p = 2, l = 1` boundary case).
