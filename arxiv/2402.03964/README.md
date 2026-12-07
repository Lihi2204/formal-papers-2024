# Almost Perfect Mutually Unbiased Bases that are Sparse (`arXiv:2402.03964v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, combinatorial constructions, intermediate
lemmas, main theorems, corollaries, and worked examples of `arXiv:2402.03964v2` inside
`namespace Papers.arxiv_2402_03964`.

## Formalization Notes

Source inspected: Ajeet Kumar, Subhamoy Maitra, and Somjit Roy, *"Almost Perfect Mutually Unbiased
Bases that are Sparse"*, `arXiv:2402.03964v2` (`main.tex`).

### 1. Section 5.1, Corollary 2 (, `main.tex` lines 761–764; prose line 759)

- **Source statement**: For $d = (q - e)q$ with $q$ a prime power and $0 < e \le \frac{3}{2} d^{1/2}$,
  Corollary 2 states that there exist $q + 1$ APMUBs with $\Delta = \{0, \frac{1}{q - e}\}$,
  $\beta = \sqrt{\frac{q}{q - e}} = 1 + \mathcal{O}(d^{-1/2})$, and sparsity $\epsilon = 1 - \frac{1}{q}$,
  and further that if real Hadamard matrices of order $q - e$ exist, then one can construct $q + 1$
  Almost Perfect Real MUBs (APRMUBs) with the same parameters.
- **Note**: Corollary 2 specializes Theorem 2 (, `main.tex` lines 723–726) to
  a prime power $s = q$. Because the maximum number of mutually orthogonal Latin squares of prime-power
  order $q$ is $N(q) = q - 1$, Theorem 2 constructs $N(q) + 1 = (q - 1) + 1 = q$ bases rather than
  $q + 1$ (matching the count $q$ stated in Section 1.1 line 131, Section 5.1 line 757, Corollary 3
   lines 768–771, and Section 5.2 line 778).
- **Counterexample (`Papers/arxiv_2402_03964/SparseRigidity.lean` and
  `Papers/arxiv_2402_03964/UniformRBDRefutation.lean`)**: At $q = 5$, $e = 1$, $d = (5 - 1) \cdot 5 = 20$,
  every hypothesis of Corollary 2's real APRMUB clause holds ($5$ is a prime power,
  $0 < 1 \le \frac{3}{2}\sqrt{20}$, and a real Hadamard matrix of order $q - e = 4$ exists), yet no
  family of $q + 1 = 6$ real orthonormal bases in $\mathbb{R}^{20}$ with $\beta = \sqrt{5 / 4}$ and
  basis sparsity $1 - 1 / 5$ exists:
  - `Papers.arxiv_2402_03964.exists_isUniformRBD_of_six_sparse_aprmub_twenty` proves that any family
    of $6$ such sparse APRMUBs in $\mathbb{R}^{20}$ induces a $6$-class uniform resolvable block design
    on $20$ points with block size $4$, $5$ blocks per parallel class, and cross-class intersection
    bound $\mu = 1$.
  - `Papers.arxiv_2402_03964.not_exists_isUniformRBD_four_five_one_six` proves that no $6$-class
    uniform resolvable block design with $(k, s, \mu) = (4, 5, 1)$ exists on $20$ points.
  - `Papers.arxiv_2402_03964.not_exists_q_add_one_aprmub_corollary_two_counterexample`,
    `Papers.arxiv_2402_03964.not_forall_exists_q_add_one_aprmub_corollary_two`, and
    `Papers.arxiv_2402_03964.not_forall_corollary_two_unedited` combine these two results to refute
    the $q + 1$ real APRMUB count and the unedited combined statement of Corollary 2.
  (Over $\mathbb{C}$ at $(q, e, d) = (5, 1, 20)$, $6$ sparse APMUBs can still arise outside Theorem 1's
  RBD construction via a complex weighing matrix $CW(5, 4)$; the refutation at $(5, 1, 20)$ specifically
  rules out the $q + 1$ real APRMUB clause and therefore the combined statement of Corollary 2.)
- **Amended statements (`Papers/arxiv_2402_03964/TruncatedMOLS.lean`)**:
  `Papers.arxiv_2402_03964.exists_apmub_primePow_sub_mul`,
  `Papers.arxiv_2402_03964.exists_aprmub_primePow_sub_mul`, and
  `Papers.arxiv_2402_03964.exists_apmub_and_aprmub_primePow_sub_mul` establish the sharp count $q$
  for both complex APMUBs and (assuming `Matrix.ExistsHadamard (q - e)`) real APRMUBs.

## Source & Attribution

- **Title**: *Almost Perfect Mutually Unbiased Bases that are Sparse*
- **Author(s)**: Ajeet Kumar, Subhamoy Maitra, Somjit Roy
- **Copyright**: Copyright © 2024 Ajeet Kumar, Subhamoy Maitra, Somjit Roy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03964 (`arXiv:2402.03964v2`); arXiv cs.DM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Conditional vs. unconditional real Hadamard hypotheses**: Theorems and corollaries in the paper
  that assume the existence of a real Hadamard matrix of order $k$ take the canonical predicate
  `Matrix.ExistsHadamard k` explicitly as a hypothesis. Unconditional specializations are proved via
  Sylvester's construction (`Matrix.existsHadamard_two_pow`) and Paley's Type II construction
  (`existsHadamard_paley_type_two`) whenever $k = 2^j$ or $k = 2(m + 1)$ for a prime power
  $m \equiv 1 \pmod 4$.
- **Informal future-work remarks**: The open combinatorial problem on $d = q^2 - e^2$ in Section 5.3
  and the heuristic prime-density remarks in Section 6 are prose discussion rather than proved
  claims in `arXiv:2402.03964v2`.
- **Formalization notes**: Section 5.1, Corollary 2 writes $q + 1$ bases where Theorem 2
  gives $N(q) + 1 = q$; see `## Formalization Notes` for details and the formal counterexample at
  $(q, e, d) = (5, 1, 20)$.

## Module Map & Source Correspondence

| Module | Paper sections | Key Lean declarations |
|:--- |:--- |:--- |
| `WeighingMatrices.lean` | Section 1 (Definition 1) | `IsComplexWeighingMatrix`, `IsRealWeighingMatrix`, `complexFourierHadamard`, `isHadamard_complexFourierHadamard` |
| `Defs.lean` | Section 2 (Definition 2), Section 4.1 (Definition 7) | `IsComplexOrthonormalBasis`, `IsRealOrthonormalBasis`, `IsMUBFamily`, `IsRealMUBFamily`, `IsBetaAMUBFamily`, `IsAPMUBFamily`, `IsAPRMUBFamily`, `vectorSparsity`, `HasBasisSparsity` |
| `DesignBounds.lean` | Section 2 (Definitions 3–5), Section 3 (Definition 6, Lemmas 1–2) | `IsSimpleBlockDesign`, `IsGeneralRBD`, `IsUniformRBD`, `IsExactInterRBD`, `maxBoundedInterFamilySize_le_choose_div`, `IsUniformRBD.card_block_le_mul`, `IsUniformRBD.card_classes_le_of_mu_eq_one` |
| `BiangularWeighing.lean` | Section 4.1 (Lemma 5, Corollary 1), Section 4.1.1 (Definition 8, Lemma 6) | `IsAPMUBFamily.card_angle_eq`, `IsAPMUBFamily.card_orthogonal_eq`, `exists_rat_sq_of_isAPMUBFamily`, `IsMUWMFamily`, `IsMURWMFamily`, `exists_isAPMUBFamily_iff_exists_isMUWMFamily` |
| `LatinDesigns.lean` | Section 2.2, Section 3.1 (Constructions 1–2, Lemmas 3–4, Examples 1–2) | `maxMOLS`, `maxMOLS_eq_sub_one_of_isPrimePow`, `rbdOfMOLSFin`, `isExactInterRBD_rbdOfMOLSFin`, `molsOfExactInterRBD`, `exists_mols_iff_exists_exactInterRBD`, `isExactInterRBD_example1`, `isExactInterRBD_example2`, `exists_arbibd_of_isPrimePow` |
| `BasisConstruction.lean` | Section 4.2 (Theorem 1) | `basisFamilyOfRBD`, `realBasisFamilyOfRBD`, `amubBeta`, `amubBeta_sandwich`, `amubBeta_sub_isBigO_inv_sqrt_d`, `exists_apmubFamily_of_rbd`, `exists_aprmubFamily_of_rbd`, `two_le_mu_of_swapped_rbd` |
| `TruncatedMOLS.lean` | Section 5.1 (Construction 3, Lemma 7, Theorem 2, Remark 1, Corollaries 2–3) | `truncatedMolsRBDFin`, `isUniformRBD_truncatedMolsRBDFin`, `isUniformRBD_truncatedExample`, `exists_apmub_truncatedMols`, `exists_aprmub_truncatedMols`, `not_isAPMUBFamily_adjoin_truncatedRowBasis`, `exists_apmub_and_aprmub_primePow_sub_mul`, `exists_aprmub_primePow_sub_one_mul`, `existsHadamard_paley_type_two`, `exists_aprmub_paley_examples` |
| `ReshapedDesigns.lean` | Section 5.2 (Constructions 4–5, Lemmas 8–9, Theorem 3, Remark 2, Corollary 4) | `puncturedArbibd`, `isGeneralRBD_puncturedArbibd`, `exists_balanced_marking`, `reshapedArbibd`, `isUniformRBD_reshapedArbibd`, `exists_apmub_primePow_sub_mul_add`, `exists_aprmub_primePow_sub_mul_add`, `reshapedClassCount_isTheta_sqrt_dim`, `exists_apmub_primePow_sq_sub_one`, `exists_aprmub_primePow_sq_sub_one`, `exists_aprmub_sq_sub_one_paley_examples`, `isUniformRBD_reshapedExample32RBD`, `exists_six_aprmub_dim_thirtyTwo` |
| `SparseRigidity.lean` | Section 5.1 formalization notes support | `isComplexWeighingMatrix_of_sparse_isAPMUBFamily`, `isRealWeighingMatrix_of_sparse_isAPRMUBFamily`, `exists_isUniformRBD_of_six_sparse_aprmub_twenty` |
| `UniformRBDRefutation.lean` | Section 5.1 formalization notes counterexample | `not_exists_isUniformRBD_four_five_one_six`, `not_exists_q_add_one_aprmub_corollary_two_counterexample`, `not_forall_exists_q_add_one_aprmub_corollary_two`, `not_forall_corollary_two_unedited` |
