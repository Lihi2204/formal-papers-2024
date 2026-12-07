# Properties of the Complementarity Set for the Cone of Copositive Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Properties of the complementarity set for the cone of copositive matrices*
- **Author(s)**: O. I. Kostyukova
- **Copyright**: Copyright © 2024 O. I. Kostyukova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17375 (`arXiv:2404.17375v1`); DOI: https://doi.org/10.1080/02331934.2024.2448312; Published (math.OC, DOI 10.1080/02331934.2024.2448312)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This repository entry formalizes all mathematical definitions, lemmas, propositions, theorems,
worked examples, and counterexamples in Sections 1–6 and Appendix A of
`Complement.tex` (`arXiv:2404.17375v1` / `arXiv:2404.17375v1`,
2024-04-26; DOI `10.1080/02331934.2024.2448312`). Section 7 (*Conclusion*) contains prose
motivation and open directions without theorem statements.

All results live inside `namespace Papers.arxiv_2404_17375`, built on canonical shared carriers
from `Mathlib`, `TauCeti`, and `PaperLib` (`ProperCone`, `ProperCone.psdCone`,
`Matrix.SymmFrobenius`, `Matrix.symmKronecker`, `Matrix.svec`, `Optimization.piStdSimplex`,
`Matrix.IsCopositive`, `Matrix.IsCompletelyPositiveMatrix`, `TauCeti.polyhedron`, `IsManifold`),
and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with
zero custom axioms or external assumptions.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2404_17375.AppendixA` | Appendix A & Dickinson's independence | `posSemidef_and_mul_eq_zero_of_anticomm_of_add_posDef`, `anticomm_orthog_and_vanishing_of_posSemidef`, `span_extremePoints_kerSimplex_eq_kerSubspace`, `linearIndependent_upperPairs_vecMulVec_add`, `mul_transpose_self_eq_iff_exists_orthogonal`, `exists_pos_gram_perturbation` |
| `Papers.arxiv_2404_17375.Cones` | Sections 1–2 (`\label{S-1}`, Theorem 1.1, `(\ref{C})`, `(\ref{X-strict})`, `(\ref{U-strict})`) | `complementaritySet`, `moreauComplementarityHomeomorph`, `isManifold_complementaritySet_euclidean`, `copositiveCone`, `cpCone`, `innerDual_copositiveCone`, `innerDual_cpCone`, `isRegular_copositiveCone`, `isRegular_cpCone`, `copositiveComplementaritySet`, `IsPrimalStrictlyComplementary`, `IsDualStrictlyComplementary` |
| `Papers.arxiv_2404_17375.ZeroFaces` | Section 3 (`\label{def-M(j)}`, Proposition 3.1 `\label{P1}`) | `normZeroSet`, `IsZeroVertexIndexing`, `zeroAnnihilator`, `ZeroCompatible`, `IsMaximalZeroCover`, `isMaximalZeroCover_iff_maximalCliques`, `exists_maximalZeroCover_nat`, `normZeroFace` |
| `Papers.arxiv_2404_17375.FaceCones` | Section 3 (`\label{P*}`, `(\ref{1})`–`(\ref{1.10})`, `(\ref{rank1})`, Lemma 3.2 `\label{L-1}`) | `faceCpCone`, `activeSupport`, `finrank_span_rankOneSymm_normZeroFace`, `mem_cpCone_inter_orthog_iff_exists_sum_faceCpCone`, `isDualStrictlyComplementary_iff_exists_pos_upperPairs` |
| `Papers.arxiv_2404_17375.Auxiliary` | Section 3 (`\label{MM2}`, decomposition uniqueness, active-support kernel) | `IsUpperPairBasisIndependent`, `IsFaceSpanIndependent`, `IsFaceSpanIndependent.unique_sum_mem_faceCpCone`, `IsExactZeroAnnihilator`, `principalSubmatrix`, `zeroExtendSubmatrix`, `kerSubspace_principalSubmatrix_activeSupport` |
| `Papers.arxiv_2404_17375.StrictComplementarity` | Section 3 (Remark, Proposition 3.3 `\label{P-A}`, Lemma 3.4 `\label{dur}`, Proposition 3.5 `\label{P-F}`) | `isPrimalStrictlyComplementary_of_dual_and_exactZeroAnnihilator`, `proposition_P_A`, `matrix_mul_transpose_eq_iff_exists_orthogonal`, `proposition_P_F` |
| `Papers.arxiv_2404_17375.DefiningEquations` | Section 4 (zero-face separation `(\ref{nu})`, Theorem 4.1 `\label{PP3Z}`) | `nu_pos_of_isExactZeroAnnihilator`, `disjoint_normZeroFace_of_isExactZeroAnnihilator`, `theorem_PP3Z`, `theorem_PP3Z_nhds` |
| `Papers.arxiv_2404_17375.MainTheorem` | Section 4 (Theorems 4.2–4.3 `\label{PP4Z}`, interior case, worked $p=3$ example `\label{sys1}`) | `theorem_PP4Z`, `theorem_PP3`, `theorem_PP3_interior`, `workedEx_assumptions_j_jj_jjj`, `workedEx_defining_system_iff` |
| `Papers.arxiv_2404_17375.Jacobian` | Section 5 (`(\ref{zz})`, `(\ref{kr})`, Proposition 5.1 `\label{PP10}`, neighborhood persistence, $p=3$ rank check) | `symmKronecker_one_mulVec_svec`, `omegaSystem`, `omegaVecSystem`, `jacobianOmegaMatrix`, `jacobianOmegaMap`, `hasFDerivAt_omegaSystem`, `proposition_PP10`, `proposition_PP10_nhds`, `workedEx_jacobian_fullRank` |
| `Papers.arxiv_2404_17375.Examples` | Section 6 (`\label{S-5}`, decomposition non-uniqueness, Examples 2–5) | `counterexample_nonUniqueDecomp_without_assumption_jj`, `counterexample_thm41_without_assumption_jjj`, `counterexample_thm42_without_assumption_j`, `counterexample_thm42_without_assumption_jjj`, `counterexample_thm42_without_condition_ii` |
| `Papers.arxiv_2404_17375.ZhangExample` | Section 6, Example 1 (Zhang's $5 \times 5$ family violating j) in Theorem 4.1) | `zhangH`, `zhangU`, `zhangH_mem_copositiveCone`, `not_isDualStrictlyComplementary_zhangH_zhangU`, `zhangH_thetaEps_not_mem_psdCone`, `counterexample_thm41_without_assumption_j` |
| `Papers.arxiv_2404_17375.JacobianRankFailure` | Section 6 (`\label{S-5}`, lines 924–925: rank deficiency without Assumption jj)) | `proposition_PP10_rank_lt_of_not_isFaceSpanIndependent`, `counterexample_jacobian_rank_lt_without_assumption_jj` |

## Verification

Build the full formalization and verify standard Lean axioms:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2404_17375'
```
