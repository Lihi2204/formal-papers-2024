# PIR Codes, Unequal-Data-Demand Codes, and the Griesmer Bound

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2407.18124v1`.

## Formalization Notes

The notes below record two minor statement discrepancies in `arXiv:2407.18124v1`,
together with concrete counterexamples on finite-field linear codes and the corresponding
amended statements formalized in Lean 4.

### 1. Row Ordering in Optimal UEP Generator Matrices (Section 4)

- **Source statement** (Section 4):
  Section 4 states that every $k$-dimensional linear code $C$ possesses an optimal generator
  matrix $G^*$ whose separation vector satisfies $s_j(G^*) \ge s_j(G)$ for every $j \in [k]$
  and every generator matrix $G$ of $C$, and states that $G^*$ can be obtained greedily by
  choosing the first row of $G^*$ as a minimum-weight vector in $C$ and each subsequent row
  as a minimum-weight vector in $C$ outside the span of the previously chosen rows (citing
  L. A. Dunning and W. Robbins, *Inform. Control* 37:150–177, 1978, and W. J. van Gils,
  PhD thesis, Eindhoven University of Technology, 1988, Chapter 1, Section II).
- **Discrepancy and counterexample**:
  1. Without restricting to generator matrices with ordered separation vectors (or comparing
     sorted separation vectors), permuting the rows of a generator matrix permutes the entries
     of $s(G)$, so no single generator matrix $G^*$ can dominate all generator matrices of $C$
     at every coordinate simultaneously whenever the optimal separation vector is non-constant.
     On the $[4, 2, 2]_2$ binary linear code $C$ of Example 4.1 (formalized as `exampleCode`),
     `exampleGenMatrix` has separation vector $(3, 2)$ while swapping its two rows
     (`greedyAscendingExampleMatrix`) gives separation vector $(2, 3)$; any generator matrix
     $G^*$ dominating both at $j = 1, 2$ would satisfy $\min_j s_j(G^*) \ge 3$, whereas
     $d(C) = 2$
     (`Papers.arxiv_2407_18124.not_exists_unconditional_optimal_isGeneratorMatrix_exampleCode`).
  2. Placing a minimum-weight nonzero codeword in the first row and subsequent minimum-weight
     vectors outside prior spans produces a *non-decreasing* separation vector
     $s_1 \le s_2 \le \dots \le s_k$ (giving $(2, 3)$ on `exampleCode`, which has first entry
     $2 < 3$; see `Papers.arxiv_2407_18124.matrixSepVec_greedyAscendingExampleMatrix` and
     `Papers.arxiv_2407_18124.not_exampleGenMatrix_sepVec_le_greedyAscending`), matching the
     ascending convention of Dunning and Robbins (1978, Theorem 2) rather than the paper's
     non-increasing convention $s_1 \ge \dots \ge s_k$ (used in Example 4.1 and Section 9).
- **Formalization**:
  Reversing the greedy basis rows yields a full-row-rank generator matrix $G^*$ with
  non-increasing separation vector $s_1(G^*) \ge \dots \ge s_k(G^*)$ that componentwise
  dominates every full-row-rank generator matrix $G$ of $C$ whose separation vector is
  non-increasing, and dominates every full-row-rank generator matrix of $C$ after sorting its
  separation vector non-increasingly (`exists_optimal_isGeneratorMatrix` and
  `exists_perm_matrixSepVec_le_codeSepVec` in
  `PaperLib/InformationTheory/Coding/UnequalErrorProtection.lean`, and
  `Papers.arxiv_2407_18124.matrixSepVec_le_exampleGenMatrix_of_antitone`).

### 2. Full-Row-Rank Generator Matrices vs. `ILP(T)` When $t_k = 0$ (Section 9)

- **Source statement** (Section 9):
  For $T = (t_1, \dots, t_k)$ with $t_1 \ge \dots \ge t_k \ge 0$ (`ILP(T)`, Equation (5)),
  Section 9 constructs from any feasible solution $(n_{\boldsymbol{i}})$ of `ILP(T)` the
  $k \times n$ matrix $G$ with $n_{\boldsymbol{i}}$ columns equal to $\boldsymbol{i}$
  ($n = \sum n_{\boldsymbol{i}}$), shows $s_j(G) \ge t_j$ for all $j$, and concludes that
  finding a linear UEP code of smallest length $n$ with $\boldsymbol{s} \ge (t_1, \dots, t_k)$
  is equivalent to `ILP(T)` — where Section 2 and Section 9 define a generator matrix of a
  $k$-dimensional linear code $C$ as having $k$ linearly independent rows forming a basis of
  $C$ (so $\boldsymbol{a} \mapsto \boldsymbol{a}^\top G$ is a one-to-one encoder).
- **Discrepancy and counterexample**:
  When $t_k = 0$, an optimal solution of `ILP(T)` can leave a row of the constructed $k \times n$
  matrix identically zero, so its rows are linearly dependent ($\dim C < k$) and the map
  $\boldsymbol{a} \mapsto \boldsymbol{a}^\top G$ is not injective. Specifically, for $q = 2$,
  $k = 2$, and $T = (2, 0)$ (which satisfies $2 \ge 0 \ge 0$), the optimal value of `ILP(T)` is
  $\mu(2, 0) = 2$ (attained by $n_{(1,0)} = 2, n_{(0,1)} = 0, n_{(1,1)} = 0$, giving
  $G = \bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 0 \end{smallmatrix}\bigr)$ of rank $1$), whereas
  every $2$-dimensional binary linear code $C \le \mathbb{F}_2^n$ with a full-row-rank
  $2 \times n$ generator matrix $G$ satisfying $s(G) \ge (2, 0)$ also satisfies
  $s_2(G) \ge d(C) \ge 1$ and hence $n \ge 2 + \lceil 1/2 \rceil = 3 > 2 = \mu(2, 0)$, with
  minimum length $3$ attained by $G = \bigl(\begin{smallmatrix} 1 & 1 & 0 \\ 0 & 0 & 1 \end{smallmatrix}\bigr)$
  (`Papers.arxiv_2407_18124.ilpOpt_zmod_two_two_zero`,
  `Papers.arxiv_2407_18124.three_le_of_fullRank_uep_two_zero`, and
  `Papers.arxiv_2407_18124.sInf_fullRank_uep_length_two_zero`).
- **Formalization**:
  1. Over arbitrary (possibly rank-deficient) $k \times n$ matrices $G \in M_{k \times n}(\mathbb{F}_q)$,
     the minimum length $n$ achieving $s(G) \ge T$ equals $\mu(T)$ for all non-increasing
     $t_1 \ge \dots \ge t_k \ge 0$ (`Papers.arxiv_2407_18124.sInf_matrix_uep_length_eq_ilpOpt`).
  2. Under strictly positive demands $t_1 \ge \dots \ge t_k \ge 1$, the matrix constructed from
     any feasible `ILP(T)` solution automatically has linearly independent rows, so the minimum
     length $n$ of a $k$-dimensional linear code with a full-row-rank generator matrix satisfying
     $s(G) \ge T$ equals $\mu(T)$ (`Papers.arxiv_2407_18124.linearIndependent_row_matrixOfILP_of_pos`
     and `Papers.arxiv_2407_18124.sInf_fullRank_uep_length_eq_ilpOpt`).

## Source & Attribution

- **Title**: *PIR Codes, Unequal-Data-Demand Codes, and the Griesmer Bound*
- **Author(s)**: Henk D. L. Hollmann, Martin Puškin, Ago-Erik Riet
- **Copyright**: Copyright © 2024 Henk D. L. Hollmann, Martin Puškin, Ago-Erik Riet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18124 (`arXiv:2407.18124v1`); Proceedings WCC 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, worked example, proposition, and theorem in Sections 2–9 of `arXiv:2407.18124v1`
is formalized in `namespace Papers.arxiv_2407_18124` and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved
conjecture hypotheses. Section 10 poses two open problems for future research and contains no
theorem claims. Statement clarifications with concrete finite-field counterexamples are recorded
in `## Formalization Notes`.

Reusable background on unequal-error-protection (UEP) separation vectors, coordinate subcodes,
concatenation, Dunning–Robbins greedy optimal generator matrices, and van Gils's residual-code
proof of the linear UEP Griesmer bound is developed in
`PaperLib/InformationTheory/Coding/UnequalErrorProtection.lean`.

## Module Map

| Module | Sections | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_18124/PIRCodes.lean` | Sections 2–6 | `IsEncoderRecoverySet`, `IsPIRCode`, `IsLinearPIR` (Definition 3.1); Lipmaa–Skachek equivalence `isEncoderRecoverySet_vecMul_iff_isRecoverySet`; Example 3.2; Example 4.1 and Section 4 optimal-basis analysis; `IsUDDPIRCode`, `IsLinearUDDPIR` (Definition 5.1); Example 5.2; Theorem 6.1 (`udd_pir_le_sepVec`); Theorem 6.2 first proof (`udd_pir_griesmer_via_uep`). |
| `Papers/arxiv_2407_18124/ProjectiveILP.lean` | Section 7 | Normalized projective hyperplane representatives `NormRep` and leading index `leadIdx`; equivalences `normRepEquivProjectivization` and `normRepEquivHyperplane`; cardinalities `card_normRep` and `card_normRep_dotProduct_ne_zero`; column multiplicities `colMult`, `IsILPFeasible`, `ilpOpt` (`ILP(T)`, Equation (5)); Example 7.2 (`ilpOpt_zmod_two_fin_two`); Proposition 7.3 (`sum_div_pow_le_ilpOpt`). |
| `Papers/arxiv_2407_18124/ILPBound.lean` | Section 8 | Pencil-slice inequalities (Equations (10)–(15)), orthogonal hyperplane bijection `orthSliceEquiv` (Equations (16)–(18)), and Theorem 8.1 (`griesmerSum_le_ilpOpt`). |
| `Papers/arxiv_2407_18124/UniformGriesmer.lean` | Sections 7 & 9 | Theorem 7.1 (`udd_pir_le_outsideSum_colMult`, `udd_pir_isILPFeasible_colMult`); second proof of Theorem 6.2 (`udd_pir_griesmer_via_ilp`); Section 9 ILP-based derivations of classical and UEP Griesmer bounds (`linear_code_griesmer_via_ilp`, `uep_griesmer_via_ilp`), converse matrix construction `matrixOfILP`, minimum-length equivalences (`sInf_matrix_uep_length_eq_ilpOpt`, `sInf_fullRank_uep_length_eq_ilpOpt`), and binary/ternary tightness witnesses. |
