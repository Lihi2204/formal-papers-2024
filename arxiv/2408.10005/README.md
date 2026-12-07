# Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of
Xu Pan, Hao Chen, Hongwei Liu, and Shengwei Liu, *"Optimal Few-GHW Linear Codes and Their Subcode
Support Weight Distributions"*, `arXiv:2408.10005v1`. Each item is accompanied by a machine-checked
counterexample on the paper's actual code carriers in `Papers/arxiv_2408_10005/SourceErrata.lean`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and each amended statement
is proved in full in the corresponding section module.

### 1. Uniqueness Claim for $\mathbf{Z}(q, m_{r,j})$ in Remark 3.8 (`arXiv:2408.10005v1`)

- **Source location**: Section 3.2, Remark 3.8, `main.tex` lines 822–826 (`arXiv:2408.10005v1`).
- **Note**: Remark 3.8 states that when $1 \le s \le q - 1$, the size of
  $\mathbf{Z}(q, m_{r,j})$ in Theorem 3.7(d) (printed as `"Statement (c)"` on line 823) is less
  than $2$, citing uniqueness of the $q$-adic expansion of
  $m_{r,j} = \sum_{i=2}^s \frac{q^{v_i} - 1}{q - 1} - \frac{q^{v_1} - 1}{q - 1}$. Because the
  $-\frac{q^{v_1} - 1}{q - 1}$ term subtracts from the sum, cancellation between $v_1 = 0$ and
  $v_1 = 1$ allows distinct tuples in $\mathbf{Z}(q, m_{r,j})$ to share the same $m_{r,j}$ value.
  On the $[37, 4, 24]_3$ code $C_1$ of Example 3.10 ($q = 3, s = 2, t = 1, u_1 = 1, u_2 = 2,
  k = 4$), we have $1 \le s = 2 \le q - 1 = 2$, yet at $r = 2, j = 33$ ($m_{2,33} = 0$), both
  $(0, 0)$ and $(1, 1)$ lie in $\mathbf{Z}(3, m_{2,33})$, giving $|\mathbf{Z}(3, m_{2,33})| = 2$.
- **Lean counterexample**: `Papers.arxiv_2408_10005.erratum_remark38_card_Z`
  (`Papers/arxiv_2408_10005/SourceErrata.lean`) proves `1 ≤ 2 ∧ 2 ≤ Fintype.card (ZMod 3) - 1`,
  `![0, 0] ∈ modifiedSimplex2Z 3 2 1 4 2 33 example310U1`,
  `![1, 1] ∈ modifiedSimplex2Z 3 2 1 4 2 33 example310U1`,
  `(modifiedSimplex2Z 3 2 1 4 2 33 example310U1).card = 2`, and
  `subcodeSupportWeightDist example310C1 2 33 = 93`.
- **Effect on Theorem 3.7**: Theorem 3.7(d) itself sums over all elements of
  $\mathbf{Z}(q, m_{r,j})$ (`Papers.arxiv_2408_10005.subcodeSupportWeightDist_modifiedSimplexCode2`
  in `Papers/arxiv_2408_10005/ModifiedSimplexRGriesmerSSWD.lean`) and holds without assuming
  $|\mathbf{Z}(q, m_{r,j})| < 2$.

### 2. Witness Subspace in the Proof of Theorem 4.2(c) (`arXiv:2408.10005v1`)

- **Source location**: Section 4, proof of Theorem 4.2(c), `main.tex`
  lines 1177–1181 (`arXiv:2408.10005v1`).
- **Note**: For $1 = u_1 \le r < u_2 < u_3 < k$ with $u_2 + u_3 \le k + 1$, the proof
  chooses $V_r = \mathrm{span}\{\mathbf{e}_2, \dots, \mathbf{e}_{r+1}\}$ so that
  $V_r^\perp = \mathrm{span}\{\mathbf{e}_1, \mathbf{e}_{r+2}, \dots, \mathbf{e}_k\}$ (in $1$-based
  indexing), and states $\dim(U_3 \cap V_r^\perp) = u_3 - r$. Because $r < u_2$ and
  $u_2 + u_3 \le k + 1$, we have $r + 2 \le u_2 + 1 \le k - u_3 + 2$, so every basis vector of
  $U_3 = \mathrm{span}(\{\mathbf{e}_1\} \cup \{\mathbf{e}_{k - u_3 + 2}, \dots, \mathbf{e}_k\})$
  already belongs to $V_r^\perp$. Consequently $\dim(U_3 \cap V_r^\perp) = u_3 \neq u_3 - r$, and
  $V_r^\perp$ does not attain $d_r(C)$ (the theorem statement for $d_r(C)$ itself holds).
- **Lean counterexample**: `Papers.arxiv_2408_10005.erratum_thm42c_proof_witness_subspace`
  (`Papers/arxiv_2408_10005/SourceErrata.lean`) shows that for $F = \mathbb{F}_2$,
  $u_2 = 3, u_3 = 4, k = 6, r = 1$, $\dim(U_3 \sqcap V_1^\perp) = 4 \neq 3$ and
  $n - m_G(V_1^\perp) = 28 \neq 20 = d_1(C)$.
- **Amended construction**: `Papers.arxiv_2408_10005.generalizedHammingWeight_modifiedSolomonStifflerCode`
  (`Papers/arxiv_2408_10005/ModifiedSolomonStifflerGHW.lean`) proves the exact Theorem 4.2(c)
  formula across all three regimes using subspaces spanned by $\mathbf{e}_0$, single coordinate
  vectors, and paired off-diagonal vectors $\mathbf{e}_a + \mathbf{e}_b$ pairing coordinates in
  $U_2 \setminus U_1$ with coordinates in $U_3 \setminus U_1$.

### 3. Case IV Multiplicity in the Proof Table of Theorem 4.2(a)–(b) (`arXiv:2408.10005v1`)

- **Source location**: Section 4, proof of Theorem 4.2(a)–(b), `main.tex`
  line 1160 (`arXiv:2408.10005v1`).
- **Note**: While the statement tables of Theorem 4.2(a)–(b) (`main.tex` lines 1012 and
  1025) state the multiplicity at weight $d + q^{u_2 - 1}$ as
  $q^{k - u_2} - q^{k - u_2 - u_3 + 1}$, row **Case IV** of the proof table (`main.tex` line 1160)
  prints $q^{k - u_2} - q^{k - u_2 - u_3 + 1} - 1$ with an extra $- 1$.
- **Lean counterexample**: `Papers.arxiv_2408_10005.erratum_thm42ab_caseIV_table`
  (`Papers/arxiv_2408_10005/SourceErrata.lean`) verifies on both
  `modifiedSolomonStifflerCode (ZMod 2) 2 3 5` and `example45C1` ($q = 2, u_2 = 2, u_3 = 3, k = 5$,
  weight $d + 2^{u_2 - 1} = 12$) that $A_{12}(C) = 6 \neq 5 = 2^3 - 2^1 - 1$.
- **Formalized statement**: `Papers.arxiv_2408_10005.weightDistribution_modifiedSolomonStifflerCode_lt`
  and `Papers.arxiv_2408_10005.weightDistribution_modifiedSolomonStifflerCode_eq`
  (`Papers/arxiv_2408_10005/ModifiedSolomonStifflerSSWD.lean`).

### 4. Uniqueness Claim for $\mathbf{Z}(q, m_{r,j})$ in Remark 4.3 (`arXiv:2408.10005v1`)

- **Source location**: Section 4, Remark 4.3, `main.tex` lines 1264–1267 (`arXiv:2408.10005v1`).
- **Note**: Remark 4.3 states that when $q \ge 4$, the size of $\mathbf{Z}(q, m_{r,j})$ in
  Theorem 4.2(d) (printed as `"Statement (c)"` on line 1265) is less than $2$. However, in
  $m_{r,j} = \frac{q^{v_2} - 1}{q - 1} + \frac{q^{v_3} - 1}{q - 1} - \frac{q^{v_1} - 1}{q - 1}$,
  cancellation between $v_1 \in \{0, 1\}$ and $v_2$ (or $v_3$) produces distinct triples sharing the
  same $m_{r,j}$ for every $q \ge 4$. At $q = 5, u_2 = 2, u_3 = 3, k = 5, r = 2, j = 715$
  ($m_{2,715} = 1$), both $(0, 0, 1)$ and $(1, 1, 1)$ belong to $\mathbf{Z}(5, m_{2,715})$, so
  $|\mathbf{Z}(5, m_{2,715})| = 2$.
- **Lean counterexample**: `Papers.arxiv_2408_10005.erratum_remark43_card_Z`
  (`Papers/arxiv_2408_10005/SourceErrata.lean`) proves `4 ≤ Fintype.card (ZMod 5)`,
  `(0, 0, 1) ∈ modifiedSolomonStifflerZ 5 2 3 5 2 715`,
  `(1, 1, 1) ∈ modifiedSolomonStifflerZ 5 2 3 5 2 715`,
  `(modifiedSolomonStifflerZ 5 2 3 5 2 715).card = 2`, and
  `0 < subcodeSupportWeightDist (modifiedSolomonStifflerCode (ZMod 5) 2 3 5) 2 715`.
- **Effect on Theorem 4.2**: Theorem 4.2(d) sums over all triples in $\mathbf{Z}(q, m_{r,j})$
  (`Papers.arxiv_2408_10005.subcodeSupportWeightDist_modifiedSolomonStifflerCode` in
  `Papers/arxiv_2408_10005/ModifiedSolomonStifflerSSWD.lean`) and holds without assuming
  $|\mathbf{Z}(q, m_{r,j})| < 2$.

### 5. Entry $A_6^1(C_2)$ in Table 3 of Example 4.5 (`arXiv:2408.10005v1`)

- **Source location**: Section 4, Example 4.5, Table 3, `main.tex`
  line 1348 (`arXiv:2408.10005v1`).
- **Note**: For the $[14, 5, 6]_2$ code $C_2$ ($q = 2, u_2 = 2, u_3 = 4, k = 5$, satisfying
  $u_2 + u_3 = k + 1$), Table 3 lists `[6, 6]` in the $1$-SSWD of $C_2$. By Theorem 4.2(b),
  $A_6^1(C_2) = A_6(C_2) = 2^4 - 2^3 - 2^1 + 2^0 = 7$ (giving total $1$-dimensional subspace
  count $7 + 16 + 7 + 1 = 31 = 2^5 - 1$).
- **Lean counterexample and repaired table**:
  `Papers.arxiv_2408_10005.erratum_example45_table3_C2` (`Papers/arxiv_2408_10005/SourceErrata.lean`),
  `Papers.arxiv_2408_10005.example45_C2_sswd_one_six_erratum`, and
  `Papers.arxiv_2408_10005.example45_C2_parameters_and_table3`
  (`Papers/arxiv_2408_10005/ModifiedSolomonStifflerSSWD.lean`).

### 6. Exponent and Third-Branch Cutoff in Theorem 5.1(b) (`arXiv:2408.10005v1`)

- **Source location**: Section 5, Theorem 5.1(b), `main.tex` lines 1383–1385
  and 1424–1426 (`arXiv:2408.10005v1`).
- **Note**: Theorem 5.1(b) writes the support-weight complementation shift as
  $(q^k - q^r)/(q - 1)$ instead of $(q^k - q^{k - r})/(q - 1)$ (derived on lines 1414–1419 of the
  same proof) and writes the upper zero-branch lower bound as
  $(q^k - q^r)/(q - 1) - m + k - 1 < j \le (q^k - 1)/(q - 1)$ (using $+ k - 1$ instead of
  $+ k - r$).
- **Lean counterexample**: `Papers.arxiv_2408_10005.erratum_thm51b_exponent_and_cutoff`
  (`Papers/arxiv_2408_10005/SourceErrata.lean`) shows on the $[10, 3, 6]_3$ code `example53C1`
  ($q = 3, k = 3, m = 3$) that at $r = 1, j = 6$ we have $6 < (3^3 - 3^1)/2 - 3 = 9$ while
  $A_6^1(C_1) = 4 \neq 0$, and at $r = 2, j = 9$ we have $(3^3 - 3^2)/2 - 3 + 3 - 1 = 8 < 9 \le 13$
  while $A_9^2(C_1) = 10 \neq 0$.
- **Formalized statement**: `Papers.arxiv_2408_10005.subcodeSupportWeightDist_simplexComplementGRSCode`
  (`Papers/arxiv_2408_10005/SimplexComplementGRS.lean`) proves that for $1 \le r \le k$,
  $A_j^r(C) = A_{(q^k - q^{k - r})/(q - 1) - j}^r(\tilde{C})$ for
  $(q^k - q^{k - r})/(q - 1) - m \le j \le (q^k - q^{k - r})/(q - 1) - m + k - r$ and $0$ otherwise.

### 7. Zero-Weight Clause in Theorem 5.1(d) (`arXiv:2408.10005v1`)

- **Source location**: Section 5, Theorem 5.1(d), `main.tex` lines 1389–1391
  (`arXiv:2408.10005v1`).
- **Note**: Theorem 5.1(d) gives $A_j(C)$ on $q^{k - 1} - m \le j \le q^{k - 1} + k - m - 1$
  and states `"otherwise A_j(C) = 0"`, omitting $A_0(C) = 1$ (since $q^{k - 1} - m > 0$ for all
  $3 \le k \le m \le q$, the proof on line 1462 only establishes $A_j(C) = 0$ for $j \ge 1$ outside
  that interval).
- **Lean counterexample**: `Papers.arxiv_2408_10005.erratum_thm51d_zero_weight`
  (`Papers/arxiv_2408_10005/SourceErrata.lean`) verifies on `example53C1` that
  $0 < 3^{3 - 1} - 3 = 6$ while $A_0(C_1) = 1 \neq 0$.
- **Formalized statement**: `Papers.arxiv_2408_10005.weightDistribution_simplexComplementGRSCode`
  (`Papers/arxiv_2408_10005/SimplexComplementGRS.lean`) includes the `j = 0` branch explicitly.

### 8. Case Boundary and Weight Shift in Corollary 5.2(a)–(b) (`arXiv:2408.10005v1`)

- **Source location**: Section 5, Corollary 5.2(a)–(b), `main.tex` lines 1482–1496
  and 1513–1521 (`arXiv:2408.10005v1`).
- **Note**:
  1. In Corollary 5.2(a), the third branch writes $A_j^{k - 1}(C) = 0$ for $1 \le j \le n - 1$,
     overlapping the second branch $j = n - 1$ where $A_{n - 1}^{k - 1}(C) = n > 0$ (the zero range
     is $j \notin \{n - 1, n\}$).
  2. In Corollary 5.2(b), for $r = k - 2$, the statement writes the base weight shift as
     $q^{k - 2}(q + 1) - m$ (`main.tex` lines 1491–1493, which agrees with
     $(q^k - q^2)/(q - 1) - m$ only when $k = 4$), while the proof writes $q^{k - 2}(q - 1) - m$
     (`main.tex` lines 1514–1518, referencing Theorem 5.1(b) as `"Statement (c)"` on line 1513). For
     general $3 \le k \le m \le q$, the shift from
     $w(U) = (q^k - q^{k - (k - 2)})/(q - 1) - w(\psi(U))$ is $(q^k - q^2)/(q - 1) - m$.
- **Lean counterexamples**: `Papers.arxiv_2408_10005.erratum_cor52a_overlap` and
  `Papers.arxiv_2408_10005.erratum_cor52b_shift` (`Papers/arxiv_2408_10005/SourceErrata.lean`)
  verify (a) on `example53C1` ($n = 10$, $A_9^2(C_1) = 10 \neq 0$), (b1) on `example53C2` ($q = 5,
  k = 4, m = 5$, where the proof shift $95$ has $A_{95}^2(C_2) = 0 \neq 661 = A_{145}^2(C_2)$), and
  (b2) on `simplexComplementGRSCode (ZMod 5) 5 example53Gamma2` ($q = 5, k = 5, m = 5$, where the
  statement shift $745$ has $A_{745}^3(C) = 0 \neq 19536 = A_{770}^3(C)$).
- **Amended corollaries**:
  `Papers.arxiv_2408_10005.subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_one` and
  `Papers.arxiv_2408_10005.subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two`
  (`Papers/arxiv_2408_10005/SimplexComplementGRSSSWD.lean`).

## Source & Attribution

- **Title**: *Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions*
- **Author(s)**: Xu Pan, Hao Chen, Hongwei Liu, Shengwei Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.10005 (`arXiv:2408.10005v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, explicit examples, and
parameter/SSWD tables (Tables 1–4) of `arXiv:2408.10005v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminaries)**: $q$-ary Gaussian binomial coefficients (`qBinom`) from
  Definition 2.1, subcode support weight distributions $A_j^r(C)$
  (`InformationTheory.subcodeSupportWeightDist`), the $r$-Griesmer bound and defect
  (`InformationTheory.rGriesmerBound`, `InformationTheory.rGriesmerDefect`), $r$-Griesmer, almost
  Griesmer, and distance-optimal linear codes (`InformationTheory.IsRGriesmerCode`,
  `InformationTheory.IsAlmostGriesmerCode`, `InformationTheory.IsDistanceOptimalCode`), Lemma 2.3
  (`InformationTheory.subcodeSupportWeightDist_eq_card_filter_euclideanDual` and
  `InformationTheory.generalizedHammingWeight_eq_of_colMemSubspaceCount_witness`), the MDS
  Hamming weight distribution (`InformationTheory.mdsWeightCount` and
  `TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS`), shortened MDS subcode dimensions
  (`InformationTheory.finrank_shorten_of_isMDS`), and $q$-adic ceiling-sum Griesmer identities
  (`InformationTheory.qAdicTailSplit_ceilDiv_sum`, `InformationTheory.qAdicTailSplit_griesmerBound_eq`).
- **Section 3 (Flag enumeration)**: Lemma 3.1 (`Submodule.flagSubspaceCount_eq_prod`).
- **Section 3.1 (First modified simplex Griesmer codes)**:
  - Theorem 3.3 (block length, dimension, minimum distance, Hamming weight distribution, $1$-Griesmer
    optimality, $r$-GHWs, and $r$-SSWDs of `modifiedSimplexCode1` and
    `exists_modifiedSimplexGriesmerCode`).
  - Remark 3.4 (`card_modifiedSimplex1Z_le_one`, generalized to `s ≤ q - 1`).
  - Corollary 3.5 (`card_support_subcodeSupportWeightDist_modifiedSimplexCode1_le`,
    `ncard_support_subcodeSupportWeightDist_modifiedSimplexCode1_le`).
  - Example 3.6 and Table 1 (`example36_parameters_and_griesmer`, `example36_table1_C1`,
    `example36_table1_C2`).
- **Section 3.2 ($r$-Griesmer codes from second modified simplex matrices)**:
  - Theorem 3.7 (block length, dimension, minimum distance, Hamming weight distribution, two-regime
    $r$-GHWs, $r$-SSWDs, and $u_2$-Griesmer / almost Griesmer / distance optimality of
    `modifiedSimplexCode2` and `exists_modifiedSimplexRGriesmerCode`).
  - Corollary 3.9 (`card_support_subcodeSupportWeightDist_modifiedSimplexCode2_le`,
    `ncard_support_subcodeSupportWeightDist_modifiedSimplexCode2_le`).
  - Example 3.10 and Table 2 (`example310_parameters_and_optimality`, `example310_table2_C1`,
    `example310_table2_C2`).
- **Section 4 ($r$-Griesmer codes from modified Solomon–Stiffler codes)**:
  - Lemma 4.1(a)–(d) (`Submodule.tripleSubspaceCount_eq_tripleInterCount` and `lemma41a`–`lemma41d`).
  - Theorem 4.2(a)–(e) (`modifiedSolomonStifflerCode` and `exists_modifiedSolomonStifflerCode`).
  - Corollary 4.4 (`card_support_subcodeSupportWeightDist_modifiedSolomonStifflerCode_le`,
    `ncard_support_subcodeSupportWeightDist_modifiedSolomonStifflerCode_le`).
  - Example 4.5 and Table 3 (`example45_C1_parameters_and_table3`,
    `example45_C2_parameters_and_table3`, `example45_C2_sswd_one_six_erratum`).
- **Section 5 (Simplex complement codes of GRS codes)**: projective Vandermonde / GRS puncturing of
  the simplex matrix (`simplexComplementGRSCode`), amended Theorem 5.1(a)–(d), amended
  Corollary 5.2(a)–(b), Example 5.3, and Table 4.
- **Section 6 (Conclusions and remarks)**: prose summary of the four families and open problems (no
  additional formalizable theorems beyond Sections 2–5).

Eight localized source discrepancies in `arXiv:2408.10005v1` (Remarks 3.8 and 4.3, the
Theorem 4.2(c) proof witness, the Theorem 4.2(a)–(b) Case IV proof-table entry, Example 4.5
Table 3 entry $A_6^1(C_2)$, Theorem 5.1(b),(d), and Corollary 5.2(a)–(b)) are documented in
`## Formalization Notes` with nine machine-checked counterexamples on the paper's actual
code constructions in `Papers/arxiv_2408_10005/SourceErrata.lean`.

## Section-to-Module Mapping

| Source section (`arXiv:2408.10005v1`) | Lean module | Principal declarations |
|---|---|---|
| Sec. 2 (Definitions, Lemma 2.3, MDS & Griesmer background) | `PaperLib.InformationTheory.GeneralizedHammingWeight.SupportWeightDistribution`, `PaperLib.InformationTheory.Coding.MDSWeightDistribution`, `PaperLib.InformationTheory.Coding.ShortenedMDS`, `PaperLib.InformationTheory.Coding.GriesmerSums` | `InformationTheory.subcodeSupportWeightDist`, `rGriesmerBound`, `IsRGriesmerCode`, `IsAlmostGriesmerCode`, `IsDistanceOptimalCode`, `subcodeSupportWeightDist_eq_card_filter_euclideanDual`, `TauCeti.LinearCode.int_weightDistribution_eq_of_isMDS`, `InformationTheory.finrank_shorten_of_isMDS`, `InformationTheory.qAdicTailSplit_griesmerBound_eq` |
| Sec. 3 & 4 subspace enumeration (Lemma 3.1, Lemma 4.1) | `PaperLib.InformationTheory.GeneralizedHammingWeight.SubspaceIntersection` | `Submodule.flagSubspaceCount_eq_prod`, `Submodule.tripleSubspaceCount_eq_ite_of_isCompl`, `Submodule.tripleSubspaceCount_eq_sum_of_inf_eq_bot`, `Submodule.tripleSubspaceCount_eq_tripleInterCount` |
| Sec. 3.1 construction & shared helpers | `Papers.arxiv_2408_10005.ProjectiveSimplex` | `simplexGenMatrix`, `coordPrefixSubspace`, `ModifiedSimplex1Idx`, `modifiedSimplexGen1`, `modifiedSimplexCode1`, `colMemSubspaceCount_modifiedSimplexGen1`, `card_modifiedSimplex1Idx`, `finrank_modifiedSimplexCode1`, `modifiedSimplex1Z`, `modifiedSimplex1SSWD` |
| Sec. 3.1 (Theorem 3.3, Remark 3.4, Corollary 3.5, Example 3.6, Table 1) | `Papers.arxiv_2408_10005.ModifiedSimplexGriesmer` | `generalizedHammingWeight_modifiedSimplexCode1`, `hammingMinDist_modifiedSimplexCode1`, `isRGriesmerCode_one_modifiedSimplexCode1`, `subcodeSupportWeightDist_modifiedSimplexCode1`, `card_modifiedSimplex1Z_le_one`, `weightDistribution_modifiedSimplexCode1_weight`, `exists_modifiedSimplexGriesmerCode`, `ncard_support_subcodeSupportWeightDist_modifiedSimplexCode1_le`, `example36_parameters_and_griesmer`, `example36_table1_C1`, `example36_table1_C2` |
| Sec. 3.2 Part 1 (Construction, Theorem 3.7(b),(c),(e)) | `Papers.arxiv_2408_10005.ModifiedSimplexRGriesmer` | `ModifiedSimplex2Idx`, `modifiedSimplexGen2`, `modifiedSimplexCode2`, `generalizedHammingWeight_modifiedSimplexCode2`, `hammingMinDist_modifiedSimplexCode2`, `isRGriesmerCode_modifiedSimplexCode2` |
| Sec. 3.2 Part 2 (Theorem 3.7(a),(d), Corollary 3.9, Example 3.10, Table 2) | `Papers.arxiv_2408_10005.ModifiedSimplexRGriesmerSSWD` | `modifiedSimplex2Z`, `modifiedSimplex2SSWD`, `subcodeSupportWeightDist_modifiedSimplexCode2`, `exists_modifiedSimplexRGriesmerCode`, `ncard_support_subcodeSupportWeightDist_modifiedSimplexCode2_le`, `example310_parameters_and_optimality`, `example310_table2_C1`, `example310_table2_C2` |
| Sec. 4 Part 1 (Modified Solomon–Stiffler construction) | `Papers.arxiv_2408_10005.ModifiedSolomonStiffler` | `coordSubspace`, `mssSubspace1`, `mssSubspace2`, `mssSubspace3`, `modifiedSolomonStifflerCode`, `colMemSubspaceCount_modifiedSolomonStifflerGen`, `card_modifiedSolomonStifflerIdx`, `finrank_modifiedSolomonStifflerCode` |
| Sec. 4 Part 2 (Theorem 4.2(c) & minimum distance) | `Papers.arxiv_2408_10005.ModifiedSolomonStifflerGHW` | `generalizedHammingWeight_modifiedSolomonStifflerCode`, `hammingMinDist_modifiedSolomonStifflerCode` |
| Sec. 4 Part 3 (Lemma 4.1, Theorem 4.2(a),(b),(d),(e), Corollary 4.4, Example 4.5, Table 3) | `Papers.arxiv_2408_10005.ModifiedSolomonStifflerSSWD` | `lemma41a`–`lemma41d`, `subcodeSupportWeightDist_modifiedSolomonStifflerCode`, `weightDistribution_modifiedSolomonStifflerCode_lt`, `weightDistribution_modifiedSolomonStifflerCode_eq`, `isRGriesmerCode_modifiedSolomonStifflerCode`, `exists_modifiedSolomonStifflerCode`, `ncard_support_subcodeSupportWeightDist_modifiedSolomonStifflerCode_le`, `example45_C1_parameters_and_table3`, `example45_C2_parameters_and_table3`, `example45_C2_sswd_one_six_erratum` |
| Sec. 5 Part 1 (Simplex complement GRS construction & Theorem 5.1) | `Papers.arxiv_2408_10005.SimplexComplementGRS` | `rsColumnVec`, `rsPoint`, `simplexComplementGRSCode`, `generalizedHammingWeight_simplexComplementGRSCode`, `hammingMinDist_simplexComplementGRSCode`, `subcodeSupportWeightDist_simplexComplementGRSCode`, `isRGriesmerCode_simplexComplementGRSCode_of_lt`, `isRGriesmerCode_simplexComplementGRSCode_of_eq`, `weightDistribution_simplexComplementGRSCode` |
| Sec. 5 Part 2 (Corollary 5.2, Example 5.3, Table 4) | `Papers.arxiv_2408_10005.SimplexComplementGRSSSWD` | `subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_one`, `subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two`, `subcodeSupportWeightDist_simplexComplementGRSCode_finrank_sub_two_div`, `subcodeSupportWeightDist_simplexComplementGRSCode_finrank`, `example53_C1_table4`, `example53_C2_table4` |
| Formalization notes counterexamples | `Papers.arxiv_2408_10005.SourceErrata` | `erratum_remark38_card_Z`, `erratum_thm42c_proof_witness_subspace`, `erratum_thm42ab_caseIV_table`, `erratum_remark43_card_Z`, `erratum_example45_table3_C2`, `erratum_thm51b_exponent_and_cutoff`, `erratum_thm51d_zero_weight`, `erratum_cor52a_overlap`, `erratum_cor52b_shift` |
| Root re-export | `Papers.arxiv_2408_10005` | Re-exports all paper modules |
