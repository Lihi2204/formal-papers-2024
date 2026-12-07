# On Oliver's $p$-Group Conjecture for Sylow Subgroups of Unitary Groups (`arXiv:2412.02195v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Oliver's $p$-group conjecture for Sylow subgroups of unitary groups*
- **Author(s)**: Xingzhong Xu
- **Copyright**: Copyright © 2024 Xingzhong Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.02195 (`arXiv:2412.02195v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Summary

The paper proves that Oliver's $p$-group conjecture $J(S) \le \mathfrak{X}(S)$ (Conjecture 1.1) holds for every Sylow $p$-subgroup $S$ of the finite unitary group $\mathrm{U}_n(\mathbb{F}_q)$ whenever $p \ge 5$ is prime and $q = p_0^f$ ($f \ne 0$) is any prime power (Theorem 1.2):

1. **General background on the Oliver subgroup (Section 2)**:
   - Formalized in `PaperLib.GroupTheory.PGroup.OliverSubgroup`: the $p$-rank $\mathrm{rk}_p(G)$ (`Subgroup.pRank`), the Thompson subgroup $J(G)$ (`Subgroup.thompsonSubgroup`), iterated commutators $[H_1, H_2; k]$ (`Subgroup.iterCommutator`), $Q$-series (`Subgroup.IsQSeries`, `Subgroup.AdmitsQSeries`), the Oliver subgroup $\mathfrak{X}(S)$ (`Subgroup.oliverSubgroup`), and Oliver's conjecture (`Group.OliverPGroupConjecture`).
   - Proves the structural lemmas of Section 2 under standard Lean axioms: $C_S(\mathfrak{X}(S)) = Z(\mathfrak{X}(S))$ (Lemma 2.3), the $Q$-series extension criterion via $[\Omega_1(C_S(\mathfrak{X}(S))), Q; p-1] = 1$ (Lemma 2.4), inclusion of normal abelian subgroups (Theorem 2.5), and preservation of elementary abelianness of $J(P \wr C_p)$ under regular wreath products by cyclic groups of odd prime order $p$ (Theorem 2.6).

2. **Skew-diagonal forms and unitary group orders (Section 3, introductory part)**:
   - Formalized in `Papers.arxiv_2412_02195.FlipTranspose`: the skew-diagonal matrix $Q_m$, the flip-transpose $B^F = Q_m B^T Q_m$, persymmetry, skew-persymmetry, and Proposition 3.1; the Frobenius conjugation automorphism on $\mathbb{F}_{q^2}$, conjugate-skew-persymmetric and $\alpha$-conjugate-skew-persymmetric matrices, the anti-diagonal unitary group $\Gamma_n(Q_n, \mathbb{F}_{q^2}) \simeq^* \mathrm{U}_n(\mathbb{F}_q)$, and the exact group order $|\mathrm{U}_n(\mathbb{F}_q)| = q^{n(n-1)/2} \prod_{i=1}^n (q^i - (-1)^i)$.

3. **Even-dimensional unitary groups in defining characteristic $n = 2m$, $q = p^f$ (Section 3.1)**:
   - Formalized in `Papers.arxiv_2412_02195.EvenUnitarySylow`: the lower unitriangular Sylow $p$-subgroup $\mathcal{S} \le \Gamma_{2m}(Q_{2m}, \mathbb{F}_{q^2})$ and its $2 \times 2$ block parametrization $X_{D,P}$ of order $q^{m(2m-1)}$ (Theorem 3.2), the semidirect product decomposition $\mathcal{S} \simeq^* \mathcal{A} \rtimes \mathcal{D}$ (Theorem 3.3), the self-centralizing property $C_{\mathcal{S}}(\mathcal{A}) \le \mathcal{A}$ for $m \ge 2$ (Theorem 3.4), and $\mathfrak{X}(\mathcal{S}) = \mathcal{S}$ for $p \ge 5$ (Theorem 3.5).

4. **Odd-dimensional unitary groups in defining characteristic $n = 2m + 1$, $q = p^f$ (Section 3.2)**:
   - Formalized in `Papers.arxiv_2412_02195.OddUnitarySylow` and `Papers.arxiv_2412_02195.OddUnitaryOliver`: the lower unitriangular Sylow $p$-subgroup $\mathcal{S}_{2m+1} \le \Gamma_{2m+1}(Q_{2m+1}, \mathbb{F}_{q^2})$, its $3 \times 3$ block parametrization $X_{D,P,\alpha}$, and its order $q^{m(2m+1)}$ (Theorem 3.6); the normal subgroups $\mathcal{A}_0 \le \mathcal{A} \trianglelefteq \mathcal{S}_{2m+1}$, commutator formula, and semidirect product $\mathcal{S}_{2m+1} \simeq^* \mathcal{A} \rtimes \mathcal{D}$ (Theorem 3.7); the centralizer bound $C_{\mathcal{S}_{2m+1}}(\mathcal{A}) \le \mathcal{A}_0$ for $m \ge 2$ (Theorem 3.8); and $\mathfrak{X}(\mathcal{S}_{2m+1}) = \mathcal{S}_{2m+1}$ for $p \ge 5$ (Theorem 3.9).

5. **Coprime characteristic $p \nmid q$ and Main Theorem (Section 1)**:
   - Formalized in `Papers.arxiv_2412_02195.CoprimeSylow` and `Papers.arxiv_2412_02195.MainTheorem`: Weir's decomposition of a Sylow $p$-subgroup $S \le \mathrm{U}_n(\mathbb{F}_q)$ ($p \nmid q$, $p$ odd) as a direct product of iterated wreath products $C_{p^r} \wr C_p \wr \cdots \wr C_p$, elementary abelianness of $J(S)$ via Theorem 2.6, and the unified proof of Theorem 1.2 (`thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup` and `thompsonSubgroup_le_oliverSubgroup_sylow_unitarySubgroup`) for all $n \in \mathbb{N}$, $p \ge 5$, and prime powers $q = p_0^f$ ($f \ne 0$).

## Paper-to-Module Mapping

| Paper Statement | Lean Module | Key Declarations |
| --- | --- | --- |
| Conjecture 1.1 | `PaperLib.GroupTheory.PGroup.OliverSubgroup` | `Group.OliverPGroupConjecture` |
| Definition 2.1, Remark 2.2 | `PaperLib.GroupTheory.PGroup.OliverSubgroup` | `Subgroup.IsQSeries`, `Subgroup.AdmitsQSeries`, `Subgroup.oliverSubgroup` |
| Lemma 2.3 | `PaperLib.GroupTheory.PGroup.OliverSubgroup` | `Subgroup.centralizer_oliverSubgroup_le` |
| Lemma 2.4 | `PaperLib.GroupTheory.PGroup.OliverSubgroup` | `Subgroup.le_oliverSubgroup_of_iterCommutator_ohm_eq_bot` |
| Theorem 2.5 | `PaperLib.GroupTheory.PGroup.OliverSubgroup` | `Subgroup.le_oliverSubgroup_of_normal_isMulCommutative` |
| Theorem 2.6 | `PaperLib.GroupTheory.PGroup.OliverSubgroup` | `Subgroup.thompsonSubgroup_regularWreathProduct_zmod` |
| Proposition 3.1 | `Papers.arxiv_2412_02195.FlipTranspose` | `skewDiagMatrix_mul_self`, `isPersymmetric_iff_skewDiag_mul_isSymm`, `isSkewPersymmetric_iff_skewDiag_mul_isSkewSymm`, `skewDiag_mul_transpose_mul_skewDiag`, `flipTranspose_mul`, `flipTranspose_inv` |
| $\Gamma_n(Q_n, \mathbb{F}_{q^2}) \cong \mathrm{U}_n(\mathbb{F}_q)$ & Order | `Papers.arxiv_2412_02195.FlipTranspose` | `nonempty_antiDiagUnitaryGroup_mulEquiv_unitaryGroup`, `natCard_unitaryGroup`, `natCard_antiDiagUnitaryGroup` |
| Theorem 3.2 | `Papers.arxiv_2412_02195.EvenUnitarySylow` | `mem_evenLowerUnitriangularUnitary_iff_exists_block`, `natCard_evenLowerUnitriangularUnitary`, `nonempty_evenLowerUnitriangularUnitary_mulEquiv_sylow` |
| Theorem 3.3 | `Papers.arxiv_2412_02195.EvenUnitarySylow` | `evenBlockElem_mul`, `evenBlockElem_inv`, `evenBlockElem_commutator`, `evenLowerUnitriangularUnitaryMulEquivSemidirect` |
| Theorem 3.4 | `Papers.arxiv_2412_02195.EvenUnitarySylow` | `centralizer_evenNormalAbelianSubgroup_le` |
| Theorem 3.5 | `Papers.arxiv_2412_02195.EvenUnitarySylow` | `oliverSubgroup_evenLowerUnitriangularUnitary_eq_top` |
| Theorem 3.6 | `Papers.arxiv_2412_02195.OddUnitarySylow` | `mem_oddLowerUnitriangularUnitary_iff_exists_block`, `natCard_oddLowerUnitriangularUnitary`, `nonempty_oddLowerUnitriangularUnitary_mulEquiv_sylow` |
| Theorem 3.7 | `Papers.arxiv_2412_02195.OddUnitaryOliver` | `commutator_oddNormalAbelianSubgroupA0_oddNormalSubgroupA`, `commutator_oddNormalAbelian_eq_commutator_complement`, `oddLowerUnitriangularUnitaryMulEquivSemidirect` |
| Theorem 3.8 | `Papers.arxiv_2412_02195.OddUnitaryOliver` | `centralizer_oddNormalSubgroupA_le` |
| Theorem 3.9 | `Papers.arxiv_2412_02195.OddUnitaryOliver` | `oliverSubgroup_oddLowerUnitriangularUnitary_eq_top`, `thompsonSubgroup_le_oliverSubgroup_oddUnitary_sylow` |
| Theorem 1.2 (coprime case) | `Papers.arxiv_2412_02195.CoprimeSylow` | `exists_sylow_unitaryGroup_mulEquiv_pi_cyclicWreathTower_of_coprime`, `thompsonSubgroup_isElemAbelian_sylow_unitaryGroup_of_coprime`, `thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup_of_coprime` |
| Theorem 1.2 (Main Theorem) | `Papers.arxiv_2412_02195.MainTheorem` | `thompsonSubgroup_le_oliverSubgroup_evenUnitary_sylow`, `thompsonSubgroup_le_oliverSubgroup_sylow_unitaryGroup`, `thompsonSubgroup_le_oliverSubgroup_sylow_unitarySubgroup` |
