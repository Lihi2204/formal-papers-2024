# On the spectrum of generalized $H$-join operation constrained by indexing maps -- I

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of R. Ganeshbabu and G. Arunkumar, *"On the spectrum of generalized $H$-join operation constrained by indexing maps -- I"* (`arXiv:2402.10557`), built under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom pillars.

## Formalization Notes

This document records verified statement discrepancies encountered while formalizing `main.tex` (`arXiv:2402.10557`), together with their Lean 4 counterexample witnesses in `Papers/arxiv_2402_10557/Errata.lean` (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) and their adjusted formulations in the main formalization modules.

### 1. Figures 3–4 and Worked Examples (`main.tex:346–348, 919–920, 960, 1263–1265`)

- **Component 2 in `fig:figure-3` (`main.tex:346–348`) and `fig:figure-4` (`main.tex:1263–1265`)**: The TikZ edge specifications attach vertex `2A` to `2B`, `2C`, and `2D` (forming a star $K_{1,3}$), whereas the surrounding text and captions describe $P_4$. Both graph variants (`ex1GraphsP4` and `ex1GraphsTikZ`) are formalized and verified in `Papers/arxiv_2402_10557/Examples.lean` (`ex1_eq_disconnected_join`, `ex1_tikz_eq_disconnected_join`, `ex5_hGenJoin_eq_hmJoin`).
- **Notation slips in Examples 3–4**: `main.tex:919–920` prints $x$ in place of $\lambda$ in $\Gamma_2$, and `main.tex:960` lists $I_1, I_2, I_3, I_4$ for the 3-vertex base graph $H = P_3$ (where three maps $I_1, I_2, I_3$ are defined and used).

### 2. Generalized Helm and Generalized Web Families (`main.tex:421, 425–427`)

- **Generalized helm graph $H_n^m$ (`main.tex:421`)**: The text describes $H_n^m$ as a $(K_2)_3$-join of $W_n$ and $n P_{m+1}$ assigning label $1$ to all $n$ cycle vertices of $W_n$ and all $n$ attachment vertices of $n P_{m+1}$. That creates a complete bipartite join $K_{n,n}$ ($n^2$ inter-block edges) rather than $n$ matching bridges.
  - **Counterexample**: `Papers.arxiv_2402_10557.erratum_genHelm_not_k2_3` (`Errata.lean`) proves that for $n = 3, m = 1$, `genHelmGraph 3 1` has `12` edges while the literal $(K_2)_3$-join has `18` edges, so they are not isomorphic.
  - **Formalization**: `genHelmGraph_hmJoin_iso` (`Families.lean`) realizes `genHelmGraph n m` as a $(K_2)_{n+2}$-join assigning distinct labels `0, ..., n - 1` to the $n$ bridges.
- **Generalized web graph $W(t, n)$ (`main.tex:425–427`)**: Line 425 states $|V(W(t, n))| = (t + 1)n + 1$, whereas line 427 writes $W(t, n)$ as a $(P_{t+2})_{n+1}$-join of $W_n$, $t$ copies of $C_n$, and $\overline{K_n}$ ($t + 2$ blocks totaling $(t + 2)n + 1$ vertices).
  - **Counterexample**: `Papers.arxiv_2402_10557.erratum_genWeb_not_pt_plus_two` (`Errata.lean`) proves for $t = 2, n = 3$ that `genWebGraph 2 3` has `10` vertices while any $(P_4)_4$-join on the literal $4$-block family has `13` vertices.
  - **Formalization**: `genWebGraph_hmJoin_iso` (`Families.lean`) uses $t - 1$ intermediate copies of $C_n$ (matching $W(1, n) \cong H_n$) to realize $W(t, n)$ as a $(P_{t+1})_{n+1}$-join.

### 3. Label Reduction (`main.tex:1102, 1124, 1143–1150`)

- **Component index bound (`main.tex:1102`)**: Situation 2 writes $i \in [m]$ and $j \in [m] \setminus \{i\}$ for component indices; the intended index set is $[k] = V(H)$.
- **Deleted-column coupling matrices vs. $H_{m-1}$-joins (`main.tex:1124`)**: Deleting a column $c \in l(F)$ from each $E_i$ yields a partial $0/1$ matrix $E'_i$ whose rows for vertices mapped to $c$ are zero, so $G$ need not be an $H_{m-1}$-join on the same factor graphs.
  - **Counterexample**: `Papers.arxiv_2402_10557.erratum_reduction_no_hmJoin_same_factors` (`Errata.lean`) constructs a $(K_2)_3$-join of $\{P_2, P_2\}$ with `2` unique-block labels and `3` edges, whereas every $(K_2)_2$-join of $\{P_2, P_2\}$ has `2`, `4`, or `6` edges.
  - **Formalization**: `dropLabelsMatrix` (`UniversalAndReduction.lean`) formalizes the truncated coupling matrices and proves `\eqref{reduced}` (`hmJoin_adjMatrix_dropLabel`, `hmJoin_adjMatrix_dropLabels`, `hmJoin_adjMatrix_dropReducible`).
- **Reduced label count and multiplicity bound (`main.tex:1143–1150`)**: Lines 1143 and 1147 write $m_d = |l(F)|$ and $m'_d = |F'|$ instead of the surviving label counts $m - |l(F)|$ and $m - |F'|$ (for which $m \ge m_d \ge m'_d$ holds), and line 1150 asserts $\lambda \in \sigma(A(G))$ with multiplicity at least $\mathrm{mult}_i(\lambda) - m'_d$ without assuming $\mathrm{mult}_i(\lambda) > m'_d$.
  - **Counterexample**: `Papers.arxiv_2402_10557.erratum_reduced_mult_literal` (`Errata.lean`) exhibits $H = K_2, G_0 = G_1 = P_2, I_0 = I_1 = \mathrm{id}$, where $F' = \emptyset$ (literal $m'_d = 0$, surviving count `2`), `1` is an $E_0$-main eigenvalue of $P_2$ of multiplicity `1`, yet `1` is not an eigenvalue of $C_4$.
  - **Formalization**: `reducedLabelCard = m - |F'|` and `hmJoin_eigenvalueMultiplicity_main_ge_reduced` (`UniversalAndReduction.lean`) state the sharp $\mathbb{Z}$-valued bound.

### 4. Universal Adjacency Matrix and Spectra (`main.tex:1153–1209`)

- **Laplacian and Seidel parameter tuples (`main.tex:1153`)**: The tuples `(1, 0, 0, -1)` and `(-2, 1, 1, 0)` produce $-L(G)$ and $S(G) + 2I$ rather than $L(G) = D(G) - A(G)$ and $S(G) = J - I - 2A(G)$ from `main.tex:243` (`erratum_universal_params` in `Errata.lean`; repaired to `(-1, 0, 0, 1)` and `(-2, -1, 1, 0)` in `Defs.lean`).
- **Missing factor $\alpha$ in `\eqref{unis}` and `\widetilde{U}` (`main.tex:1157–1180`)**: Off-diagonal coupling blocks omit the scalar factor $\alpha$ (`erratum_universal_offdiag_missing_alpha` in `Errata.lean`; repaired in `hmJoin_universalAdjMatrix` and `hmJoin_universal_zero_gamma_ratFunc_det`).
- **Non-main multiplicity inequality (`main.tex:1188`)**: Bullet 1 writes exact multiplicity $\mathrm{mult}_i(\lambda)$ instead of "at least $\mathrm{mult}_i(\lambda)$" (`erratum_universal_nonmain_strict_lt` in `Errata.lean`, where $-1$ has multiplicity `1` in $P_2$ and `3` in $P_2 \vee P_2 \cong K_4$; repaired in `hmJoin_universal_zero_gamma_multiplicity_nonmain_ge`).
- **Laplacian and signless Laplacian diagonal blocks (`main.tex:1196–1208`)**: Lines 1196–1199 write $L(G_i) - \mathcal{D}_i$ for $L(G) = D(G) - A(G)$ ($\delta = 1$) instead of $L(G_i) + \mathcal{D}_i$, and lines 1204–1207 write $L(G_i) + \mathcal{D}_i$ for $Q(G)$ instead of $Q(G_i) + \mathcal{D}_i$ (lines 1190, 1200, 1208 also write $\Phi'(\lambda)$ alongside $\Phi_1, \Phi_2, \Phi_3$). Counterexamples: `erratum_lap_minus_D` and `erratum_signless_uses_L` (`Errata.lean`); repaired in `UniversalAndReduction.lean`.

### 5. $H$-Generalized Join Matrix Forms and Cospectrality (`main.tex:1336–1441`)

- **Missing off-diagonal `H.adjMatrix i j`, `\alpha`, `\gamma`, selective degree shift, and product range (`main.tex:1336–1387`)**:
  - Equations `\eqref{reducedcons}` (`main.tex:1336–1348`) and `main.tex:1362–1367` omit the base-graph adjacency factor `H.adjMatrix i j` (and `\alpha`) on off-diagonal blocks (`erratum_hGenJoin_offdiag_missing_H_and_alpha` in `Errata.lean`).
  - Equation `\eqref{obscons}` (`main.tex:1360`), `main.tex:1362–1367`, and `\eqref{Gamma}` (`main.tex:1381–1387`) shift all vertices by $\delta w_i I_{n_i}$ rather than shifting only $v \in S_i$ (`δ • genJoinDegShift`), omit $\gamma$ and $\alpha H_{ij}$ in the reduced determinant, and take the product over $1 \le i \le k - 1$ rather than $1 \le i \le k$ (`erratum_hGenJoin_degShift_and_Gamma` in `Errata.lean`).
  - Amended in `GeneralizedJoin.lean` (`hGenJoin_adjMatrix`, `hGenJoin_degree_eq`, `hGenJoin_universalAdjMatrix`, `hGenJoin_universal_ratFunc_det`).
- **Theorem `\ref{cospcor}` parts (3)–(4) (`main.tex:1440–1441`)**: When $\delta \neq 0$ and $S_i \subsetneq V(G_i)$, testing cospectrality and main functions on $L(G_i)$ or $U(G_i) + \delta w_i I_{n_i}$ does not ensure cospectrality of the $H$-generalized joins.
  - **Counterexample**: `Papers.arxiv_2402_10557.erratum_cospcor_parts3_4` (`Errata.lean`) verifies all literal hypotheses of both parts (3) and (4) on $H = K_2$, $G_0 = G'_0 = P_2 \sqcup \overline{K_2}$, $G_1 = G'_1 = K_1$, $S_0 = V(P_2)$, $S'_0 = V(\overline{K_2})$, $S_1 = S'_1 = V(K_1)$, and $L = U(-1, 0, 0, 1)$, while proving that the resulting $H$-generalized joins are not Laplacian-cospectral.
  - **Formalization**: `hGenJoin_areCospectral_lap_repaired`, `hGenJoin_areCospectral_lap_of_univ`, `hGenJoin_areCospectral_universal_repaired`, and `hGenJoin_areCospectral_universal_of_univ` (`GeneralizedJoin.lean`) establish the exact criteria on the shifted blocks $L(G_i) + \mathcal{D}_i$ and $U(G_i) + \delta \mathcal{D}_i$ (and the unshifted case $S_i = V(G_i)$).

## Source & Attribution

- **Title**: *On the spectrum of generalized H-join operation constrained by indexing maps -- I*
- **Author(s)**: R. Ganeshbabu, G. Arunkumar
- **Copyright**: Copyright © 2024 R. Ganeshbabu, G. Arunkumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10557 (`arXiv:2402.10557v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Overview

All definitions, intermediate lemmas, propositions, theorems, corollaries, remarks, and worked examples (`Examples 1–5`, including Figures 3–4) from Sections 1–4 of `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including direct proofs of the cited external results (`[msg]` Theorem 2, `[peter]` Lemma 2.1, `[sachs]` Theorem 0.2, `[cons]` Lemma 1 and Theorem 1).

Where `main.tex` contains literal statement discrepancies (e.g., parameter counts in the generalized helm and generalized web families, deleted-label matrix semantics and reduced label counts in Subsection 3.2, universal/Laplacian/signless-Laplacian sign and coupling shifts in Subsection 3.3, and degree-shift hypotheses in Section 4 cospectrality), the formalization proves both explicit counterexamples to the literal claims (in `Errata.lean`, summarized in `## Formalization Notes`) and sharp amended theorems along with all downstream results.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2402_10557.Defs` | Sec. 1, Subsec. 2.1, 2.3, 2.4 | `hmJoin`, `indexingMatrix`, `hmJoin_adjMatrix`, `universalAdjMatrix`, `IsEMainEigenvalue`, `IsENonMainEigenvalue`, `scalarMainFunc`, `ratMainFunc` |
| `Papers.arxiv_2402_10557.Families` | Subsec. 2.2 | `boxProd_hmJoin_iso_left`, `generalizedPetersen_hmJoin_iso`, `wheelGraph_hmJoin_iso`, `genHelmGraph_hmJoin_iso`, `genWebGraph_hmJoin_iso`, `lollipopGraph_hmJoin_iso`, `tadpoleGraph_hmJoin_iso` |
| `Papers.arxiv_2402_10557.DeterminantFormula.BlockAlgebra` | Subsec. 2.3 (`premain`), Subsec. 3.1 (`lem2`, `lem3`, `mainn`) | `det_fromBlocks_topLeft_unit`, `det_one_add_mul_comm'`, `premain_det_ratFunc`, `blockWeightJoin_det_ratFunc`, `hmJoin_charpoly_ratFunc` |
| `Papers.arxiv_2402_10557.DeterminantFormula.SpectralPhiPoly` | Subsec. 3.1 (Rem. `\ref{defnfg}`, `\eqref{4.7}`–`\eqref{4.8}`) | `eigenspaceProj_mul_ne_zero_iff_isEMainEigenvalue`, `ratMainFuncDiag_eq_sum_isEMainEigenvalue`, `mainMinimalPoly`, `PhiPoly`, `hmJoin_charpoly_mul_eq` |
| `Papers.arxiv_2402_10557.DeterminantFormula` | Subsec. 3.1 (Thm. `\ref{mainnn}`) | `carriedMultiplicity`, `hmJoin_eigenvalueMultiplicity_nonmain_ge`, `hmJoin_eigenvalueMultiplicity_main_ge`, `hmJoin_remaining_root_Phi` |
| `Papers.arxiv_2402_10557.UniversalAndReduction` | Subsec. 3.2, Subsec. 3.3 | `dropLabelsMatrix`, `reducedLabelCard`, `hmJoin_adjMatrix_dropReducible`, `hmJoin_eigenvalueMultiplicity_main_ge_reduced`, `hmJoin_universalAdjMatrix`, `hmJoin_lapMatrix_*`, `hmJoin_signlessLapMatrix_*` |
| `Papers.arxiv_2402_10557.GeneralizedJoin` | Sec. 4 (`hGenJoin`, `[cons]`, `\eqref{Gamma}`, `\ref{maincorollary}`, `\ref{cospcor}`) | `hGenJoin`, `hGenJoin_eq_hmJoin`, `IsKTauRegularSet`, `isNonMain_iff_of_isKTauRegularSet`, `mem_spectrumMultiset_hGenJoin_of_isKTauRegularSet`, `hGenJoin_universal_ratFunc_det`, `hGenJoin_areCospectral_adj`, `hGenJoin_areCospectral_seidel`, `hGenJoin_areCospectral_lap_repaired`, `exists_infinite_noniso_cospectral_hGenJoin_family` |
| `Papers.arxiv_2402_10557.Errata` | Verified source discrepancies | `erratum_genHelm_not_k2_3`, `erratum_genWeb_not_pt_plus_two`, `erratum_reduction_no_hmJoin_same_factors`, `erratum_reduced_mult_literal`, `erratum_universal_params`, `erratum_universal_offdiag_missing_alpha`, `erratum_universal_nonmain_strict_lt`, `erratum_lap_minus_D`, `erratum_signless_uses_L`, `erratum_hGenJoin_offdiag_missing_H_and_alpha`, `erratum_hGenJoin_degShift_and_Gamma`, `erratum_cospcor_parts3_4` |
| `Papers.arxiv_2402_10557.Examples` | Examples 1–5, Figures 3–4 | `ex1_eq_disconnected_join`, `ex1_tikz_eq_disconnected_join`, `ex2_adjMatrix`, `ex3_charpoly`, `ex3_neg_one_carried_multiplicity`, `ex4_charpoly`, `ex4_zero_carried_multiplicity`, `ex5_hGenJoin_eq_hmJoin` |

## Verification

Built and checked on a frozen `HEAD` under `leanprover/lean4:v4.36.0` using:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_10557'
lake exe axioms --module 'Papers.arxiv_2402_10557'
```
