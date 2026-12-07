# Unifying Adjacency, Laplacian, and Signless Laplacian Theories (`arXiv:2406.06922v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2406.06922v1` (*Unifying adjacency, Laplacian, and signless Laplacian theories* by Aniruddha Samanta, Deepshikha, and Kinkar Chandra Das, submitted 2024-06-10).

## Scope

Every compiled definition, remark, lemma, proposition, theorem, and corollary in Sections 1–5 of `arXiv:2406.06922v1` (`main.tex` up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2406_06922` on canonical `SimpleGraph` and `Matrix` carriers **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero conditional conjecture assumptions. Five boundary and exponent discrepancies in `arXiv:2406.06922v1` are accompanied by amended theorems and compiling counterexamples documented in `## Formalization Notes`.

## Formalization Notes

The notes below record five statement discrepancies encountered while formalizing `arXiv:2406.06922v1` (*Unifying adjacency, Laplacian, and signless Laplacian theories* by Aniruddha Samanta, Deepshikha, and Kinkar Chandra Das, 2024-06-10; `main.tex`). Throughout `main.tex` (line 77), $G$ denotes a finite simple undirected graph on $n$ vertices with $m$ edges. For each note below, `Papers/arxiv_2406_06922/Errata.lean` provides a machine-checked counterexample to the literal printed wording on `SimpleGraph` carriers, and the corresponding main module proves the amended statement under standard Lean axioms.

---

### 1. Non-Edgeless Hypothesis $m > 0$ in the Laplacian Lower Bound (Corollary 4.2)

- **Source location**: `arXiv:2406.06922v1`, Section 4.2, Corollary 4.2 (`main.tex`, lines 567–570; proof at lines 572–578).
- **Printed statement**: Let $G$ be a graph of order $n$ with $m$ edges and maximum degree $\Delta$. Then $\mu_1(G) \ge \Delta + 1$. If $G$ is connected, equality holds if and only if $\Delta = n - 1$.
- **Note**: The proof (`main.tex:572–575`) specializes Theorem 4.3 (`main.tex:456–472`) at $\alpha = 0$ and divides by $\Delta(\Delta + 1)$, where Theorem 4.3 explicitly assumes that $G$ has at least one edge ($m \ge 1$, hence $\Delta \ge 1$). When $G$ is edgeless ($m = 0$, $\Delta = 0$), $L(G) = 0$ so $\mu_1(G) = 0 < 1 = \Delta + 1$. Moreover, on the $1$-vertex graph $G = K_1$ ($n = 1, m = 0$), $G$ is connected and satisfies $\Delta = 0 = n - 1$, yet $\mu_1(K_1) = 0 \ne \Delta + 1 = 1$. (Compare the classical Grone–Merris bound for graphs with at least one edge in Z. Stanić, *Inequalities for Graph Eigenvalues*, 2015, cited at `main.tex:591`.)
- **Formalized resolution**:
  - Amended theorems (`LargestEigenvalue.lean`): `maxDegree_add_one_le_lapMatrixEigenvalues_zero` (with `he : G.edgeFinset.Nonempty`) and `Connected.lapMatrixEigenvalues_zero_eq_maxDegree_add_one_iff` (with `hG : G.Connected` and `he : G.edgeFinset.Nonempty`).
  - Counterexamples (`Errata.lean`): `cor42_counterexample_fin_one` (`⊥ : SimpleGraph (Fin 1)`, connected with $\Delta = n - 1 = 0$ and $\mu_1 = 0 < 1$) and `cor42_counterexample_fin_two` (`⊥ : SimpleGraph (Fin 2)`, with $\mu_1 = 0 < 1$).

---

### 2. Boundary Conditions $\alpha \ne 1/2$ and $a, b \ge 1$ in the Connected Bipartite Upper Bound (Theorem 4.5)

- **Source location**: `arXiv:2406.06922v1`, Section 4.2, Theorem 4.5, Eq. (12) (`main.tex`, lines 659–666; proof at lines 668–749).
- **Printed statement**: For non-negative integers $a, b$ and $\alpha \in [0, 1]$, let $G = (U, W, E)$ be a connected bipartite graph with $\lvert U \rvert = a$ and $\lvert W \rvert = b$. Then $\lambda_1(B_\alpha(G)) \le f_\alpha(a, b)$, with equality if and only if $G \cong K_{a, b}$.
- **Note**: Two boundary cases affect the equality characterization $\lambda_1(B_\alpha(G)) = f_\alpha(a, b) \iff G \cong K_{a, b}$:
  1. **Diagonal point $\alpha = 1/2$**: As noted at `main.tex:668`, $B_{1/2}(G) = \frac{1}{2} D(G)$, so $\lambda_1(B_{1/2}(G)) = \frac{1}{2}\Delta(G)$ while $f_{1/2}(a, b) = \frac{1}{2}\max(a, b)$ (the proof in `main.tex:673–743` only analyzes the equality case for $0 < \alpha < 1/2$ and $1/2 < \alpha < 1$). Any connected bipartite subgraph $G \subseteq K_{a, b}$ attaining maximum degree $\max(a, b)$ satisfies $\lambda_1(B_{1/2}(G)) = f_{1/2}(a, b)$ without being isomorphic to $K_{a, b}$. Concretely, the $4$-vertex path $P_4 \subset K_{2, 2}$ ($a = b = 2$, $m = 3$, connected) has $\Delta(P_4) = 2$ and $\lambda_1(B_{1/2}(P_4)) = 1 = f_{1/2}(2, 2)$, whereas $P_4 \not\cong K_{2, 2}$.
  2. **Degenerate empty part $b = 0$**: Line 659 defines $f_\alpha(a, b)$ for non-negative integers $a, b$. For $a = 1, b = 0$, $G = K_{1, 0} \cong K_1$ is connected and isomorphic to $K_{1, 0}$, yet at $\alpha = 0$ we have $\lambda_1(B_0(K_{1, 0})) = 0 < 1 = f_0(1, 0)$, so the converse implication ($G \cong K_{a, b} \implies \lambda_1(B_\alpha(G)) = f_\alpha(a, b)$) requires $a, b \ge 1$.
- **Formalized resolution**:
  - Amended theorems (`LargestEigenvalue.lean`): `bAlphaEigenvalues_zero_le_fAlpha` proves the upper bound $\lambda_1(B_\alpha(G)) \le f_\alpha(\lvert U \rvert, \lvert W \rvert)$ unconditionally for all connected spanning bipartite subgraphs $G \le K_{U, W}$ under `[Nonempty (U ⊕ W)]` and $\alpha \in [0, 1]$, and `bAlphaEigenvalues_zero_eq_fAlpha_iff` / `bAlphaEigenvalues_zero_eq_fAlpha_iff_nonempty_iso` prove equality if and only if $G = K_{U, W}$ (resp. $G \cong K_{U, W}$) under `[Nonempty U] [Nonempty W]`, `G.Connected`, and `α ≠ 1 / 2`.
  - Counterexamples (`Errata.lean`): `thm45_counterexample_path_four_half` (using `bipartitePathFour`, shown isomorphic to `pathGraph 4` in `bipartitePathFour_iso_pathGraph_four`) and `thm45_counterexample_empty_right` (`completeBipartiteGraph (Fin 1) Empty` at $\alpha = 0$).

---

### 3. Non-Edgeless Hypothesis $m > 0$ for Equality in the Bipartite Smallest-Eigenvalue Bound (Theorem 4.7)

- **Source location**: `arXiv:2406.06922v1`, Section 4.3, Theorem 4.7, Eq. (17) (`main.tex`, lines 800–806; proof at lines 808–833).
- **Printed statement**: Let $G$ be a bipartite graph of $n$ vertices with $m$ edges. For any $\alpha \in [0, 1]$, $\lambda_n(B_\alpha) \le \frac{2m}{n}(2 - 3\alpha)$, with equality if and only if either $\alpha = 2/3$, or $G$ is regular with $\alpha \ge 1/2$.
- **Note**: Unlike Theorem 4.6 (`main.tex:756`), which explicitly assumes $m > 0$, Theorem 4.7 omits $m > 0$. In `main.tex:821–823`, when $G$ is $r$-regular and $\alpha < 1/2$, the strict inequality $\alpha r < (2 - 3\alpha) r$ requires $r > 0$ (equivalently $m > 0$). When $m = 0$ ($r = 0$, e.g. the $2$-vertex edgeless bipartite graph $\overline{K_2}$), both $\lambda_n(B_\alpha(G))$ and $\frac{2m}{n}(2 - 3\alpha)$ vanish for every $\alpha \in [0, 1/2)$, including $\alpha = 0$.
- **Formalized resolution**:
  - Amended theorems (`SmallestEigenvalue.lean`): `bAlphaEigenvalues_last_le_of_isBipartite` proves the upper bound unconditionally for all nonempty finite bipartite graphs (including $m = 0$) and all $\alpha \in \mathbb{R}$, and `bAlphaEigenvalues_last_eq_of_isBipartite_iff` proves the equality characterization under `he : G.edgeFinset.Nonempty`.
  - Counterexample (`Errata.lean`): `thm47_counterexample_bot_fin_two_zero` (`⊥ : SimpleGraph (Fin 2)` at $\alpha = 0$).

---

### 4. Eigenvalue Multiplicity in the Class $\Lambda$ (Theorem 4.9)

- **Source location**: `arXiv:2406.06922v1`, Section 4.3, Theorem 4.9 (immediately following Theorem 4.8; `main.tex`, lines 837 and 908–911).
- **Printed statement**: Let $\Lambda$ be the class of regular $\chi$-partite graphs ($\chi \ge 3$) of degree $d$ on $n$ vertices with $n / \chi$ vertices in each color class such that every vertex has $\frac{d}{\chi - 1}$ neighbors in every other color class. If $G \in \Lambda$ and $\alpha \in [0, 1] \setminus \{1/2\}$, then $\mu = \frac{2m}{n}\frac{\chi(1 - \alpha) - \alpha}{\chi - 1}$ is an eigenvalue of $B_\alpha(G)$ with multiplicity $\chi - 1$.
- **Note**: For $G \in \Lambda$, the $\chi$ color-class test vectors span a $(\chi - 1)$-dimensional subspace of $\ker(B_\alpha(G) - \mu I)$, which guarantees multiplicity *at least* $\chi - 1$ (matching Theorem 5.1 of S. Liu, K. C. Das, S. Sun, and J. Shu, *Linear Algebra Appl.* 586 (2020) 347–376, cited at `main.tex:908`, which states multiplicity at least $\chi - 1$). Eigenvectors orthogonal to the color-class subspace can share the same eigenvalue $\mu$, raising its multiplicity strictly above $\chi - 1$. Specifically, consider the $3 \times 3$ rook's graph $G = K_3 \square K_3$ on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$:
  - $G$ has $n = 9$ vertices, $m = 18$ edges, is connected and $4$-regular, and has $\chi(G) = 3$ via the proper coloring $(i, j) \mapsto (i + j) \bmod 3$ (with clique $\{(0, 0), (0, 1), (0, 2)\}$ of size $3$). Each of the $3$ color classes has size $9 / 3 = 3$, and every vertex has $2 = \frac{4}{3 - 1}$ neighbors in each of the other two color classes, so $G \in \Lambda$.
  - Since $\mathrm{spec}(A(K_3)) = \{2^{(1)}, (-1)^{(2)}\}$, the Cartesian product has adjacency spectrum $\{4^{(1)}, 1^{(4)}, (-2)^{(4)}\}$, and hence $\mathrm{spec}(B_\alpha(K_3 \square K_3)) = \{4\alpha^{(1)}, (3 - 2\alpha)^{(4)}, (6 - 8\alpha)^{(4)}\}$.
  - For every $\alpha \in [0, 1] \setminus \{1/2\}$, $\mu = \frac{36}{9} \cdot \frac{3(1 - \alpha) - \alpha}{2} = 6 - 8\alpha$ is distinct from $4\alpha$ and $3 - 2\alpha$, so both its algebraic and geometric multiplicities equal $4 \ne 2 = \chi - 1$.
- **Formalized resolution**:
  - Amended theorem (`SmallestEigenvalue.lean`): `isInLambdaClass_eigenvalue_multiplicity_ge` proves that for every $G \in \Lambda$ (`IsInLambdaClass G`) and every $\alpha \in \mathbb{R}$, $\mu \in \mathrm{bAlphaSpectrum}\ G\ \alpha$ and both its geometric and algebraic multiplicities are at least $\chi - 1$.
  - Counterexample (`Errata.lean`): `rooksGraphThree`, `isInLambdaClass_rooksGraphThree`, and `thm49_counterexample_rooks_three`.

---

### 5. Minor-Order Exponent $k - c_2(H)$ in the Sachs-Type Coefficient Formula (Corollary 5.1)

- **Source location**: `arXiv:2406.06922v1`, Section 5, Corollary 5.1 (`main.tex`, lines 1004–1015).
- **Printed statement**: Let $\phi(B_\alpha) = \lambda^n + a_1 \lambda^{n-1} + \cdots + a_n$ be the characteristic polynomial of $B_\alpha(G)$. Then
  $$a_k = \sum_H (-1)^{p(H)} 2^{c(H)} (1 - \alpha)^{c_2(H)} (2\alpha - 1)^{n - c_2(H)} \prod_{v_i \in \mathcal{C}_2(H)} d_G(v_i),$$
  summed over all modified elementary subgraphs $H$ of $G$ with $k$ vertices.
- **Note**: As noted in the proof (`main.tex:1014`), $a_k$ equals $(-1)^k$ times the sum of all $k \times k$ principal minors of $B_\alpha(G)$. Applying the determinant formula of Theorem 5.1 (`main.tex:968–974`) to a $k \times k$ principal minor on a $k$-vertex subset $S \subseteq V(G)$ produces the factor $(2\alpha - 1)^{\lvert S \rvert - c_2(H)} = (2\alpha - 1)^{k - c_2(H)}$, rather than $(2\alpha - 1)^{n - c_2(H)}$. For $G = K_2$ ($n = 2, m = 1$, connected) at $k = 1$ and $\alpha = 0$, $\phi(B_0(K_2); \lambda) = \lambda(\lambda - 2) = \lambda^2 - 2\lambda$ has linear coefficient $a_1 = -2$; each of the two $1$-vertex modified elementary subgraphs $H$ has $p(H) = 1$, $c(H) = 0$, $c_2(H) = 1$, and $d_{K_2}(v) = 1$, so the exponent $k - c_2(H) = 0$ gives $(-1)^1 (1)^1 (-1)^0 (1) + (-1)^1 (1)^1 (-1)^0 (1) = -2$, whereas the printed exponent $n - c_2(H) = 1$ gives $+2$.
- **Formalized resolution**:
  - Amended theorem (`Determinant.lean`): `coeff_bAlphaCharpoly_eq` proves the coefficient formula with exponent `k - modElemVertCount H` over any commutative ring `R`.
  - Counterexample (`Errata.lean`): `cor51_counterexample_top_fin_two` (`⊤ : SimpleGraph (Fin 2)` at $k = 1$ and $\alpha = 0$).

## Source & Attribution

- **Title**: *Unifying adjacency, Laplacian, and signless Laplacian theories*
- **Author(s)**: Aniruddha Samanta, Deepshikha, Kinkar Chandra Das
- **Copyright**: Copyright © 2024 Aniruddha Samanta, Deepshikha, Kinkar Chandra Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06922 (`arXiv:2406.06922v1`, 2024-06-10); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations are exported through `Papers/arxiv_2406_06922.lean` inside `namespace Papers.arxiv_2406_06922`:

| Module | Source Coverage (`arXiv:2406.06922v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Section 1 (Definition 1.1, Remark 1.1) & Section 3 (Proposition 3.1) | `bAlphaMatrix`, `bAlphaCharpoly`, `bAlphaSpectrum`, `bAlphaEigenvalues`, `signlessLapEigenvalues`, `isReal_of_mem_spectrum_bAlphaMatrix_complex` |
| `Preliminaries.lean` | Section 2 (Lemma 2.1, Theorems 2.1–2.3, Corollary 2.1) | `edgeIncMatrix`, `eigenvalues₀_sub_add_le`, `maxLapEigenvalue_le_sup_edge_degree_sum`, `det_fromBlocks_schur₁₁`, `det_fromBlocks_schur₂₂` |
| `Irreducibility.lean` | Section 2 (Theorems 2.4–2.5) | `IsPermIrreducible`, `isPermIrreducible_iff_one_add_abs_pow_pos`, `IsIrreduciblyDiagDominant`, `posDef_of_isIrreduciblyDiagDominant` |
| `Rayleigh.lean` | Sections 3–4 (Eqs. (5) and (10)) | `dotProduct_bAlphaMatrix_mulVec`, `dotProduct_bAlphaMatrix_mulVec_eq_adj_add_lap`, Rayleigh quotient bounds and eigenvector characterizations |
| `PosSemidef.lean` | Section 3 (Theorems 3.1–3.4, Corollaries 3.1–3.3, Proposition 3.2) | `abs_bAlphaEigenvalues_sub_le`, `uniformContinuousOn_bAlphaEigenvalues`, `betaZero`, `posDef_bAlphaMatrix_of_connected`, `two_thirds_le_betaZero`, `posSemidef_bAlphaMatrix_iff`, `isIndefinite_bAlphaMatrix_iff`, `IsRegularOfDegree.betaZero_eq`, `IsRegularOfDegree.indepNum_le_card_mul_one_sub_betaZero_div` |
| `SpectraFamilies.lean` | Section 4 & Subsection 4.1 (Theorem 4.1, Propositions 4.1–4.2) | `realSpectralRadius_bAlphaMatrix_eq`, `bAlphaCharpoly_top`, `bAlphaSpectrum_top`, `fAlpha`, `bAlphaCharpoly_completeBipartiteGraph`, `bAlphaSpectrum_completeBipartiteGraph` |
| `LargestEigenvalue.lean` | Subsection 4.2 (Theorems 4.2–4.5, Corollaries 4.1–4.3) | `alpha_mul_minDegree_le_bAlphaEigenvalues_zero`, `bAlphaEigenvalues_zero_ge_th43_div`, `bAlphaEigenvalues_zero_eq_th43_div_iff`, `bAlphaEigenvalues_zero_le_maxDegree_piecewise`, `bAlphaEigenvalues_zero_le_fAlpha`, `bAlphaEigenvalues_zero_eq_fAlpha_iff` |
| `SmallestEigenvalue.lean` | Subsection 4.3 (Theorems 4.6–4.9, Corollaries 4.4–4.6) | `bAlphaEigenvalues_last_le_chromatic_bound`, `bAlphaEigenvalues_last_le_of_isBipartite`, `bAlphaEigenvalues_last_eq_of_isBipartite_iff`, `IsInLambdaClass`, `bAlphaEigenvalues_last_eq_chromatic_bound_imp_isInLambdaClass`, `isInLambdaClass_eigenvalue_multiplicity_ge`, `betaZero_div_one_sub_betaZero_le_chromaticNumber` |
| `Determinant.lean` | Section 5 (Proposition 5.1, Definition 5.1, Theorem 5.1, Corollaries 5.1–5.2) | `IsModElemSubgraph`, `IsElemSubgraph`, `det_adjMatrix_eq`, `det_bAlphaMatrix_eq`, `coeff_bAlphaCharpoly_eq`, `det_signlessLapMatrix_eq` |
| `Errata.lean` | Counterexamples for statement discrepancies (`## Formalization Notes`) | `cor42_counterexample_fin_one`, `cor42_counterexample_fin_two`, `thm45_counterexample_path_four_half`, `thm45_counterexample_empty_right`, `thm47_counterexample_bot_fin_two_zero`, `isInLambdaClass_rooksGraphThree`, `thm49_counterexample_rooks_three`, `cor51_counterexample_top_fin_two` |

## Mathematical Highlights

For a finite simple graph $G = (V, E)$ and $\alpha \in \mathbb{R}$, the matrix $B_\alpha(G) = \alpha A(G) + (1 - \alpha) L(G)$ interpolates continuously between the Laplacian $L(G) = B_0(G)$, the scaled degree matrix $\frac{1}{2} D(G) = B_{1/2}(G)$, the scaled signless Laplacian $\frac{1}{3} Q(G) = B_{2/3}(G)$, and the adjacency matrix $A(G) = B_1(G)$:

1. **Continuity and positive semidefiniteness (`PosSemidef.lean`)**: Using Weyl's eigenvalue perturbation inequalities and irreducibility of $B_\alpha(G)$ for connected graphs when $\alpha \ne 1/2$, each sorted eigenvalue $\lambda_k(B_\alpha(G))$ is Lipschitz continuous on $[0, 1]$. For every graph with no isolated vertices, there exists a unique threshold $\beta_o(G) \in [2/3, 1)$ such that $B_\alpha(G)$ is positive semidefinite if and only if $\alpha \in [0, \beta_o(G)]$ and indefinite if and only if $\alpha \in (\beta_o(G), 1]$; for $r$-regular graphs, $\beta_o(G) = \frac{r - \rho_n(G)}{r - 2\rho_n(G)}$, recovering Hoffman's independence-number bound.
2. **Spectral radius, complete families, and extremal bounds (`SpectraFamilies.lean`, `LargestEigenvalue.lean`, `SmallestEigenvalue.lean`)**: On $[0, 1]$, the spectral radius of $B_\alpha(G)$ coincides with $\lambda_1(B_\alpha(G))$. Exact characteristic polynomials and spectra are derived for $K_n$ and $K_{a, b}$ via Schur complements; neighborhood-partition Rayleigh quotients give the rational lower bound $Y/Z \le \lambda_1(B_\alpha(G))$; and proper $\chi$-coloring test vectors give the chromatic upper bound on $\lambda_n(B_\alpha(G))$, its characterization via the equitable regular $\chi$-partite class $\Lambda$, and the lower bound $\chi(G) \ge \frac{\beta_o(G)}{1 - \beta_o(G)}$.
3. **Modified elementary subgraphs and Sachs-type formulas (`Determinant.lean`)**: Decomposing permutations into isolated fixed points, transposed adjacent pairs, and directed cycles yields the expansion of $\det(B_\alpha(G))$ over spanning modified elementary subgraphs, Harary's formula for $\det(A(G))$, the principal-minor coefficient formula for $\phi(B_\alpha(G); \lambda)$, and the specialization to $\det(Q(G))$ at $\alpha = 2/3$.
