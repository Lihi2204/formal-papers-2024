# The Smith Normal Form of the $Q$-Walk Matrix of the Dynkin Graph $A_n$ (`arXiv:2411.17737`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yaning Jia and Shengyong Pan, *The Smith normal form of the Q-walk matrix of the Dynkin graph $A_n$* (`arXiv:2411.17737`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

For a simple graph $G$ with signless Laplacian $Q(G) = D(G) + A(G)$, the $Q$-walk matrix is
$$W_Q(G) = \begin{bmatrix} \mathbf{1} & Q(G)\mathbf{1} & Q(G)^2\mathbf{1} & \cdots & Q(G)^{n-1}\mathbf{1} \end{bmatrix} \in \mathbb{Z}^{n \times n},$$
where $\mathbf{1}$ is the all-ones column vector. For the Dynkin graph $A_n$ (`SimpleGraph.pathGraph n`), let $r = \lceil n / 2 \rceil$ and let $\overline{W_Q(A_n)}$ denote the leading $r \times r$ principal submatrix of $W_Q(A_n)$.

The formalization establishes the paper's full argument across even ($n = 2r$) and odd ($n = 2r - 1$) orders:

1. **Equitable partition and unimodular reduction (Section 2)**:
   - Vertex-reversal symmetry of $A_n$ forces row $n + 1 - i$ of $W_Q(A_n)$ to equal row $i$, reducing $W_Q(A_n)$ via unimodular row operations to $\begin{bmatrix} \overline{W_Q(A_n)} & O \\ O & O \end{bmatrix}$ (`exists_gl_equiv_qWalkMatrix_pathGraph_blockPadZero`, Lemma 2.1).
   - Equitable partitions $\Pi_1$ ($n = 2r$) and $\Pi_2$ ($n = 2r - 1$) intertwine $Q(A_n)$ with the $r \times r$ tridiagonal matrices $B_1 + \overline{D(A_{2r})}$ and $B_2 + \overline{D(A_{2r-1})}$, identifying $\overline{W_Q(A_n)}$ with the walk matrix $W(B_i + \overline{D(A_n)})$ (`leadingQWalkMatrix_even_eq`, `leadingQWalkMatrix_odd_eq`, Lemma 2.2).
   - Every column after the first of $W_Q(A_n)$ has even integer entries (`even_dvd_signlessLapMatrix_pow_mulVec_one`), so $\det \overline{W_Q(A_n)} = \pm 2^{r-1}$ forces the Smith normal form over $\mathbb{Z}$ to be $\operatorname{diag}(1, 2, \dots, 2, 0, \dots, 0)$ (`exists_gl_equiv_qWalkMatrix_snfDiagOneTwos_of_leading_det`).

2. **Spectral analysis for $n = 2r$ (Section 3.1)**:
   - Explicit eigenvalues $\lambda_k = 2 - 2\cos\alpha_k$ and eigenvectors $v_k$ of $(B_1 + \overline{D(A_{2r})})^T$ for $\alpha_k = \frac{2k-1}{2r}\pi$ (`prop_3_1_eigenvector`, Proposition 3.1).
   - Product of row sums $\prod_{k=1}^r \mathbf{1}^T v_k = (-1)^{\lfloor r/2 \rfloor} 2^{r-1}$ and full rank $\operatorname{rank} W(B_1 + \overline{D(A_{2r})}) = r$ (`lem_3_2_prod_dotProduct`, `lem_3_2_rank_walkMatrix`, Lemma 3.2; `cor_3_3_rank_qWalkMatrix_even`, Corollary 3.3).
   - Cosine Vandermonde determinant evaluation (`det_cosine_vandermonde`, Lemma 3.4) yielding $\det \overline{W_Q(A_{2r})} = \pm 2^{r-1}$ (`prop_3_5_det_walkMatrix_even`, `leadingQWalkMatrix_even_det`, Proposition 3.5) and the even-order Smith normal form (`cor_3_6_snf_even`, Corollary 3.6).

3. **Spectral analysis for $n = 2r - 1$ (Section 3.2)**:
   - Explicit eigenvalues $\mu_k = 2 - 2\cos\beta_k$ and eigenvectors $w_k$ of $(B_2 + \overline{D(A_{2r-1})})^T$ for $\beta_k = \frac{2k-2}{2r-1}\pi$ (`prop_3_7_eigenvector`, Proposition 3.7).
   - Product of row sums $\prod_{k=1}^r \mathbf{1}^T w_k = (-1)^{\lfloor r/2 \rfloor} 2^{r-1}$ proved uniformly for all $k = 1, \dots, r$ (including $k = 1$ where $\beta_1 = 0$; see `## Formalization Notes`) and full rank $\operatorname{rank} W(B_2 + \overline{D(A_{2r-1})}) = r$ (`lem_3_8_prod_dotProduct`, `lem_3_8_rank_walkMatrix`, Lemma 3.8; `cor_3_9_rank_qWalkMatrix_odd`, Corollary 3.9).
   - Determinant $\det \overline{W_Q(A_{2r-1})} = \pm 2^{r-1}$ (`prop_3_10_det_walkMatrix_odd`, `leadingQWalkMatrix_odd_det`, Proposition 3.10) and the odd-order Smith normal form (`cor_3_11_snf_odd`, Corollary 3.11).

4. **Main conclusions for all $n \ge 0$ (Section 4)**:
   - $\operatorname{rank} W_Q(A_n) = \lceil n / 2 \rceil$ (`rank_qWalkMatrix_pathGraph`).
   - Unimodular equivalence $U W_Q(A_n) V = \operatorname{diag}(1, 2, \dots, 2, 0, \dots, 0)$ with $\det U = \det V = 1$ and $\lceil n / 2 \rceil$ nonzero diagonal entries (`exists_gl_equiv_qWalkMatrix_pathGraph_snf`), together with uniqueness of the Smith normal form (`snf_qWalkMatrix_pathGraph_unique`).
   - Exact closed formulas for the determinant divisors $D_k(W_Q(A_n))$ and invariant factors $d_k(W_Q(A_n))$ (`detDivisor_qWalkMatrix_pathGraph`, `invariantFactor_qWalkMatrix_pathGraph`), plus concrete evaluations on $A_1, A_2, A_3, A_4$.

## Module Structure

| Module | Paper Section | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2411_17737/Defs.lean` | Sections 1–2 | `walkMatrix`, `qWalkMatrix`, `halfCeil`, `leadingSubmatrix`, `leadingQWalkMatrix`, `evenPartition`, `oddPartition`, `charMatrix1`, `charMatrix2`, `divisorMatrix1`, `divisorMatrix2`, `snfDiagOneTwos`, `detDivisor`, `invariantFactor` |
| `Papers/arxiv_2411_17737/TrigProducts.lean` | Section 3 (Lemmas 3.2, 3.4, 3.8) | Finite sine/cosine product formulas, Chebyshev polynomial degree and monicity, cosine Vandermonde determinant (`det_cosine_vandermonde`) |
| `Papers/arxiv_2411_17737/Prelims.lean` | Section 2 | Example 2.1 (`A_3`, `A_{10}`, `errata_ex2_1_entry_ne`), vertex-reversal symmetry, Lemma 2.1, Lemma 2.2, Lemma 2.3, 2-divisibility and SNF reduction from $\det = \pm 2^{r-1}$ |
| `Papers/arxiv_2411_17737/EvenCase.lean` | Section 3.1 | Proposition 3.1 (`prop_3_1_eigenvector`), Lemma 3.2 (`lem_3_2_dotProduct`, `lem_3_2_prod_dotProduct`), Corollary 3.3 (`cor_3_3_rank_qWalkMatrix_even`), Proposition 3.5 (`prop_3_5_det_walkMatrix_even`), Corollary 3.6 (`cor_3_6_snf_even`) |
| `Papers/arxiv_2411_17737/OddCase.lean` | Section 3.2 | Proposition 3.7 (`prop_3_7_eigenvector`), Lemma 3.8 (`errata_lem_3_8_beta_zero`, `lem_3_8_dotProduct`, `lem_3_8_prod_dotProduct`), Corollary 3.9 (`cor_3_9_rank_qWalkMatrix_odd`), Proposition 3.10 (`prop_3_10_det_walkMatrix_odd`), Corollary 3.11 (`cor_3_11_snf_odd`) |
| `Papers/arxiv_2411_17737/Main.lean` | Section 4 | `rank_qWalkMatrix_pathGraph`, `exists_gl_equiv_qWalkMatrix_pathGraph_snf`, `snf_qWalkMatrix_pathGraph_unique`, `detDivisor_qWalkMatrix_pathGraph`, `invariantFactor_qWalkMatrix_pathGraph`, non-vacuity witnesses for $A_1, A_2, A_3, A_4$ |
| `Papers/arxiv_2411_17737.lean` | All | Public barrel module re-exporting the formalization |

## Formalization Notes

All references below are to the compiled TeX source `The_Smith_normal_form_of_the_Q-walk_matrix_of_type_A.tex` of Yaning Jia and Shengyong Pan, *The Smith normal form of the Q-walk matrix of the Dynkin graph $A_n$* (`arXiv:2411.17737`).

### 1. Typographical Entry Values in $W_Q(A_{10})$ (Section 2, Example 2.1, lines 270–271)

- **Source statement**: In Example 2.1 (`\begin{Bsp}`, lines 263–277), the $10 \times 10$ matrix $W_Q(A_{10})$ is displayed with entries $(5, 6)$ and $(6, 6)$ (1-indexed; corresponding to vertex $5$ or $6$ and walk power $Q^5 \mathbf{1}$) printed as `1002`.
- **Mathematical correction**: Direct evaluation of $Q(A_{10})^5 \mathbf{1}$ gives $1022$ at positions $(5, 6)$ and $(6, 6)$: the fifth row of $W_Q(A_{10})$ is
  $$[1,\ 4,\ 16,\ 64,\ 256,\ 1022,\ 4068,\ 16142,\ 63868,\ 252072]$$
  (since $Q(A_{10})^4 \mathbf{1} = [70, 182, 238, 254, 256, 256, 254, 238, 182, 70]^T$ and $254 + 2 \cdot 256 + 256 = 1022$). The remaining entries of $W_Q(A_{10})$ and all entries of the leading $5 \times 5$ submatrix $\overline{W_Q(A_{10})}$ (lines 280–286) are exact.
- **Lean witness & amended statement**:
  - Counterexample witness: `Papers.arxiv_2411_17737.errata_ex2_1_entry_ne` in `Papers/arxiv_2411_17737/Prelims.lean` proves `qWalkMatrix (pathGraph 10) ℤ ⟨4, _⟩ ⟨5, _⟩ ≠ 1002 ∧ qWalkMatrix (pathGraph 10) ℤ ⟨4, _⟩ ⟨5, _⟩ = 1022`.
  - Exact matrix verification: `Papers.arxiv_2411_17737.qWalkMatrix_pathGraph_ten` and `Papers.arxiv_2411_17737.leadingQWalkMatrix_ten` in `Papers/arxiv_2411_17737/Prelims.lean`.

### 2. Division by $\sin \beta_1 = 0$ in the Proof of Lemma 3.8 (Section 3.2, line 901)

- **Source statement**: In the proof of Lemma 3.8 (`\label{3.8}`, lines 886–928), where $\beta_k = \frac{2k-2}{2r-1}\pi$ for $k = 1, \dots, r$, line 901 states:
  > "Note that $\beta_k = \frac{2k-2}{2r-1}\pi \in (0, \pi)$ for $k = 1, \dots, r$, so $\sin \beta_k \ne 0$."
  The proof then divides by $\sin \beta_k$ for all $k = 1, \dots, r$ to write $\mathbf{1}^T w_k = \frac{\sin r\beta_k - \sin(r-1)\beta_k}{\sin \beta_k}$.
- **Mathematical correction**: For $k = 1$ (0-indexed `k = 0`), $\beta_1 = 0 \notin (0, \pi)$ and $\sin \beta_1 = 0$, so the quotient $\frac{\sin r\beta_1 - \sin(r-1)\beta_1}{\sin \beta_1}$ is $0/0$ (undefined). The statement of Lemma 3.8 itself remains true: for $k = 1$, direct evaluation gives $\mathbf{1}^T w_1 = (-1)^{r-1}$, which agrees with the simplified expression $\frac{\cos(\frac{2r-1}{2}\beta_k)}{\cos(\frac{1}{2}\beta_k)} = \frac{\cos 0}{\cos 0} = 1$ up to the alternating sign $(-1)^{r-1}$ absorbed across $k = 1, \dots, r$. Multiplying $\mathbf{1}^T w_k$ by $\cos(\beta_k / 2)$ instead of $\sin \beta_k$ yields
  $$\cos\left(\frac{\beta_k}{2}\right) \mathbf{1}^T w_k = (-1)^{r-1} \cos\left(\frac{2r-1}{2}\beta_k\right) = (-1)^{r-1} \cos((k-1)\pi)$$
  uniformly for all $k = 1, \dots, r$, since $\frac{\beta_k}{2} = \frac{k-1}{2r-1}\pi \in \left[0, \frac{\pi}{2}\right)$ has $\cos(\beta_k / 2) > 0$ for every $k \in \{1, \dots, r\}$.
- **Lean witness & amended statement**:
  - Counterexample witness: `Papers.arxiv_2411_17737.errata_lem_3_8_beta_zero` in `Papers/arxiv_2411_17737/OddCase.lean` proves `betaOdd 2 ⟨0, _⟩ = 0 ∧ Real.sin (betaOdd 2 ⟨0, _⟩) = 0`.
  - Repaired proof & theorem: `Papers.arxiv_2411_17737.lem_3_8_dotProduct` and `Papers.arxiv_2411_17737.lem_3_8_prod_dotProduct` in `Papers/arxiv_2411_17737/OddCase.lean`.

## Source & Attribution

- **Title**: *The Smith normal form of the Q-walk matrix of the Dynkin graph $A_n$*
- **Author(s)**: Jia yaning, Shengyong Pan
- **Copyright**: Copyright © 2026 Jia yaning, Shengyong Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17737 (`arXiv:2411.17737v2`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
